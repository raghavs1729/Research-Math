import P.Curve.Fourier
import P.Curve.CurveFF

/-!
# Curve/OnePoleK — FROZEN statements for the quarter one-pole step (pole order `≤ k_Q` over `T = ∞`)

Source: w3-norm.tex `prop:w3-cover`, proof l.176–200 (paper):
* l.178–181: "`ℓ(Y_0)` … coefficients … regular over `T = 0` and over the finite nonzero `T ∉ 𝒮`, and have pole order
  at most `k_Q` in the base parameter `T` over `T = ∞` (i.e. `ord_P̃ ≥ k_Q ord_P̃ T` at points `P̃` over `T = ∞`)";
  l.181–184: over each `ξ ∈ 𝒮` only one branch has a pole, at most simple, at the same point `P_*` over `z = 1`;
* eq:w3-div (l.187–189): `div f_k + P_* + Σ_{n_P>0} ⌊k n_P/Q⌋ P + Σ_{n_P<0} ⌊(k − k_Q) n_P/Q⌋ P ≥ 0`;
* l.191–197 (the changed count): for `n_P < 0` the two floors `⌊k n_P/Q⌋`, `⌊(k − k_Q) n_P/Q⌋` differ for at most
  `(|n_P| + 1)(k_Q + 1)` values of `k`; `Σ_{n_P<0} |n_P| = d`; so at least
  `(1 − a)Q − 2d(k_Q + 1) > (1 − a − 2dε)Q − 2d ≥ Q/2 + (1/4 − 2dε)Q − 2d` indices satisfy the circle's inequality;
  `0 < ε < min(η₀, 1/(8d))` (l.175); "the endpoint fibres … use only that more than `Q/2 + O(1)` indices have this
  property; it gives `z = w^d` and `w(P_*) = 1`" (l.197–199).

Frozen here (statements; new names; the circle's `OnePoleAt`, `hfam_of_onePole`, `power_cover_of_run'` untouched):
1. `floorShiftBad`, **`FloorShiftCount`** — the count lemma (l.191–194), in integer form: for `n > 0`
   (`n_P = −n`), `k_Q n < Q`, at most `(n + 1)(k_Q + 1)` of the `k < Q` have `⌊−k n/Q⌋ ≠ ⌊(k_Q − k) n/Q⌋`. (The
   hypothesis `k_Q n < Q` is the paper's "at most `|n_P| + 1` relevant integers"; it holds for `k_Q ≤ εQ + O(1)`,
   `ε < 1/(8d)`, `Q` large.) The only place where the count changes from the circle.
2. **`OnePoleAtK z Ps a Q k_Q`** — the circle's `OnePoleAt` with "regular over every `P ≠ Ps`" relaxed over the poles
   of `z` (`z ∉ O_P`, i.e. over `T = ∞`) to "`T^{−k_Q} f` regular" (l.178–181).
3. **`HfamK`** — the shifted family (eq:w3-div) with `k_Q ≤ εQ + C`, and **`HfamKOfOnePoleStmt`** — the Fourier step
   `OnePoleAtK → HfamK`-data at one `Q` (the circle's `hfam_of_onePole` with the shift).
4. **`PowerCoverKStmt`** — the endpoint fibres at the quarter: `HfamK` at `a = 1/4` with `8 d ε < 1` (`d = deg z`)
   gives `F = ℂ(w)`, `z = w^d`, `w(P_*) = 1` (the circle's `power_cover_of_run'` with the shifted family).
Sanity: `floorShiftBad 12 1 2 = {1, 2}` and `floorShiftBad 24 2 3` has `6 ≤ 9` elements (`decide`); at `k_Q = 0`,
`OnePoleAt → OnePoleAtK` (`onePoleAtK_zero`), and `HfamK` reads the circle's family (`floorShift_zero`).
-/

open Polynomial IntermediateField

namespace CirclePlan.Curve

/-! ## 1. the count lemma -/

/-- the `k < Q` at which the shift changes the floor at a place with `n_P = −n` (`⌊k n_P/Q⌋ ≠ ⌊(k − k_Q) n_P/Q⌋`;
integer division by `Q > 0` is the floor) -/
def floorShiftBad (Q n kQ : ℕ) : Finset ℕ :=
  (Finset.range Q).filter fun k => (-((k : ℤ) * n)) / (Q : ℤ) ≠ (((kQ : ℤ) - k) * n) / (Q : ℤ)

/-- **FROZEN STATEMENT (the count lemma, w3-norm.tex l.191–194)** -/
def FloorShiftCount : Prop :=
  ∀ Q n kQ : ℕ, 0 < Q → kQ * n < Q → (floorShiftBad Q n kQ).card ≤ (n + 1) * (kQ + 1)

/-- sanity: `Q = 12`, `n = 1`, `k_Q = 2`: the floors differ exactly at `k = 1, 2` -/
example : floorShiftBad 12 1 2 = {1, 2} := by decide

/-- sanity: `Q = 24`, `n = 2`, `k_Q = 3` (`k_Q n = 6 < 24`): `6 ≤ (2 + 1)(3 + 1)` -/
example : (floorShiftBad 24 2 3).card = 6 := by decide

/-- at `k_Q = 0` nothing changes -/
theorem floorShift_zero (Q n : ℕ) : floorShiftBad Q n 0 = ∅ := by
  unfold floorShiftBad
  ext k
  simp

/-! ## 2. the one-pole function with pole order `≤ k_Q` over `T = ∞` -/

universe u

variable {F : Type u} [Field F] [Algebra ℂ F]

/-- `T⁻¹ = z⁻¹ T^{Q−1}` in `A_Q = F[T]/(T^Q − z)` -/
noncomputable def rootInv (z : F) (Q : ℕ) : AdjoinRoot (X ^ Q - C z : F[X]) :=
  AdjoinRoot.of (X ^ Q - C z : F[X]) z⁻¹ * AdjoinRoot.root (X ^ Q - C z : F[X]) ^ (Q - 1)

/-- **FROZEN STATEMENT (w3-norm.tex l.178–184): the one-pole function at the grid `Q` with pole order `≤ k_Q` over
`T = ∞`**: as `OnePoleAt`, except that over the places `P ≠ Ps` with `z ∉ O_P` (over `z = ∞`, hence `T = ∞`) only
`T^{−k_Q} f` is asked to be regular -/
def OnePoleAtK (z : F) (Ps : Place F) (a : ℝ) (Q kQ : ℕ) : Prop :=
  ∃ (f : AdjoinRoot (X ^ Q - C z : F[X])) (h c : ℂ[X]) (s₀ N : ℕ),
    h * c = X ^ Q - 1 ∧ (1 - a) * Q ≤ N ∧
    (∀ s < N, c.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0) ∧
    (∀ P : Place F, P ≠ Ps → z ∈ P.1 → IsIntegral P.1 f) ∧
    (∀ P : Place F, P ≠ Ps → z ∉ P.1 → IsIntegral P.1 (rootInv z Q ^ kQ * f)) ∧
    IsIntegral Ps.1 (Polynomial.aeval (AdjoinRoot.root (X ^ Q - C z : F[X])) h * f) ∧
    ¬ IsIntegral Ps.1 f

/-- sanity: at `k_Q = 0` the circle's one-pole function is one -/
theorem onePoleAtK_zero {z : F} {Ps : Place F} {a : ℝ} {Q : ℕ} (h : OnePoleAt z Ps a Q) :
    OnePoleAtK z Ps a Q 0 := by
  obtain ⟨f, h, c, s₀, N, hhc, hN, hc, hreg, hpole, hnot⟩ := h
  exact ⟨f, h, c, s₀, N, hhc, hN, hc, fun P hP _ => hreg P hP,
    fun P hP _ => by rw [pow_zero, one_mul]; exact hreg P hP, hpole, hnot⟩

/-! ## 3. the shifted family (eq:w3-div) and the Fourier step -/

section family

variable {z : F} (hz : Transcendental ℂ z) [FiniteDimensional ℂ⟮z⟯ F]

/-- the inequality (eq:w3-div) for `f_k` at the grid `Q` with shift `k_Q` -/
def ShiftedIneq [DecidableEq (Place F)] (Ps : Place F) (Q kQ k : ℕ) (fk : F) : Prop :=
  ∀ P, 0 ≤ (curveFunctionField hz).divisor fk P + (if P = Ps then 1 else 0) +
    ⌊(if (curveFunctionField hz).divisor z P < 0 then (k : ℝ) - kQ else k) / Q *
      (curveFunctionField hz).divisor z P⌋

/-- the run: a nonzero `R` supported on nonzero `f_k`, vanishing at `N ≥ (1 − a)Q` consecutive `Q`-th roots of one
(the circle's, unchanged) -/
def RunAt (Q : ℕ) (a : ℝ) (f : ℕ → F) : Prop :=
  ∃ R : Polynomial ℂ, R ≠ 0 ∧ (∀ k ∈ R.support, k < Q) ∧ (∀ k ∈ R.support, f k ≠ 0) ∧
    ∃ s₀ N : ℕ, (1 - a) * Q ≤ N ∧
      ∀ s < N, R.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0

/-- **FROZEN STATEMENT: the shifted family** (eq:w3-div, `k_Q ≤ εQ + C`), for arbitrarily large `Q` -/
def HfamK [DecidableEq (Place F)] (Ps : Place F) (a ε : ℝ) (C : ℕ) : Prop :=
  ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ ∃ kQ : ℕ, (kQ : ℝ) ≤ ε * Q + C ∧ ∃ f : ℕ → F,
    (∀ k < Q, f k ≠ 0 → ShiftedIneq hz Ps Q kQ k (f k)) ∧ RunAt Q a f

end family

/-- **FROZEN STATEMENT (the Fourier step with the shift, w3-norm.tex l.185–190)**: the one-pole function with pole
order `≤ k_Q` over `T = ∞` gives Fourier components satisfying (eq:w3-div), with the circle's run -/
def HfamKOfOnePoleStmt : Prop :=
  ∀ {F : Type} [Field F] [Algebra ℂ F] {z : F} (hz : Transcendental ℂ z) [FiniteDimensional ℂ⟮z⟯ F]
    [DecidableEq (Place F)] (Ps : Place F), Ps.ord (z - 1) = 1 → ∀ {a : ℝ} {Q kQ : ℕ}, 0 < Q →
    OnePoleAtK z Ps a Q kQ →
    ∃ f : ℕ → F, (∀ k < Q, f k ≠ 0 → ShiftedIneq hz Ps Q kQ k (f k)) ∧ RunAt Q a f

/-! ## 4. the endpoint fibres at the quarter -/

/-- **FROZEN STATEMENT (the endpoint fibres at the quarter, w3-norm.tex l.191–199)**: the shifted family at
`a = 1/4` with `0 < ε`, `8 d ε < 1` (`d = deg z`) gives `F = ℂ(w)`, `z = w^d`, `w(P_*) = 1` -/
def PowerCoverKStmt : Prop :=
  ∀ {F : Type} [Field F] [Algebra ℂ F] {z : F} (hz : Transcendental ℂ z) [FiniteDimensional ℂ⟮z⟯ F]
    [DecidableEq F] [DecidableEq (Place F)] (Ps : Place F),
    0 < (curveFunctionField hz).divisor (z - 1) Ps → ∀ (ε : ℝ) (C : ℕ), 0 < ε →
    8 * (((curveFunctionField hz).divisor z).sum fun _ n => n.toNat : ℕ) * ε < 1 →
    HfamK hz Ps (1 / 4) ε C →
    ∃ w : F, IntermediateField.adjoin ℂ {w} = ⊤ ∧
      z = w ^ (((curveFunctionField hz).divisor z).sum fun _ n => n.toNat) ∧
      0 < (curveFunctionField hz).divisor (w - 1) Ps

end CirclePlan.Curve
