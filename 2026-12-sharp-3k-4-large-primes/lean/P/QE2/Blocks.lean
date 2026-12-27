import P.QE.Q37L
import P.Circle.S5Statements
import Mathlib.Analysis.Analytic.Basic

/-!
# QE2/Blocks — the cut of `QE.Q37IncidenceL` into independent blocks

Source: paper part w3-roots (`lem:w3-incidence` l.97–129, `lem:w3-unmarked` l.131–147, the paragraph of the proof of
`thm:w3-roots` on unmarked roots l.152–157), with the start of `prop:w3-orbit`/`lem:w3-grid`.

Notation. `gp Q n = q^{n+1}` (`q = e^{2πi/Q}`, `0 ≤ n < Q/4`) are the marked grid points `𝒮`. A **start** (`QStart`)
is a coefficient array `x0` (full digits, all three lists) with `u_j(X0_j(ξ)) = 0`, `B_j(X0_j(ξ)) ≠ 0` and nonzero
root derivative `d/dT f_j(T^Q, X0_j(T))` at every `ξ ∈ 𝒮`, for all three lists `j`. The closed-grid matrices `G_i` of
`eq:w2-G` are not needed: the starts are the solutions of `R` independent linear conditions (consecutive
Vandermonde on the `R` trimmed digits), which is what `G_i(T)^t p_i` parametrizes.

Blocks (each a `Prop`, each independent of the others):
* `BlockStart` (A): starts exist, generic on `E` (`exists_initial` of Theorem A with interpolation on the trimmed
  quarter digits).
* `BlockRankDrop` (B): near a chart-generic start, every point of the incidence with marked points off the grid has
  rank `< 2r` at the marked points (`lem:w3-incidence`(b); rank-drop germ, field `charts`).
* `BlockUnmarked` (C): near any start, for any list-local generic `G`, there is a point of the incidence with `G`,
  marked points off the grid, generic rank `2r` and maximal rank + tangency at all unmarked roots
  (`lem:w3-incidence`(a) + paragraph l.152–157; fields `tangency`, `cylinder`).
* `BlockCounts` (D): near a phase-generic start, every point of the incidence has distinct nonzero marked points,
  exactly `Q/(4d)` of them in each phase, and independent marked rows (`lem:w3-incidence`(c)).
Assembly: `q37IncidenceL_of_blocks` (file `QE2/Assemble.lean`).
-/

open MvPolynomial Module Matrix

noncomputable section

namespace Circle.QE2

open Circle Circle.QB Circle.QE

variable {m₁ m₂ m₃ : ℕ}

/-! ### quarter forms of named inputs -/

/-- `eq:fi1` for **every** list (`prop:w3-orbit`(iv), w3-orbit.tex l.297): `f_j(1,x) = u_j B_j`, `u_j ∤ B_j` -/
def Fi1All {T : Trio m₁ m₂ m₃} (S3 : S3Data T) : Prop :=
  ∀ l : Fin 3, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B

/-- Theorem A's field `charts` (`S5c.ChartsHyp`), same body, for a trio `T` -/
def ChartsHypT (T : Trio m₁ m₂ m₃) (S3 : S3Data T) : Prop :=
  Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
    ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart T S3.Rsp G ∧
      AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀) ∧
      ∀ l, ∀ pt ∈ G.graphPoints T, evalZX pt (S3.f l) = 0

/-- Theorem A's field `tangency` (`S5c.TangencyB39`, B3.9(b)), same body, for a trio `T` -/
def TangencyT (T : Trio m₁ m₂ m₃) (S3 : S3Data T) : Prop :=
  ∀ (l : Fin 3) (z : ℂ), z ≠ 0 → ∀ x : Idx m₁ m₂ m₃ → ℂ, evalZX (z, x) (S3.f l) = 0 →
    (contract (T.tauZ z) x).rank = twoR T → ∀ h : Idx m₁ m₂ m₃ → ℂ,
      contract (T.tauZ z) x *ᵥ h = 0 →
      ∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
        evalZX (z, x) (MvPolynomial.pderiv (some a) (S3.f l)) * h a = 0

/-! ### grid, start, incidence -/

/-- the marked grid points `𝒮 = {q^n : 1 ≤ n ≤ Q/4}` -/
def gp (Q : ℕ) (n : Fin (Q / 4)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) / Q)

/-- `Q` on the closed grid: `Q > 0`, `4 ∣ Q`, all `Q b_v`, `Q e_v` integers -/
def QGrid (T : Trio m₁ m₂ m₃) (Q : ℕ) : Prop :=
  0 < Q ∧ 4 ∣ Q ∧ ∀ v, ((loW T Q v : ℤ) : ℝ) = Q * T.startOf v ∧ ((hiW T Q v : ℤ) : ℝ) = Q * T.endOf v

/-- `X'(t)` on the full digits -/
def evalArrD (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun v => ∑ u ∈ fullDigits T Q v, x v u * (u : ℂ) * t ^ (u - 1)

/-- the derivative at `t` of `T ↦ f(T^Q, X(T))` -/
def qRootDer (T : Trio m₁ m₂ m₃) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (t : ℂ) : ℂ :=
  evalZX (t ^ Q, evalArr T Q x t) (pderiv none f) * ((Q : ℂ) * t ^ (Q - 1)) +
    ∑ a, evalZX (t ^ Q, evalArr T Q x t) (pderiv (some a) f) * evalArrD T Q x t a

/-- a **start** at the marked grid points (all three lists) -/
structure QStart (T : Trio m₁ m₂ m₃) (S3 : S3Data T) (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Q : ℕ)
    (x0 : Idx m₁ m₂ m₃ → ℤ → ℂ) : Prop where
  usum : ∀ j n, listSum j (evalArr T Q x0 (gp Q n)) = 0
  bne : ∀ j n, eval (evalArr T Q x0 (gp Q n)) (B j) ≠ 0
  der : ∀ j n, qRootDer T Q (S3.f j) x0 (gp Q n) ≠ 0

/-- `(x, tm)` within `ε` of `(x0, 𝒮)` (on the full digits) -/
def Near (T : Trio m₁ m₂ m₃) (Q : ℕ) (x0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (tm : Fin (Q / 4) → ℂ) : Prop :=
  (∀ n, ‖tm n - gp Q n‖ < ε) ∧ ∀ v u, u ∈ fullDigits T Q v → ‖x v u - x0 v u‖ < ε

/-- the incidence equations `eq:w3-marked` -/
def QSystem (T : Trio m₁ m₂ m₃) (S3 : S3Data T) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (tm : Fin (Q / 4) → ℂ) : Prop :=
  ∀ n i, evalAt T Q x (tm n) (S3.f i) = 0

/-- `q` does not vanish identically on `E` (all list sums zero) -/
def EGeneric (q : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Prop :=
  ∃ vs : Idx m₁ m₂ m₃ → ℂ, (∀ l, listSum l vs = 0) ∧ eval vs q ≠ 0

/-! ### the blocks -/

/-- **(A) starts exist, generic on `E`** -/
def BlockStart : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
    (∀ l, atOne (S3.f l) = uPoly l * B l ∧ ¬ uPoly l ∣ B l) →
    ∀ q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, EGeneric q →
    ∃ Q₀ : ℕ, ∀ Q, QGrid QM.T Q → Q₀ ≤ Q →
      ∃ x0, QStart QM.T S3 B Q x0 ∧ ∀ n, eval (evalArr QM.T Q x0 (gp Q n)) q ≠ 0

/-- **(B) rank drop at the marked points** (`lem:w3-incidence`(b)) -/
def BlockRankDrop : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
    twoR QM.T = twoK QM.T + 2 → Fi1All S3 → ChartsHypT QM.T S3 →
    ∃ q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, EGeneric q ∧ ∃ Q₀ : ℕ, ∀ Q, QGrid QM.T Q → Q₀ ≤ Q →
      ∀ B, (∀ l, atOne (S3.f l) = uPoly l * B l) → ∀ x0, QStart QM.T S3 B Q x0 → (∀ n, eval (evalArr QM.T Q x0 (gp Q n)) q ≠ 0) →
        ∃ ε > 0, ∀ x tm, Near QM.T Q x0 ε x tm → QSystem QM.T S3 Q x tm → ∀ n, tm n ^ Q ≠ 1 →
          (omegaAt QM.T (tm n ^ Q) (evalArr QM.T Q x (tm n))).rank < twoR QM.T

/-- **(C) a point of the incidence with list-local genericity, generic rank, and maximal rank + tangency at the
unmarked roots** (`lem:w3-incidence`(a), proof of `thm:w3-roots` l.152–157) -/
def BlockUnmarked : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3),
    1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ), CoverData1 QM S3 l d F →
    twoR QM.T = twoK QM.T + 2 → Fi1All S3 → TangencyT QM.T S3 →
    ∃ Q₀ : ℕ, ∀ Q, QGrid QM.T Q → 4 * d ∣ Q → Q₀ ≤ Q →
      (∀ j : Fin d, Irreducible (substTQ (Q / d) (rot (zetaD d j) F))) →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) (fun ξ => ∃ S : Finset ℂ, Q / 4 < S.card ∧
        ∀ t ∈ S, t ≠ 0 ∧ evalAt QM.T Q (fun a u => ξ (a, u)) t (S3.f l) = 0) →
      ∀ B, (∀ l, atOne (S3.f l) = uPoly l * B l) → ∀ x0, QStart QM.T S3 B Q x0 → ∀ ε' > 0,
      ∀ G : (Idx m₁ m₂ m₃ × ℤ → ℂ) → Prop, Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) G → ListLocal l G →
        ∃ x tm, Near QM.T Q x0 ε' x tm ∧ QSystem QM.T S3 Q x tm ∧ (∀ n, tm n ^ Q ≠ 1) ∧
          G (fun p => x p.1 p.2) ∧
          (∃ t₀ : ℂ, t₀ ≠ 0 ∧ (omegaAt QM.T (t₀ ^ Q) (evalArr QM.T Q x t₀)).rank = twoR QM.T) ∧
          ∀ t : ℂ, t ≠ 0 → evalAt QM.T Q x t (S3.f l) = 0 → t ∉ Set.range tm →
            (omegaAt QM.T (t ^ Q) (evalArr QM.T Q x t)).rank = twoR QM.T ∧
            ∀ h : Idx m₁ m₂ m₃ → ℂ, omegaAt QM.T (t ^ Q) (evalArr QM.T Q x t) *ᵥ h = 0 →
              ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
                evalAt QM.T Q x t (pderiv (some v) (S3.f l)) * h v = 0

open Classical in
/-- **(D) marked points: distinct, nonzero, `Q/(4d)` per phase, independent rows** (`lem:w3-incidence`(c)) -/
def BlockCounts : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3)
    (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ), CoverData1 QM S3 l d F → Fi1All S3 →
    ∃ q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, EGeneric q ∧ ∃ Q₀ : ℕ, ∀ Q, QGrid QM.T Q → 4 * d ∣ Q → Q₀ ≤ Q →
      ∀ B, (∀ l, atOne (S3.f l) = uPoly l * B l) → ∀ x0, QStart QM.T S3 B Q x0 → (∀ n, eval (evalArr QM.T Q x0 (gp Q n)) q ≠ 0) →
        ∃ ε > 0, ∀ x tm, Near QM.T Q x0 ε x tm → QSystem QM.T S3 Q x tm →
          Function.Injective tm ∧ (∀ n, tm n ≠ 0) ∧
          LinearIndepOn ℂ (rowAt QM.T Q (S3.f l) l x) ((Finset.univ.image tm : Finset ℂ) : Set ℂ) ∧
          ∀ j, (Finset.univ.filter (fun n => tm n ∈ phSet QM.T Q d F j x)).card = Q / (4 * d)

end Circle.QE2
