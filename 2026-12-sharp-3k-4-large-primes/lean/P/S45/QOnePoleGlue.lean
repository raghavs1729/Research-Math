import P.S45.OnePoleAssembleT
import P.S45.PCoverGridK
import P.S45.QOnePoleDefs
import P.Curve.OnePoleKVal
import P.Curve.OnePoleKFourier
import P.Circle.Q29Statements
import P.QC.QC2Resp

/-!
# S45/QOnePoleGlue — the glue to the quarter one-pole grid `OnePoleGridK` (`qgap_onePoleK`), and the FROZEN inputs

## Part A — the class-free glue (proved here)

`QOnePoleDataAt ED s₀ Q kQ` is the valuation-level datum that the one-pole chain produces at one grid order `Q`: a
grid pattern `cl` with `det G ≠ 0`, `m` points `ζ^n`, `n < m`, `1 ≤ m ≤ Q/4`, a quantity `Mu(Ω, ι, ψb)` (later
`λ_{s₀}` of the substituted section) with a coefficient family `g` over `A_Q = 𝕃[T]/(T^Q − z)`, and

* (I₀) `Mu` integral where `w(T) < 1`, or `w(T) = 1` away from the `m` points;
* (I∞) `w(Mu) ≤ w(T)^{k_Q}` where `w(T) > 1` (w3-norm.tex l.178–181: pole order `≤ k_Q` over `T = ∞`);
* (S0) at most a simple pole at the `m` points;
* (P1) integral at the `m` points over every place of `𝕃` other than `P_*` (only one branch has a pole);
* (W) a pole over `P_*`, `ord_{P_*}(z − 1) = 1`.

**`onePoleGridK_of_data`**: `ε > 0`, `8 deg(z) ε < 1` and such data at arbitrarily large `Q` with `k_Q ≤ εQ + C`
give `OnePoleGridK ED s₀`. Proof: `point_regularTK` (`point_regularT` with the case `z ∉ O_P` split off and
read through `T^{−k_Q}`), `pole_witnessT` (any `cl`), `onePole_countK` (`N = Q − m ≥ 3Q/4`),
`onePoleAtK_of_val` (Curve/OnePoleKVal.lean).

## Part B — FROZEN statements (new names; the open-class `IsSectionFieldK`, `QIntegralOffSK`, `QSimplePoleSK` are
untouched and unused)

The quarter section (`fieldXRange`, `pOfX Q (fun _ => true)`) and the quarter grid (`QC.ListGrid`) are closed, so the
twins use `clC = fun _ => true`. As in the circle's T-form finding (PoleT.lean), blocks I and S0 are stated for the
substituted field `h` of a section (vector form, as `PInt.IntegralOffS0H`), not for a polynomial `Y(z, x)`.
The points `𝒮` are `ζ^n`, `n < ⌊aQ⌋ = Q/4`: exactly the index set of the quarter model's own grid (Q21 (b): the
closed list determinants vanish at `T_s`, `0 ≤ s < Q/4`; Q22 tests on `Ω = Finset.Ico (Q/4) Q`), `R = Q/4` points.
This is the paper's `𝒮 = {q^n : 1 ≤ n ≤ R}` (w3-orbit.tex l.18) rotated by one (the Lean grid has the row exponent
`j`, the paper `j − 1`). Where the rotation matters: the paper's `T = 1 = q^Q ∈ Ω` corresponds to the Lean point
`q^{Q−1}`, `Q − 1 ≥ Q/4`, which stays outside `𝒮`; the Lean point `T = 1 = q^0` is the image of the paper's `q^1 ∈ 𝒮`.
(With `n ≤ ⌊aQ⌋` the count `N ≥ 3Q/4` of `OnePoleAtK` at `a = 1/4` would fail by one.)

* `IsSectionFieldKc`, **`QIntegralOffSKc`** (block I), **`QSimplePoleSKc`** (block S0) — the assembly's.
* `CompatTcl`, `SDatum` (a datum at a point of `𝒮`, compatible with a root embedding `κ`), `qWinField` (the section's
  field over `ℂ(T, x)` with powers in `[⌈Q b_a⌉, ⌊Q e_a⌋ + k_Q]`).
* **`QSectionPoleK`** (FROZEN, for another chat; paper lem:w3-section (a), (b)): for `0 < ε < η` and large admissible
  `Q` a section in `𝒰_Q`, window `k_Q = ⌊εQ⌋ + C`, on which EVERY member of `Δ` has a pole at some point of `𝒮`
  (for some datum).
* **`QPerBranchK`** (FROZEN, for another chat; lem:w3-polar (c), w3-norm.tex l.181–184): for every section in `𝒰_Q`
  (any window) and `s ∈ Δ`: (a) all data at points of `𝒮` where `λ_s` has a pole induce the same valuation ring on
  `𝕃_s` (the same point `P_*`); (b) at such a datum every nonzero element of `𝕃_s` has value a power of that of
  `z − 1` (`P_*` unramified over `z = 1`).
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

local notation "A_Q" Q "," ED "," s₀ =>
  AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))

/-! ## Part A — the class-free glue -/

/-- the one-pole datum at one grid order `Q` with shift `k_Q` (see the module doc) -/
def QOnePoleDataAt {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (Q : ℕ) [NeZero Q] (kQ : ℕ) : Prop :=
  ∃ (cl : Fin 3 → Bool) (_ : (GA T Q cl).det ≠ 0) (m : ℕ)
    (Mu : ∀ (Ω : Type) [Field Ω], (FTA m₁ m₂ m₃ →+* Ω) → (Kbar m₁ m₂ m₃ →+* Ω) → Ω)
    (g : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) :
      Polynomial (LField ED s₀))))
    (Ps : Place (LField ED s₀)),
    1 ≤ m ∧ m < Q ∧ (m : ℝ) ≤ Q / 4 ∧ Ps.ord (zL ED s₀ - 1) = 1 ∧
    -- the coefficient family
    (∀ (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) :
        Polynomial (LField ED s₀)) →+* Lf) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
      (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : Lf →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) →
      ι TF = j (φ (AdjoinRoot.root _)) → Mu Ω ι ψb = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) g) ∧
    -- (I₀), (I∞)
    (∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ((w (ι TF) < 1 ∨ (w (ι TF) = 1 ∧ ∀ n < m, w (ι (TF - cC (zeta Q ^ n))) = 1)) → w (Mu Ω ι ψb) ≤ 1) ∧
      (1 < w (ι TF) → w (Mu Ω ι ψb) ≤ w (ι TF) ^ kQ)) ∧
    -- (S0)
    (∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ n < m, w (ι (TF - cC (zeta Q ^ n))) < 1 → w (ι (TF - cC (zeta Q ^ n)) * Mu Ω ι ψb) ≤ 1) ∧
    -- (P1)
    (∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      (∃ n < m, w (ι (TF - cC (zeta Q ^ n))) < 1) →
      (∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃))) → w (Mu Ω ι ψb) ≤ 1) ∧
    -- (W)
    ∃ (Ω : Type) (_ : Field Ω) (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
      (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (w : Valuation Ω Γ),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) ∧
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) ∧
      (∀ x : LField ED s₀, x ∈ Ps.1 → w (ψb (x : Kbar m₁ m₂ m₃)) ≤ 1) ∧ 1 < w (Mu Ω ι ψb)

/-- **regularity at a point of `C_Q`, with the shift over `T = ∞`** (`point_regularT`, the case
`z ∉ O_P` read through `T^{−k_Q}`) -/
theorem point_regularTK {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (Q : ℕ) [NeZero Q] (kQ : ℕ)
    (cl : Fin 3 → Bool) (hdet : (GA T Q cl).det ≠ 0) (m : ℕ) (hm1 : 1 ≤ m)
    (Mu : ∀ (Ω : Type) [Field Ω], (FTA m₁ m₂ m₃ →+* Ω) → (Kbar m₁ m₂ m₃ →+* Ω) → Ω)
    (g : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))))
    (hg : ∀ (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
      (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : Lf →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) →
      ι TF = j (φ (AdjoinRoot.root _)) → Mu Ω ι ψb = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) g)
    (HI : ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ((w (ι TF) < 1 ∨ (w (ι TF) = 1 ∧ ∀ n < m, w (ι (TF - cC (zeta Q ^ n))) = 1)) → w (Mu Ω ι ψb) ≤ 1) ∧
      (1 < w (ι TF) → w (Mu Ω ι ψb) ≤ w (ι TF) ^ kQ))
    (HS : ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ n < m, w (ι (TF - cC (zeta Q ^ n))) < 1 → w (ι (TF - cC (zeta Q ^ n)) * Mu Ω ι ψb) ≤ 1)
    (Ps : Place (LField ED s₀)) (hPs : Ps.ord (zL ED s₀ - 1) = 1)
    (HP1 : ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      (∃ n < m, w (ι (TF - cC (zeta Q ^ n))) < 1) →
      (∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃))) → w (Mu Ω ι ψb) ≤ 1)
    (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf)
    (V : ValuationSubring Lf) (P : Place (LField ED s₀))
    (hP : ∀ x : LField ED s₀, φ (AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) x) ∈ V ↔ x ∈ P.1)
    (β : Idx m₁ m₂ m₃ →₀ ℕ) :
    (P ≠ Ps → zL ED s₀ ∈ P.1 → φ (g.coeff β) ∈ V) ∧
      (P ≠ Ps → zL ED s₀ ∉ P.1 → φ (rootInv (zL ED s₀) Q ^ kQ * g.coeff β) ∈ V) ∧
      (P = Ps → φ (Polynomial.aeval (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))
        (hPoly0 Q (m - 1)) * g.coeff β) ∈ V) := by
  classical
  have hz := zL_transcendental ED s₀
  have _ := LField_finite ED s₀
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  set rt := AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) with hrt
  have hC : ∀ c : ℂ, φ (AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) (algebraMap ℂ (LField ED s₀) c)) ∈ V :=
    fun c => (hP _).2 (P.2.1 c)
  have hCA : ∀ c : ℂ, φ (algebraMap ℂ (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) c) ∈ V := fun c => hC c
  obtain ⟨Ω, _, ι, ψb, j, W, hψ, hL, hT, hW1, hW2, hW3⟩ := exists_point_embedding ED s₀ Q cl hdet Lf φ V hC
  set w := W.valuation with hwdef
  have hw : (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) := fun x hx =>
    val_eq_one_of_mem W ((map_ne_zero ι).2 ((map_ne_zero cF).2 hx)) (hW1 x hx).1 (hW1 x hx).2
  have hΛ := hg Lf φ Ω ι ψb j hψ hL hT
  have hcoef : ∀ q : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))),
      w (MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) q) ≤ 1 → ∀ β, φ (q.coeff β) ∈ V := by
    intro q hq β
    have h1 : MvPolynomial.eval₂ j (fun a => ι (pF a)) (MvPolynomial.map φ q) ∈ W := by
      rw [MvPolynomial.eval₂_map]; exact (W.valuation_le_one_iff _).1 hq
    have h2 := hW3 _ h1 β
    rwa [MvPolynomial.coeff_map] at h2
  have hrQ : rt ^ Q = AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) (zL ED s₀) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at h
    exact h
  -- the root is integral where `z` is
  have hrootV : zL ED s₀ ∈ P.1 → φ rt ∈ V := by
    intro hzP
    have hV' : φ rt ^ Q ∈ V := by
      rw [← map_pow, hrQ]; exact (hP _).2 hzP
    by_contra hnot
    have hinv := (V.mem_or_inv_mem (φ rt)).resolve_left hnot
    have hr0 : φ rt ≠ 0 := fun h0 => hnot (h0 ▸ zero_mem V)
    have : φ rt = φ rt ^ Q * (φ rt)⁻¹ ^ (Q - 1) := by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hr0), ← pow_succ']
      congr 1; omega
    exact hnot (this ▸ mul_mem hV' (pow_mem hinv _))
  -- conversely, a root in `V` puts `z` in `P`
  have hzV : φ rt ∈ V → zL ED s₀ ∈ P.1 := by
    intro hr
    have : φ (AdjoinRoot.of _ (zL ED s₀)) ∈ V := by rw [← hrQ, map_pow]; exact pow_mem hr _
    exact (hP _).1 this
  have hwT : ∀ y : Lf, w (j y) ≤ 1 ↔ y ∈ V := fun y => by
    rw [hwdef, ValuationSubring.valuation_le_one_iff]; exact hW2 y
  have hcc : ∀ z : ℂ, w (ι (cC z)) ≤ 1 := fun z => by
    by_cases hz0 : z = 0
    · rw [hz0, map_zero, map_zero, map_zero]; exact zero_le_one
    · exact (hw _ ((map_ne_zero (algebraMap ℂ (Fp m₁ m₂ m₃))).2 hz0)).le
  have hzPs : zL ED s₀ ∈ Ps.1 := by
    have hne : zL ED s₀ - 1 ≠ 0 := fun h0 => by rw [h0] at hPs; simp [Place.ord] at hPs
    have h1 : zL ED s₀ - 1 ∈ Ps.1 := (mem_iff_ord hz Ps hne).2 (by omega)
    have := add_mem h1 (one_mem Ps.1); rwa [sub_add_cancel] at this
  -- the finite part: `w(T) ≤ 1`
  have hfin : zL ED s₀ ∈ P.1 →
      (w (ι TF) < 1 ∨ (w (ι TF) = 1 ∧ ∀ n < m, w (ι (TF - cC (zeta Q ^ n))) = 1)) ∨
        (∃ n < m, w (ι (TF - cC (zeta Q ^ n))) < 1) := by
    intro hzP
    have hT1 : w (ι TF) ≤ 1 := by rw [hT]; exact (hwT _).2 (hrootV hzP)
    by_cases hc : (w (ι TF) < 1 ∨ (w (ι TF) = 1 ∧ ∀ n < m, w (ι (TF - cC (zeta Q ^ n))) = 1))
    · exact Or.inl hc
    · right
      push Not at hc
      have hT1' : w (ι TF) = 1 := le_antisymm hT1 hc.1
      obtain ⟨n, hn, hne⟩ := hc.2 hT1'
      refine ⟨n, hn, lt_of_le_of_ne ?_ hne⟩
      rw [map_sub]; exact le_trans (Valuation.map_sub w _ _) (max_le hT1 (hcc _))
  refine ⟨fun hPe hzP => ?_, fun hPe hzP => ?_, fun hPe => ?_⟩
  · -- `P ≠ Ps`, over a finite `z`
    rcases hfin hzP with hc | ⟨n, hn, hlt⟩
    · have h1 := (HI Ω ι ψb hψ _ w hw).1 hc
      rw [hΛ] at h1
      exact hcoef g h1 β
    · have hx : ∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃)) := by
        by_contra hcon
        push Not at hcon
        have hsub : ∀ x ∈ Ps.1, x ∈ P.1 := fun x hx =>
          (hP x).1 ((hW2 _).1 (by rw [← hL]; exact (W.valuation_le_one_iff _).1 (hcon x hx)))
        have hne' : ∃ y ∈ P.1, y ∉ Ps.1 := by
          by_contra h2
          push Not at h2
          exact hPe (Subtype.ext (SetLike.ext fun x => ⟨h2 x, hsub x⟩))
        exact P.2.2 (SetLike.ext fun x => ⟨fun _ => trivial, fun _ => eq_top_of_place_lt hz Ps P.1 hsub hne' x⟩)
      have h1 := HP1 Ω ι ψb hψ _ w hw ⟨n, hn, hlt⟩ hx
      rw [hΛ] at h1
      exact hcoef g h1 β
  · -- `P ≠ Ps`, over `z = ∞`: `w(T) > 1`
    have hT1 : 1 < w (ι TF) := by
      by_contra hle
      push Not at hle
      rw [hT] at hle
      exact hzP (hzV ((hwT _).1 hle))
    have hz0 : zL ED s₀ ≠ 0 := fun h0 => hz (h0 ▸ isAlgebraic_zero)
    have hri : φ rt * φ (rootInv (zL ED s₀) Q) = 1 := by
      rw [← map_mul, hrt, root_mul_rootInv hz0 hQ, map_one]
    have hjri : j (φ (rootInv (zL ED s₀) Q)) = (ι TF)⁻¹ := by
      have h1 : j (φ rt) * j (φ (rootInv (zL ED s₀) Q)) = 1 := by rw [← map_mul, hri, map_one]
      rw [← hT] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hT0 : ι TF ≠ 0 := fun h0 => by rw [h0, map_zero] at hT1; exact not_lt.2 zero_le_one hT1
    have h1 := (HI Ω ι ψb hψ _ w hw).2 hT1
    have e : MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a))
        (MvPolynomial.C (rootInv (zL ED s₀) Q ^ kQ) * g) = (ι TF)⁻¹ ^ kQ * Mu Ω ι ψb := by
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ← hΛ, RingHom.comp_apply, map_pow, map_pow, hjri]
    have h2 : w (MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a))
        (MvPolynomial.C (rootInv (zL ED s₀) Q ^ kQ) * g)) ≤ 1 := by
      rw [e, map_mul, map_pow, map_inv₀]
      have hpos : 0 < w (ι TF) ^ kQ := pow_pos (lt_trans zero_lt_one hT1) _
      calc (w (ι TF))⁻¹ ^ kQ * w (Mu Ω ι ψb) ≤ (w (ι TF))⁻¹ ^ kQ * w (ι TF) ^ kQ := by
            gcongr
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ ((map_ne_zero w).2 hT0), one_pow]
    have h3 := hcoef _ h2 β
    rwa [MvPolynomial.coeff_C_mul] at h3
  · -- `P = Ps`
    subst hPe
    have hrV := hrootV hzPs
    rcases hfin hzPs with hc | ⟨n, hn, hlt⟩
    · have h1 := (HI Ω ι ψb hψ _ w hw).1 hc
      rw [hΛ] at h1
      have h2 := hcoef g h1 β
      rw [map_mul]
      exact mul_mem (aeval_mem_of_mem φ V hCA hrV _) h2
    · have h1 := HS Ω ι ψb hψ _ w hw n hn hlt
      have e : ι (TF - cC (zeta Q ^ n)) * Mu Ω ι ψb = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a))
          (MvPolynomial.C (rt - algebraMap ℂ (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) (zeta Q ^ n)) * g) := by
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ← hΛ]
        congr 1
        rw [RingHom.comp_apply, map_sub, map_sub, map_sub, hT, iota_cC ED s₀ Q cl φ ι ψb j hψ hL]
        rfl
      rw [e] at h1
      have h2 := hcoef _ h1 β
      rw [MvPolynomial.coeff_C_mul] at h2
      have hroot0 : (hPoly0 Q (m - 1)).eval (zeta Q ^ n) = 0 := hPoly0_root hQ (by omega)
      obtain ⟨h', hh'⟩ : (Polynomial.X - Polynomial.C (zeta Q ^ n)) ∣ hPoly0 Q (m - 1) :=
        Polynomial.dvd_iff_isRoot.2 hroot0
      have e2 : Polynomial.aeval rt (hPoly0 Q (m - 1)) * g.coeff β =
          Polynomial.aeval rt h' *
            ((rt - algebraMap ℂ (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) (zeta Q ^ n)) * g.coeff β) := by
        rw [hh', map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; ring
      rw [e2, map_mul]
      exact mul_mem (aeval_mem_of_mem φ V hCA hrV _) h2

/-- the datum gives the shifted one-pole function in valuation form -/
theorem onePoleValAtK_of_data {T : Trio m₁ m₂ m₃} {ED : EigenData T} {s₀ : Fin ED.n} {Q : ℕ} [NeZero Q] {kQ : ℕ}
    (hD : QOnePoleDataAt ED s₀ Q kQ) :
    ∃ Ps : Place (LField ED s₀), Ps.ord (zL ED s₀ - 1) = 1 ∧ OnePoleValAtK (zL ED s₀) Ps (1 / 4) Q kQ := by
  classical
  obtain ⟨cl, hdet, m, Mu, g, Ps, hm1, hmQ, hm4, hPs, hg, HI, HS, HP1, Ω, _, ι, ψb, Γ, _, w, hψ, hw, hPsw, hpole⟩ := hD
  obtain ⟨β, L, _, φ, V, hV, hβ⟩ := pole_witnessT ED s₀ Q cl Mu g hg Ps Ω ι ψb Γ w hψ hw hPsw hpole
  obtain ⟨h, c, s₀', N, hh, -, hmul, hN, hzero⟩ := onePole_countK hm1 hmQ hm4
  refine ⟨Ps, hPs, g.coeff β, h, c, s₀', N, hmul, hN, hzero, ?_, L, inferInstance, φ, V, hV, hβ⟩
  intro Lf _ φ' V' P hP
  have key := point_regularTK ED s₀ Q kQ cl hdet m hm1 Mu g hg HI HS Ps hPs HP1 Lf φ' V' P hP β
  rw [hh]
  exact key

/-- **the glue**: `OnePoleGridK` from one-pole data at arbitrarily large `Q` with `k_Q ≤ εQ + C`, `8 deg(z) ε < 1` -/
theorem onePoleGridK_of_data {T : Trio m₁ m₂ m₃} {ED : EigenData T} {s₀ : Fin ED.n}
    (h : ∃ (ε : ℝ) (C : ℕ), 0 < ε ∧ 8 * (degZ ED s₀ : ℝ) * ε < 1 ∧
      ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ ∃ _ : NeZero Q, ∃ kQ : ℕ, (kQ : ℝ) ≤ ε * Q + C ∧ QOnePoleDataAt ED s₀ Q kQ) :
    OnePoleGridK ED s₀ := by
  obtain ⟨ε, C, hε, h8, H⟩ := h
  have hz := zL_transcendental ED s₀
  haveI := LField_finite ED s₀
  refine ⟨ε, C, hε, h8, fun Q₀ => ?_⟩
  obtain ⟨Q, hQ₀, hNZ, kQ, hkQ, hD⟩ := H Q₀
  have hQ : 0 < Q := Nat.pos_of_ne_zero hNZ.out
  obtain ⟨Ps, hPs, hV⟩ := onePoleValAtK_of_data hD
  exact ⟨Q, hQ₀, hQ, kQ, hkQ, Ps, hPs, onePoleAtK_of_val hz hQ hV⟩

/-! ## Part B — FROZEN statements -/

/-- the closed pattern (all lists closed: the quarter's grid `QC.ListGrid` and section `fieldXRange`) -/
def clC : Fin 3 → Bool := fun _ => true

section frozen

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- **the quarter section class, closed, vector form**: `h_a = Σ_{u ∈ digitsK} c_{a,u}(p) T^u`, the digits of the
closed arcs widened by `k_Q` at the top -/
def IsSectionFieldKc (kQ : ℕ) (h : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Prop :=
  ∀ a, h a = ∑ u ∈ digitsK T Q clC kQ a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * TF ^ u

/-- a datum `(Ω, ι, ψb)` compatible with a root embedding `κ` for the grid pattern `cl` (`CompatT` with `cl`) -/
def CompatTcl (cl : Fin 3 → Bool) (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) {Ω : Type} [Field Ω]
    (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω) : Prop :=
  ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (κ (algebraMap _ (Trio.KT m₁ m₂ m₃) f)) = ι (substT T Q cl f)

/-- **a datum at a point of `𝒮`**: a root embedding `κ`, a compatible `(Ω, ι, ψb)` (closed grid), `w` trivial on
`ℂ(p)`, centred at `ζ^n` for some `n < ⌊aQ⌋` -/
def SDatum (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
    (ψb : Kbar m₁ m₂ m₃ →+* Ω) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ) : Prop :=
  IsRootEmb Q κ ∧ CompatTcl T Q clC κ ι ψb ∧ (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) ∧
    ∃ n < ⌊T.A.mass * Q⌋₊, w (ι (TF - cC (zeta Q ^ n))) < 1

/-- the section's field over `ℂ(T, x)` with powers in `[⌈Q b_a⌉, ⌊Q e_a⌋ + k_Q]` (as in `QuarterSectionY0P`) -/
def qWinField (kQ : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃ :=
  fieldXRange T Q (fun a => ⌈(Q : ℝ) * T.startOf a⌉) (fun a => ⌊(Q : ℝ) * T.endOf a⌋ + kQ) c

end frozen

/-- **FROZEN STATEMENT (block I at the quarter, closed, vector form)** — w3-norm.tex l.178–181, l.139–146: for the
substituted field `h` of a section of the closed class with shift `k_Q`, every `λ_s` (`d_s ≠ 0`) is integral at
valuations trivial on `ℂ(p)` over `T = 0` and over finite `T ≠ 0` away from `ζ^n`, `n < ⌊aQ⌋`, and has
`w(λ_s) ≤ w(T)^{k_Q}` over `T = ∞` -/
def QIntegralOffSKc : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T),
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∀ (kQ : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (h : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃),
      (contract (QM.T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA QM.T Q clC)).mulVec h = 0 →
      IsSectionFieldKc QM.T Q kQ h c →
    ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA QM.T Q clC f)) →
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ s : Fin ED.n, ED.d s ≠ 0 →
        ((w (ι TF) < 1 ∨ (w (ι TF) = 1 ∧
            ∀ n < ⌊QM.T.A.mass * Q⌋₊, w (ι (TF - cC (zeta Q ^ n))) = 1)) →
          w (PInt.lamL ED ψb s (fun a => ι (h a))) ≤ 1) ∧
        (1 < w (ι TF) → w (PInt.lamL ED ψb s (fun a => ι (h a))) ≤ w (ι TF) ^ kQ)

/-- **FROZEN STATEMENT (block S0 at the quarter, closed, vector form)** — at most simple poles at `ζ^n`,
`n < ⌊aQ⌋` (the simple zeros of the closed list determinants) -/
def QSimplePoleSKc : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T),
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∀ (kQ : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (h : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃),
      (contract (QM.T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA QM.T Q clC)).mulVec h = 0 →
      IsSectionFieldKc QM.T Q kQ h c →
    ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA QM.T Q clC f)) →
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ n < ⌊QM.T.A.mass * Q⌋₊, w (ι (TF - cC (zeta Q ^ n))) < 1 →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (ι (TF - cC (zeta Q ^ n)) * PInt.lamL ED ψb s (fun a => ι (h a))) ≤ 1

/-- **FROZEN STATEMENT (the pole statement; paper lem:w3-section (a), (b), w3-norm.tex)** — for `0 < ε < η` and
large admissible `Q`: a section of `𝒰_Q` (its field over `ℂ(T, x)` with powers in `[⌈Q b_a⌉, ⌊Q e_a⌋ + ⌊εQ⌋ + C]`,
a kernel field) on which every member `s` of `Δ` has a pole at some point of `𝒮`, for some datum -/
def QSectionPoleK : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∃ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q ∧
        KernelT QM.T Q (qWinField QM.T Q (⌊ε * Q⌋₊ + C) c) ∧
        ∀ s ∈ QC2.galOrbit ED i₀, ∃ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (Ω : Type) (_ : Field Ω)
          (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω) (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ)
          (w : Valuation Ω Γ), SDatum QM.T Q κ ι ψb w ∧
          1 < w (ψb (lamT ED s κ (qWinField QM.T Q (⌊ε * Q⌋₊ + C) c)))

/-- **FROZEN STATEMENT (the per-branch statement; lem:w3-polar (c), w3-norm.tex l.181–184)** — for large admissible
`Q`, every section of `𝒰_Q` (any window) and every `s ∈ Δ`: (a) the data at points of `𝒮` at which `λ_s` has a
pole all induce the same valuation ring on `𝕃_s` (the same point `P_*` of the curve for every `ξ ∈ 𝒮`);
(b) at such a datum the value of every nonzero element of `𝕃_s` is a power of the value of `z − 1`
(`P_*` is unramified over `z = 1`) -/
def QPerBranchK : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
    ∀ (kQ : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
      qWinField QM.T Q kQ c ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q →
      KernelT QM.T Q (qWinField QM.T Q kQ c) →
    ∀ s ∈ QC2.galOrbit ED i₀,
      (∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
        (ψb : Kbar m₁ m₂ m₃ →+* Ω) (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        SDatum QM.T Q κ ι ψb w → 1 < w (ψb (lamT ED s κ (qWinField QM.T Q kQ c))) →
      ∀ (κ' : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (Ω' : Type) [Field Ω'] (ι' : FTA m₁ m₂ m₃ →+* Ω')
        (ψb' : Kbar m₁ m₂ m₃ →+* Ω') (Γ' : Type) [LinearOrderedCommGroupWithZero Γ'] (w' : Valuation Ω' Γ'),
        SDatum QM.T Q κ' ι' ψb' w' → 1 < w' (ψb' (lamT ED s κ' (qWinField QM.T Q kQ c))) →
      ∀ x : LField ED s, w (ψb (x : Kbar m₁ m₂ m₃)) ≤ 1 ↔ w' (ψb' (x : Kbar m₁ m₂ m₃)) ≤ 1) ∧
      (∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
        (ψb : Kbar m₁ m₂ m₃ →+* Ω) (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        SDatum QM.T Q κ ι ψb w → 1 < w (ψb (lamT ED s κ (qWinField QM.T Q kQ c))) →
      ∀ x : LField ED s, x ≠ 0 →
        ∃ k : ℤ, w (ψb (x : Kbar m₁ m₂ m₃)) = w (ψb ((zL ED s - 1 : LField ED s) : Kbar m₁ m₂ m₃)) ^ k)

end Sep

end S45

end Circle

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

/-! ## Part C — the split of `QSectionPoleK` (argument): (i) the section, (ii) its poles -/

/-- **FROZEN STATEMENT (i): the section with the non-`g x` clause** (paper lem:w3-section (a)): for `0 < ε < η`
and large admissible `Q` a section of `𝒰_Q`, its field over `ℂ(T, x)` with powers in
`[⌈Q b_a⌉, ⌊Q e_a⌋ + ⌊εQ⌋ + C]`, a kernel field, and not proportional to `x` (`Y ≠ g x` for every `g ∈ ℂ(T, x)`) -/
def QSectionNonGxK : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∃ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q ∧
        KernelT QM.T Q (qWinField QM.T Q (⌊ε * Q⌋₊ + C) c) ∧
        ∀ g : Trio.KT m₁ m₂ m₃, qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ≠ g • Trio.varX

/-- **FROZEN STATEMENT (ii): the poles of such a section** (paper lem:w3-section (b), by contradiction with
lem:w3-polar (b), the short test Q22 `Circle.quarter_shortTest` and (i)): given `QuarterPolarB`, for `0 < ε < η₀`,
every `C` and large admissible `Q`, every section of `𝒰_Q` with window `⌊εQ⌋ + C`, a kernel field not proportional
to `x`, has for every `s ∈ Δ` a pole at some point of `𝒮` (some datum, `SDatum`: `ζ^n`, `n < ⌊aQ⌋ = Q/4`) -/
def QSectionPoleOfNonGxK : Prop :=
  QC2.QuarterPolarB →
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ ε : ℝ, 0 < ε → ε < η₀ → ∀ C : ℕ, ∃ (q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∀ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q →
        KernelT QM.T Q (qWinField QM.T Q (⌊ε * Q⌋₊ + C) c) →
        (∀ g : Trio.KT m₁ m₂ m₃, qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ≠ g • Trio.varX) →
        ∀ s ∈ QC2.galOrbit ED i₀, ∃ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (Ω : Type) (_ : Field Ω)
          (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω) (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ)
          (w : Valuation Ω Γ), SDatum QM.T Q κ ι ψb w ∧
          1 < w (ψb (lamT ED s κ (qWinField QM.T Q (⌊ε * Q⌋₊ + C) c)))

/-- **(i) + (ii) ⟹ `QSectionPoleK`** -/
theorem qSectionPoleK_of (hi : QSectionNonGxK) (hii : QSectionPoleOfNonGxK) (hb : QC2.QuarterPolarB) :
    QSectionPoleK := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨η₁, hη₁, H1⟩ := hi QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨η₂, hη₂, H2⟩ := hii hb QM S3 ED hd i₀ hd1 hpol hΔ
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun ε hε hεη => ?_⟩
  obtain ⟨C, q₁, Q₁, hq₁, K1⟩ := H1 ε hε (lt_of_lt_of_le hεη (min_le_left _ _))
  obtain ⟨q₂, Q₂, hq₂, K2⟩ := H2 ε hε (lt_of_lt_of_le hεη (min_le_right _ _)) C
  refine ⟨C, q₁ * q₂, max Q₁ Q₂, Nat.mul_pos hq₁ hq₂, fun Q _ hadm hQ => ?_⟩
  have ha1 : Admissible q₁ Q := ⟨hadm.1, (dvd_mul_right _ _).trans hadm.2⟩
  have ha2 : Admissible q₂ Q := ⟨hadm.1, (dvd_mul_left _ _).trans hadm.2⟩
  obtain ⟨c, hU, hK, hgx⟩ := K1 Q ha1 (le_of_max_le_left hQ)
  exact ⟨c, hU, hK, K2 Q ha2 (le_of_max_le_right hQ) c hU hK hgx⟩

end Sep

end S45

end Circle
