import P.QD.QD2Laurent
import P.QD.QD2Grid

/-!
# QD/QD3Section — `QuarterSectionNormInput` from Q29 and a Poles statement in `p`-coordinates

`QD2.QuarterSectionNormInput` (P/QD/QD2Spec) asks, per active orbit and for large `Q`, for a polynomial representative
`y` (in `T` and `x`) of a section `Y = y / Δ₁` of `𝒰_Q`, the norm of `y` up to a denominator `D₂ ∈ ℂ[T]`, and at
generic `p₀` a bound on the poles of `g = N(Y)(·, p₀)`. Here it is reduced to

* **`Q29Input`**: the conclusion of Q29 (`Circle.quarter_section`, P/Circle/Q29Statements) for every
  active orbit (`q29Input_of_planner` gets it from the original statement and `QuarterUnitaryRankBound`);
* **`QuarterPolesInput`** (named input; `w3-norm.tex` l.119–121 "`N ∈ ℂ(T)[p]`" and l.139–145 "Poles of `N`"): for a
  section `Y = fieldXRange c` of form (coefficients `c a u ∈ ℂ[p]` of degree `≤ C`, powers
  `[⌈Q b_a⌉, ⌊Q e_a⌋ + ⌊εQ⌋ + C]`) with values in `𝒰_Q` and `ℓ^ι_s(Y) ≠ 0` for `s ∈ Δ`, the norm
  `N = ∏_{s∈Δ} ℓ^ι_s(Y)` is `n / D₂(T)` with `n ∈ ℂ[T, x]`, `D₂` with roots in `{0} ∪ 𝒮`, and at generic `p₀` the
  rational function `N(T, G(T)ᵗ p₀) = n(T, G(T)ᵗ p₀) / D₂(T)` is nonzero with at most `aQ + |Δ| εQ + C'` poles on `ℙ¹`
  (`C'` depending on `ε`, `C` and the orbit only).

Proved here:
* `exists_substLift`: a lift `ι : K̄ → K̄` of `z ↦ T^Q` exists;
* `gL`, `gmat_eq_map`, `exists_detPoly`: `T^K det G(T)ᵗ = P(T)` with `P ∈ ℂ[T]` nonzero, roots in `{0} ∪ 𝒮`
  (block structure of `G` and `QD2.gPol_det_root`); with `QD2.exists_poly_rep` this gives the representative
  `y = T^M P(T)^C · Y` (`exists_rep`);
* **`quarterSectionNormInput_of`**: `Q29Input → QuarterPolesInput → QD2.QuarterSectionNormInput`.

Grid note (the finding): the tree's `G` uses `ζ^{j u}` (0-based `j`), so `det G(1) = 0` and `T = 1` (`k = 0`) is in
`𝒮 = {ζ^k : k < Q/4}`; every count here is in that indexing and the root sets include `T = 1`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open QC QD QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kf" => Kzx m₁ m₂ m₃

/-! ### a lift of `z ↦ T^Q` to `K̄` -/

/-- `K̄` as a `ℂ(z,x)`-algebra through `z ↦ T^Q` (not an instance) -/
def twAlg (Q : ℕ) (hQ : 0 < Q) : Algebra Kf 𝕂 := ((algebraMap Kf 𝕂).comp (psiK Q hQ)).toAlgebra

/-- **a lift `ι` of the substitution `z ↦ T^Q` exists** -/
theorem exists_substLift (Q : ℕ) (hQ : 0 < Q) : ∃ ι : 𝕂 →+* 𝕂, IsSubstLift Q ι := by
  have htf : Module.IsTorsionFree Kf 𝕂 := inferInstance
  have halg : Algebra.IsAlgebraic Kf 𝕂 := inferInstance
  have htf' := (@Module.isTorsionFree_iff_algebraMap_injective Kf 𝕂 _ _ (twAlg Q hQ) _ _).2
    (RingHom.injective ((algebraMap Kf 𝕂).comp (psiK Q hQ)))
  let φ := @IsAlgClosed.lift 𝕂 _ _ Kf _ _ 𝕂 _ _ _ (twAlg Q hQ) htf htf' halg
  let ψ : 𝕂 →+* 𝕂 := @AlgHom.toRingHom Kf 𝕂 𝕂 _ _ _ _ (twAlg Q hQ) φ
  have hφ : ∀ r : Kf, ψ (algebraMap Kf 𝕂 r) = algebraMap Kf 𝕂 (psiK Q hQ r) :=
    fun r => @AlgHom.commutes Kf 𝕂 𝕂 _ _ _ _ (twAlg Q hQ) φ r
  refine ⟨ψ, fun f => ?_⟩
  show ψ (algebraMap Kf 𝕂 (algebraMap 𝒜 Kf f)) = _
  rw [hφ, psiK_algebraMap]
  rfl

/-! ### the determinant of `G(T)ᵗ` -/

/-- `G(T)` with Laurent polynomial entries over `ℂ` -/
def gL (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial ℂ) :=
  fun a' a => if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q (fun _ => true) a, LaurentPolynomial.C (gC T Q a' a u) * LaurentPolynomial.T u
  else 0

/-- `ℂ[T, T⁻¹] → ℂ(T, x)` -/
def phiT : LaurentPolynomial ℂ →ₐ[ℂ] Kf := evU (Units.mk0 Trio.varT varT_ne_zero)

theorem phiT_C_mul_T (c : ℂ) (u : ℤ) :
    phiT (LaurentPolynomial.C c * LaurentPolynomial.T u : LaurentPolynomial ℂ) =
      algebraMap ℂ Kf c * (Trio.varT : Kf) ^ u := by
  rw [map_mul, phiT, evU_C, evU_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem gmat_eq_map (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] :
    T.Gmat Q (fun _ => true) = (gL T Q).map phiT := by
  ext a' a
  simp only [Trio.Gmat, gL, Matrix.map_apply]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [phiT_C_mul_T]
    rfl
  · rw [map_zero]

theorem evC_gL (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (t : ℂ) (ht : t ≠ 0) (a' a : Idx m₁ m₂ m₃) :
    evC t ht (gL T Q a' a) = gval T Q (Units.mk0 t ht) a' a := by
  simp only [gL, gval]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, evC, evU_C, evU_T]
    rfl
  · rw [map_zero]

/-- a zero of `det G(t)` on `ℂ^×` lies in `𝒮` (block structure + `QD2.gPol_det_root`) -/
theorem gval_det_root (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l)
    (t : ℂ) (ht : t ≠ 0)
    (h : (Matrix.of fun a' a => gval QM.T Q (Units.mk0 t ht) a' a).det = 0) :
    ∃ k < Q / 4, t = zeta Q ^ k := by
  classical
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
    by_contra hno; push Not at hno; exact hv0 (funext hno)
  set l := listOf b
  obtain ⟨m, e, B, E, hBE, hord, hwrap, hdig, hU, hj, hR⟩ := hgrid l
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq := isPrimitiveRoot_zeta Q
  -- the block of list `l` kills the restriction of `v`
  have hblock : (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gval QM.T Q (Units.mk0 t ht) a'.1 a.1).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun a => v a.1, fun h0 => hb (congrFun h0 ⟨b, rfl⟩), funext fun a' => ?_⟩
    have h1 := congrFun hv a'.1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1 ⊢
    rw [← h1]
    have hz : ∀ a : Idx m₁ m₂ m₃, listOf a ≠ l → gval QM.T Q (Units.mk0 t ht) a'.1 a * v a = 0 := by
      intro a ha
      simp only [gval, a'.2]
      rw [if_neg (fun h' => ha h'.symm), zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a => listOf a = l))
      (fun a _ ha => hz a (by simpa using ha))]
    exact (Finset.sum_subtype (Finset.univ.filter fun a => listOf a = l) (p := fun a => listOf a = l)
      (fun a => by simp) (fun a => gval QM.T Q (Units.mk0 t ht) a'.1 a * v a)).symm
  rw [gval_eq_gMat QM Q l e B E hdig hU hj, Units.val_mk0, det_gMat (q := zeta Q) e B E hBE t ht,
    mul_eq_zero] at hblock
  rcases hblock with h1 | h1
  · obtain ⟨n, hn, rfl⟩ := gPol_det_root e hq hQ B E hBE hord hwrap h1
    exact ⟨n, hR ▸ hn, by rw [zpow_natCast]⟩
  · exact absurd h1 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ ht)

/-- **`T^K det G(T)ᵗ = P(T)`** with `P ≠ 0` and the roots of `P` in `{0} ∪ 𝒮` -/
theorem exists_detPoly (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l) :
    ∃ (K : ℕ) (P : Polynomial ℂ), P ≠ 0 ∧ (∀ t, P.IsRoot t → t = 0 ∨ ∃ k < Q / 4, t = zeta Q ^ k) ∧
      (Trio.varT : Kf) ^ K * (QM.T.Gmat Q (fun _ => true)).transpose.det = Polynomial.aeval Trio.varT P := by
  classical
  obtain ⟨K, P, hP⟩ := LaurentPolynomial.exists_T_pow (gL QM.T Q).det
  have hroot : ∀ t, P.IsRoot t → t = 0 ∨ ∃ k < Q / 4, t = zeta Q ^ k := by
    intro t htP
    by_cases ht : t = 0
    · exact Or.inl ht
    right
    have h1 := congrArg (evC t ht) hP
    rw [evC_toLaurent, map_mul, evC_T, Polynomial.IsRoot.def.1 htP] at h1
    have h2 : evC t ht (gL QM.T Q).det = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h (zpow_ne_zero _ ht)
    rw [AlgHom.map_det] at h2
    apply gval_det_root QM Q hgrid t ht
    convert h2 using 2
    ext a' a
    simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply]
    exact (evC_gL QM.T Q t ht a' a).symm
  refine ⟨K, P, ?_, hroot, ?_⟩
  · rintro rfl
    -- `t = 2` would be a root, but `2 ∉ 𝒮`
    rcases hroot 2 (by simp) with h | ⟨k, -, hk⟩
    · norm_num at h
    · have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
      have h2 : (2 : ℂ) ^ Q = 1 := by
        rw [hk, ← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_zeta Q).pow_eq_one, one_pow]
      have h3 : (1 : ℝ) < 2 ^ Q := one_lt_pow₀ (by norm_num) hQ.ne'
      have h4 := congrArg Complex.re h2
      norm_cast at h4
      have h5 : ((2 : ℝ) ^ Q) = 1 := by exact_mod_cast h4
      linarith
  · have h1 := congrArg (phiT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) hP
    rw [phiT, evU_toLaurent, Units.val_mk0, map_mul, ← phiT] at h1
    have e1 : phiT (LaurentPolynomial.T (K : ℤ)) = (Trio.varT : Kf) ^ K := by
      rw [phiT, evU_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_natCast]
    rw [h1, e1, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.det_transpose, gmat_eq_map, mul_comm]

/-! ### the polynomial representative -/

theorem isLaurentElt_mono {e : Kf} {M : ℕ} (h : ∃ f : 𝒜, (Trio.varT : Kf) ^ M * e = algebraMap 𝒜 Kf f)
    {M' : ℕ} (hM : M ≤ M') : ∃ f : 𝒜, (Trio.varT : Kf) ^ M' * e = algebraMap 𝒜 Kf f := by
  obtain ⟨f, hf⟩ := h
  refine ⟨X none ^ (M' - M) * f, ?_⟩
  rw [map_mul, ← hf, map_pow]
  rw [show (Trio.varT : Kf) ^ M' = Trio.varT ^ (M' - M) * Trio.varT ^ M by
    rw [← pow_add, Nat.sub_add_cancel hM]]
  rw [mul_assoc]
  rfl

theorem algebraMap_aeval_X_none (g : Polynomial ℂ) :
    algebraMap 𝒜 Kf (Polynomial.aeval (X none) g) = Polynomial.aeval (Trio.varT : Kf) g := by
  rw [show (Trio.varT : Kf) = IsScalarTower.toAlgHom ℂ 𝒜 Kf (X none) from rfl, Polynomial.aeval_algHom_apply]
  rfl

/-- **the representative**: `algebraMap y_a = Δ₁(T) · Y_a` with `Δ₁ ≠ 0`, roots in `{0} ∪ 𝒮` -/
theorem exists_rep (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → R₀) {C : ℕ} (hc : ∀ a u, (c a u).totalDegree ≤ C) :
    ∃ (y : Idx m₁ m₂ m₃ → 𝒜) (Δ₁ : Polynomial ℂ), Δ₁ ≠ 0 ∧
      (∀ t, Δ₁.IsRoot t → t = 0 ∨ ∃ k < Q / 4, t = zeta Q ^ k) ∧
      ∀ a, algebraMap 𝒜 Kf (y a) = Polynomial.aeval (Trio.varT : Kf) Δ₁ * fieldXRange QM.T Q lo hi c a := by
  classical
  obtain ⟨K, P, hP0, hProot, hP⟩ := exists_detPoly QM Q hgrid
  have H := fun a => exists_poly_rep QM.T Q lo hi c hc a
  choose M f hf using H
  set M₀ := Finset.univ.sup M
  have H' : ∀ a, ∃ g : 𝒜, (Trio.varT : Kf) ^ M₀ *
      ((QM.T.Gmat Q (fun _ => true)).transpose.det ^ C * fieldXRange QM.T Q lo hi c a) = algebraMap 𝒜 Kf g :=
    fun a => isLaurentElt_mono ⟨f a, hf a⟩ (Finset.le_sup (Finset.mem_univ a))
  choose g hg using H'
  refine ⟨fun a => X none ^ (K * C) * g a, P ^ C * Polynomial.X ^ M₀,
    mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ Polynomial.X_ne_zero), ?_, fun a => ?_⟩
  · intro t ht
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X,
      mul_eq_zero] at ht
    rcases ht with h | h
    · exact hProot t (pow_eq_zero_iff'.1 h).1
    · exact Or.inl (pow_eq_zero_iff'.1 h).1
  · rw [map_mul, ← hg, map_pow]
    have hT : algebraMap 𝒜 Kf (X none) = Trio.varT := rfl
    rw [hT, map_mul, map_pow, map_pow, Polynomial.aeval_X, ← hP]
    ring

/-! ### the inputs and the assembly -/

/-- the conclusion of Q29 (`Circle.quarter_section`) for every active orbit -/
def Q29Input : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∃ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c a u).totalDegree ≤ C) ∧
        fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q ∧
        ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι → ∀ s ∈ Δ,
          ∑ a, ι (ED.lam s (Pi.single a 1)) *
            algebraMap (Kzx m₁ m₂ m₃) _ (fieldXRange QM.T Q lo hi c a) ≠ 0

/-- Q29 gives `Q29Input` (under its hypothesis `QuarterUnitaryRankBound`) -/
theorem q29Input_of_planner (hQ29 : quarter_sectionStatement) (hQU : QuarterUnitaryRankBound) : Q29Input :=
  fun QM S3 ED Δ hΔ => hQ29 hQU QM S3 ED Δ hΔ

/-- Q29 with the nonvanishing for **some** lift `ι` (what the norm count uses; `∀ ι` is stronger, and
equivalent through the Galois action on `Δ`, not needed here) -/
def Q29InputSome : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∃ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c a u).totalDegree ≤ C) ∧
        fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q ∧
        ∃ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι ∧ ∀ s ∈ Δ,
          lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c)) ≠ 0

/-- `∀ ι` form gives the `∃ ι` form (a lift exists) -/
theorem q29Some_of_q29 (h29 : Q29Input) : Q29InputSome := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨η, hη, H⟩ := h29 QM S3 ED Δ hΔ
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, q₀, Q₀, hq₀, HC⟩ := H ε hε hεη
  refine ⟨C, q₀, Q₀, hq₀, fun Q _ hadm hQ => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := HC Q hadm hQ
  obtain ⟨ι, hι⟩ := exists_substLift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q hadm.1
  exact ⟨c, h1, h2, ι, hι, fun s hs => h3 ι hι s hs⟩

/-- **the Poles statement in `p`-coordinates** (`w3-norm.tex` l.119–121 and l.139–145, for a section of
form): the norm `N = ∏_{s∈Δ} ℓ^ι_s(Y)` of the section `Y = fieldXRange c` is `n / D₂(T)`, `D₂` with roots in
`{0} ∪ 𝒮`, and for generic `p₀` the function `N(T, G(T)ᵗ p₀)` is nonzero with at most `aQ + |Δ| ε Q + C'` poles on
`ℙ¹` (at most simple poles at `𝒮`, none at `0`, order `≤ |Δ| (⌊εQ⌋ + O(1))` at `∞`) -/
def QuarterPolesInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ ε : ℝ, 0 < ε → ∀ C : ℕ, ∃ C' : ℝ, ∀ Q : ℕ, ∀ [NeZero Q], (∀ l, ListGrid QM Q l) →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∀ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c a u).totalDegree ≤ C) →
        fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q →
        ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
        (∀ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c)) ≠ 0) →
        ∃ (n : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (D₂ : Polynomial ℂ), D₂ ≠ 0 ∧
          (∀ t : ℂ, D₂.IsRoot t → t = 0 ∨ ∃ k < Q / 4, t = zeta Q ^ k) ∧
          (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) *
              polyBar (Polynomial.aeval (MvPolynomial.X none) D₂) = polyBar n ∧
          ∃ c₀ : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c₀ ≠ 0 ∧ ∀ p₀ : Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval p₀ c₀ ≠ 0 →
            toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂ ≠ 0 ∧
            (ratDeg (toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂) : ℝ) ≤
              QM.T.A.mass * Q + Δ.card * ε * Q + C'

theorem specP_C (p₀ : Idx m₁ m₂ m₃ → ℂ) (r : R₀) :
    specP p₀ (LaurentPolynomial.C r) = LaurentPolynomial.C (MvPolynomial.eval p₀ r) := by
  rw [← LaurentPolynomial.single_eq_C, ← LaurentPolynomial.single_eq_C]
  exact AddMonoidAlgebra.mapRingHom_single _ _ _

theorem specP_T (p₀ : Idx m₁ m₂ m₃ → ℂ) (n : ℤ) :
    specP p₀ (LaurentPolynomial.T n : LaurentPolynomial R₀) = LaurentPolynomial.T n := by
  show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single n 1) = AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

/-- `N(T, G(T)ᵗ p₀)` of a polynomial in `T` alone is that polynomial -/
theorem toRat_specP_substX_aeval (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (p₀ : Idx m₁ m₂ m₃ → ℂ)
    (g : Polynomial ℂ) :
    toRat (specP p₀ (substX T Q (Polynomial.aeval (X none) g))) = algebraMap (Polynomial ℂ) (RatFunc ℂ) g := by
  have : (toRat.toRingHom.comp ((specP p₀).comp ((substX T Q).toRingHom.comp
      (Polynomial.aeval (X none : 𝒜)).toRingHom))) = algebraMap (Polynomial ℂ) (RatFunc ℂ) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
        AlgHom.commutes]
      rw [LaurentPolynomial.algebraMap_apply, specP_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, toRat,
        evU_C, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
      rw [substX, MvPolynomial.aeval_X]
      simp only [Option.elim]
      rw [specP_T, toRat_T, zpow_one, RatFunc.algebraMap_X]
  exact congrArg (fun φ => φ g) this

/-- **`QuarterSectionNormInput` from Q29 (some lift) and the Poles statement** -/
theorem quarterSectionNormInput_of_some (h29 : Q29InputSome) (hP : QuarterPolesInput) :
    QuarterSectionNormInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨η, hη, H⟩ := h29 QM S3 ED Δ hΔ
  obtain ⟨q₁, hq₁, Hg⟩ := exists_listGrid QM
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, q₀, Q₀', hq₀, HC⟩ := H ε hε hεη
  obtain ⟨C', HP⟩ := hP QM S3 ED Δ hΔ ε hε C
  refine ⟨C', fun Q₀ => ⟨q₀ * q₁ * (Q₀ + Q₀' + 1), ?_, fun hNZ => ?_⟩⟩
  · have : 1 ≤ q₀ * q₁ := Nat.mul_pos hq₀ hq₁
    nlinarith
  set Q := q₀ * q₁ * (Q₀ + Q₀' + 1) with hQdef
  have hQ : 0 < Q := Nat.mul_pos (Nat.mul_pos hq₀ hq₁) (by omega)
  have hadm0 : Admissible q₀ Q := ⟨hQ, dvd_mul_of_dvd_left (dvd_mul_right q₀ q₁) _⟩
  have hadm1 : Admissible q₁ Q := ⟨hQ, dvd_mul_of_dvd_left (dvd_mul_left q₁ q₀) _⟩
  have hQ₀' : Q₀' ≤ Q := by
    have : 1 ≤ q₀ * q₁ := Nat.mul_pos hq₀ hq₁
    nlinarith
  have hgrid := Hg Q hadm1
  obtain ⟨c, hcdeg, hcU, ι, hι, hcnz⟩ := HC Q hadm0 hQ₀'
  obtain ⟨n, D₂, hD₂, hD₂r, hn, c₀, hc₀0, Hc₀⟩ := HP Q hgrid c hcdeg hcU ι hι hcnz
  set Y := fieldXRange QM.T Q (fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉)
    (fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C) c with hYdef
  obtain ⟨y, Δ₁, hΔ₁, hΔ₁r, hy⟩ := exists_rep QM Q hgrid (fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉)
    (fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C) c hcdeg
  set A := (Polynomial.aeval (X none) Δ₁ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) with hA
  refine ⟨hgrid, y, A ^ Δ.card * n, D₂, Δ₁, ι, hι, ?_, hD₂, hΔ₁, ?_, ?_, c₀, hc₀0, ?_⟩
  · have : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (y a)) = Polynomial.aeval (Trio.varT : Kzx m₁ m₂ m₃) Δ₁ • Y :=
      funext fun a => by rw [hy a]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ hcU
  · intro t ht
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at ht
    rcases ht with h | h
    · exact hD₂r t h
    · exact hΔ₁r t h
  · have hbar : (fun a => polyBar (y a)) = (polyBar A) • toBar Y := by
      funext a
      simp only [polyBar, toBar, Pi.smul_apply, smul_eq_mul]
      rw [hy a, map_mul, hA, algebraMap_aeval_X_none]
    rw [hbar, Finset.prod_congr rfl (fun s _ => lamT_smul ED ι s (polyBar A) (toBar Y)),
      Finset.prod_mul_distrib, Finset.prod_const, mul_assoc, hn]
    simp only [polyBar, map_mul, map_pow]
  · intro p₀ hp₀
    obtain ⟨h1, h2⟩ := Hc₀ p₀ hp₀
    have hΔ₁' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Δ₁ ≠ 0 := RatFunc.algebraMap_ne_zero hΔ₁
    have key : toRat (specP p₀ (substX QM.T Q (A ^ Δ.card * n))) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (D₂ * Δ₁ ^ Δ.card) =
        toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂ := by
      rw [map_mul (substX QM.T Q), map_pow, map_mul (specP p₀), map_pow, map_mul toRat, map_pow, hA,
        toRat_specP_substX_aeval, map_mul (algebraMap (Polynomial ℂ) (RatFunc ℂ)), map_pow,
        mul_comm (algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂), mul_div_mul_left _ _ (pow_ne_zero _ hΔ₁')]
    rw [key]
    exact ⟨h1, h2⟩

/-- **`QuarterSectionNormInput` from Q29 and the Poles statement** -/
theorem quarterSectionNormInput_of (h29 : Q29Input) (hP : QuarterPolesInput) : QuarterSectionNormInput :=
  quarterSectionNormInput_of_some (q29Some_of_q29 h29) hP

end Circle.QD3
