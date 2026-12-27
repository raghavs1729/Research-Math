import P.QC.QC2CPChain
import P.QC.QC2CPConst
import P.QC.QC2CPEchelon

/-!
# QC/QC2CPStep2 — step 2 of `lem:w3-cp`: `𝖥 ∈ ℂ(P)` (`CPStep2`) from `QuarterIntegral` and the Pfaffian window

`cpStep2_of : QuarterIntegral → (∀ QM, PsiWindow QM) → CPStep2`.

Proof (w3-orbit.tex l.233–238). Put `X = ψ(c₀) T^{b₀ Q B₀} / ∏_{ξ}(T − ξ)^{b₀} ∈ ℂ(P)(T)`. By `const_of_integral`
it suffices that `X` is integral at every place `v` of the algebraic closure trivial on `ℂ(P)`. Now `X` is the
product of the `b₀` factors `ψb(C_{t j}) T^{QB₀}/∏(T − ξ)`, and each factor is `κ' · det(λ_{t i}(W_k))` with
`W = ψ(w)`, `κ' = ψ(κ) T^{QB₀}/∏(T − ξ)`. By the window of the Pfaffians (`PsiWindow`) the Plücker vector
`κ' · plk(W)` lies in the window `∏_{a ∈ I} max(v(T)^{B_a}, v(T)^{E_a})`, so (`echelon_integral_ext`) the span of
`W` has a basis `h` of local sections of `ℋ_Q` at `v` with `κ' det(λ(W)) = u det(λ(h))`, `v(u) ≤ 1`; and the
entries `λ_{t i}(h_j)` are integral by `QuarterIntegral`.

Lemmas: `echelon_integral_ext` (the echelon lemma with forms over an extension field), `val_det_le_one`,
`exists_psib`, `psib_lam`, `psib_cFactor`, `linearIndependent_of_minorDet`, `toFT_T`, `toFT_T_ne_zero`,
`T_nat_sub_one_ne_zero`, `prodLin_ne_zero`, `one_le_r`, `factor_le_one` (one factor is integral), `cpStep2_of`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "Fq" => Fp m₁ m₂ m₃
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "ι" => Idx m₁ m₂ m₃

/-- the window of the Pfaffians at every place (statement of `psi_window`) -/
def PsiWindow {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) : Prop :=
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q → ∀ hG : (∀ l, QC.ListGrid QM Q l),
      ∀ (r p : ℕ), twoR QM.T = 2 * r → p + 2 * r = Fintype.card (Idx m₁ m₂ m₃) → 1 ≤ r →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (FT m₁ m₂ m₃) Γ),
        (∀ c : Fp m₁ m₂ m₃, v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.C c)) ≤ 1) →
      ∀ (I : {I : Finset (Idx m₁ m₂ m₃) // I.card = p}) (hI : I.1ᶜ.card = 2 * r),
        v (psiK QM Q hG (Matrix.pf ((omegaGen QM.T).submatrix (QC.cEmb I.1 hI) (QC.cEmb I.1 hI))) *
            algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T (∑ a : Idx m₁ m₂ m₃, ⌈(Q : ℝ) * QM.T.startOf a⌉))) ≤
          v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (∏ k ∈ Finset.range (Q / 4),
              (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ k))))) *
            v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T (Q : ℤ) - 1)) ^ (r - 1) *
            ∏ a ∈ I.1, max (v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T 1)) ^ (⌈(Q : ℝ) * QM.T.startOf a⌉ : ℤ))
                           (v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T 1)) ^ (⌊(Q : ℝ) * QM.T.endOf a⌋ : ℤ))

/-! ## general lemmas -/

section general

open Finset Matrix

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem cross_le' {a b P Q : Γ} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : a * P⁻¹ ≤ b * Q⁻¹) :
    a * Q ≤ b * P := by
  have h1 := mul_le_mul' h (le_refl (P * Q))
  have e1 : a * P⁻¹ * (P * Q) = a * Q := by rw [mul_assoc, inv_mul_cancel_left₀ hP]
  have e2 : b * Q⁻¹ * (P * Q) = b * P := by rw [mul_comm P Q, mul_assoc, inv_mul_cancel_left₀ hQ]
  rwa [e1, e2] at h1

theorem cancel_le' {x y t : Γ} (ht : t ≠ 0) (h : x * t ≤ y * t) : x ≤ y := by
  have h1 := mul_le_mul' h (le_refl t⁻¹)
  rwa [mul_inv_cancel_right₀ ht, mul_inv_cancel_right₀ ht] at h1

/-- `echelon_integral` with the linear forms over an extension field -/
theorem echelon_integral_ext {L L' : Type*} [Field L] [Field L'] [Algebra L L']
    (v : Valuation L Γ)
    {J : Type*} [Fintype J] [DecidableEq J] {p : ℕ} (w : Fin p → J → L) (hw : LinearIndependent L w)
    (c : J → L) (hc : ∀ a, c a ≠ 0) (κ : L) (Ψ : {I : Finset J // I.card = p} → L)
    (hΨ : ∀ I, κ * QC.plk w I = Ψ I ∨ κ * QC.plk w I = -Ψ I)
    (hwin : ∀ I : {I : Finset J // I.card = p}, v (Ψ I) ≤ ∏ a ∈ I.1, v (c a)) :
    ∃ (h : Fin p → J → L) (u : L), (∀ j, h j ∈ Submodule.span L (Set.range w)) ∧
      (∀ j a, v (h j a) ≤ v (c a)) ∧ v u ≤ 1 ∧
      ∀ μ : Fin p → J → L',
        algebraMap L L' κ * (Matrix.of fun i j : Fin p => ∑ a, algebraMap L L' (w j a) * μ i a).det =
          algebraMap L L' u * (Matrix.of fun i j : Fin p => ∑ a, algebraMap L L' (h j a) * μ i a).det := by
  classical
  obtain ⟨f₁, hf₁⟩ := exists_minorDet_ne_zero w hw
  have hvc : ∀ a, v (c a) ≠ 0 := fun a => (v.ne_zero_iff).2 (hc a)
  have hP : ∀ f : Fin p → J, (∏ k, v (c (f k))) ≠ 0 := fun f =>
    Finset.prod_ne_zero_iff.2 fun k _ => hvc _
  obtain ⟨f₀, -, hmax⟩ := Finset.exists_max_image (univ : Finset (Fin p → J))
    (fun f => v (minorDet w f) * (∏ k, v (c (f k)))⁻¹) ⟨f₁, mem_univ _⟩
  have hD0 : minorDet w f₀ ≠ 0 := by
    intro h0
    have h1 := hmax f₁ (mem_univ _)
    simp only [h0, map_zero, zero_mul] at h1
    exact mul_ne_zero ((v.ne_zero_iff).2 hf₁) (inv_ne_zero (hP f₁)) (nonpos_iff_eq_zero.1 h1)
  have hmax' : ∀ f, v (minorDet w f) * ∏ k, v (c (f₀ k)) ≤ v (minorDet w f₀) * ∏ k, v (c (f k)) :=
    fun f => cross_le' (hP f) (hP f₀) (hmax f (mem_univ _))
  set A : Matrix (Fin p) (Fin p) L := Matrix.of fun j k => w j (f₀ k) with hAdef
  have hA : A.det = minorDet w f₀ := rfl
  have hA0 : A.det ≠ 0 := hD0
  have hAu : IsUnit A.det := hA0.isUnit
  have hC0 : (∏ k, c (f₀ k)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc _
  refine ⟨fun j => c (f₀ j) • ∑ k, A⁻¹ j k • w k, κ * A.det * (∏ k, c (f₀ k))⁻¹, ?_, ?_, ?_, ?_⟩
  · intro j
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  · intro j a
    have hadj : A.adjugate = A.det • A⁻¹ := by
      rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hAu, one_smul]
    have e1 : minorDet w (Function.update f₀ j a) = (A.updateCol j (fun k => w k a)).det := by
      unfold minorDet
      congr 1
      ext i k
      simp only [Matrix.of_apply, Matrix.updateCol_apply, Function.update_apply, hAdef]
      split_ifs <;> rfl
    have e2 : (c (f₀ j) • ∑ k, A⁻¹ j k • w k) a = c (f₀ j) * (A⁻¹ *ᵥ fun k => w k a) j := by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hentry : (c (f₀ j) • ∑ k, A⁻¹ j k • w k) a * A.det =
        c (f₀ j) * minorDet w (Function.update f₀ j a) := by
      rw [e2, e1, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hadj, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      ring
    have e := congrArg v hentry
    rw [map_mul, map_mul, hA] at e
    have m := hmax' (Function.update f₀ j a)
    have hp0 : ∏ k, v (c (f₀ k)) = v (c (f₀ j)) * ∏ k ∈ univ.erase j, v (c (f₀ k)) :=
      (mul_prod_erase univ _ (mem_univ j)).symm
    have hp1 : ∏ k, v (c (Function.update f₀ j a k)) = v (c a) * ∏ k ∈ univ.erase j, v (c (f₀ k)) := by
      rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
      congr 1
      apply prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    have hQ : (∏ k ∈ univ.erase j, v (c (f₀ k))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hvc _
    rw [hp0, hp1] at m
    set Q := ∏ k ∈ univ.erase j, v (c (f₀ k))
    have hvD : v (minorDet w f₀) ≠ 0 := (v.ne_zero_iff).2 hD0
    apply cancel_le' (mul_ne_zero hvD hQ)
    calc v ((c (f₀ j) • ∑ k, A⁻¹ j k • w k) a) * (v (minorDet w f₀) * Q)
        = v (minorDet w (Function.update f₀ j a)) * (v (c (f₀ j)) * Q) := by
          rw [← mul_assoc, e, mul_comm (v (c (f₀ j))), mul_assoc]
      _ ≤ v (minorDet w f₀) * (v (c a) * Q) := m
      _ = v (c a) * (v (minorDet w f₀) * Q) := mul_left_comm _ _ _
  · obtain ⟨I, hI, hpm⟩ := minorDet_eq_plk w f₀ (minorDet_injective hD0)
    have hvD : v (κ * A.det) = v (Ψ I) := by
      rw [hA]
      rcases hpm with h1 | h1 <;> rcases hΨ I with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2, Valuation.map_neg]
      · rw [h1, mul_neg, h2, Valuation.map_neg]
      · rw [h1, mul_neg, h2, neg_neg]
    have hprod : ∏ a ∈ I.1, v (c a) = ∏ k, v (c (f₀ k)) := by
      rw [hI, prod_image (fun x _ y _ h => minorDet_injective hD0 h)]
    have h3 := hwin I
    rw [hprod, ← hvD] at h3
    rw [map_mul, map_inv₀, map_prod]
    calc v (κ * A.det) * (∏ k, v (c (f₀ k)))⁻¹ ≤ (∏ k, v (c (f₀ k))) * (∏ k, v (c (f₀ k)))⁻¹ :=
          mul_le_mul' h3 le_rfl
      _ = 1 := mul_inv_cancel₀ (hP f₀)
  · intro μ
    set B : Matrix (Fin p) (Fin p) L := Matrix.of fun k j : Fin p => c (f₀ j) * A⁻¹ j k with hBdef
    have hB : B = (Matrix.diagonal (fun j => c (f₀ j)) * A⁻¹)ᵀ := by
      ext k j
      rw [Matrix.transpose_apply, Matrix.diagonal_mul, hBdef, Matrix.of_apply]
    have hBdet : B.det = (∏ k, c (f₀ k)) * (A.det)⁻¹ := by
      rw [hB, Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv']
    have hmat : (Matrix.of fun i j : Fin p =>
          ∑ a, algebraMap L L' ((c (f₀ j) • ∑ k, A⁻¹ j k • w k) a) * μ i a) =
        (Matrix.of fun i k : Fin p => ∑ a, algebraMap L L' (w k a) * μ i a) *
          (algebraMap L L').mapMatrix B := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hBdef,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro a _
      ring
    rw [hmat, Matrix.det_mul, ← RingHom.map_det, hBdet]
    have hu : algebraMap L L' κ = algebraMap L L' (κ * A.det * (∏ k, c (f₀ k))⁻¹) *
        algebraMap L L' ((∏ k, c (f₀ k)) * (A.det)⁻¹) := by
      rw [← map_mul]
      congr 1
      field_simp
    rw [hu]
    ring

/-- a determinant with integral entries is integral -/
theorem val_det_le_one {L : Type*} [Field L] (v : Valuation L Γ) {n : ℕ} (M : Matrix (Fin n) (Fin n) L)
    (hM : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  rw [Matrix.det_apply]
  apply v.map_sum_le
  intro σ _
  have h1 : v (∏ i, M (σ i) i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => hM _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact h1
  · rw [h, Units.neg_smul, one_smul, Valuation.map_neg]; exact h1

/-- a family with a nonzero maximal minor is linearly independent -/
theorem linearIndependent_of_minorDet {L : Type*} [Field L] {J : Type*} {p : ℕ} (W : Fin p → J → L)
    (f : Fin p → J) (h : minorDet W f ≠ 0) : LinearIndependent L W := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : Matrix.vecMul g (Matrix.of fun j k : Fin p => W j (f k)) = 0 := by
    funext k
    have := congrFun hg (f k)
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
  have := Matrix.eq_zero_of_vecMul_eq_zero h h0
  intro i
  exact congrFun this i

end general

/-! ## the embedding of `K̄` and the eigenforms -/

/-- an embedding `K̄ → FT̄` extending `ψ` -/
theorem exists_psib (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) :
    ∃ ψb : 𝕂 →+* AlgebraicClosure FTT,
      ∀ y : Kz, ψb (algebraMap Kz 𝕂 y) = algebraMap FTT (AlgebraicClosure FTT) (psiK QM Q hG y) := by
  letI : Algebra Kz (AlgebraicClosure FTT) :=
    ((algebraMap FTT (AlgebraicClosure FTT)).comp (psiK QM Q hG)).toAlgebra
  let f : 𝕂 →ₐ[Kz] AlgebraicClosure FTT := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun y => f.commutes y⟩

theorem psib_lam {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) {M : Type*} [CommRing M]
    (ψb : 𝕂 →+* M) (y : ι → Kz) :
    ψb (ED.lam s (toBar y)) =
      ∑ a, ψb (algebraMap Kz 𝕂 (y a)) * ψb (ED.lam s (fun b => if a = b then 1 else 0)) := by
  have e : toBar y = ∑ a, algebraMap Kz 𝕂 (y a) • (fun b : ι => if a = b then (1 : 𝕂) else 0) := by
    funext b
    simp [toBar, Finset.sum_apply, Algebra.algebraMap_eq_smul_one]
  rw [e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]

theorem psib_cFactor (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (ED : EigenData QM.T) (ψb : 𝕂 →+* AlgebraicClosure FTT)
    (hψ : ∀ y : Kz, ψb (algebraMap Kz 𝕂 y) = algebraMap FTT (AlgebraicClosure FTT) (psiK QM Q hG y))
    {p : ℕ} (κ : Kz) (w : Fin p → ι → Kz) (t : Fin p → Fin ED.n) :
    ψb (cFactor ED κ w t) = algebraMap FTT (AlgebraicClosure FTT) (psiK QM Q hG κ) *
      (Matrix.of fun i j : Fin p => ∑ a, algebraMap FTT (AlgebraicClosure FTT) (psiK QM Q hG (w j a)) *
        ψb (ED.lam (t i) (fun b => if a = b then 1 else 0))).det := by
  rw [cFactor, map_mul, hψ, RingHom.map_det]
  congr 2
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [psib_lam]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hψ]

/-! ## Laurent monomials -/

theorem toFT_T (n : ℤ) : algebraMap Lp FTT (LaurentPolynomial.T n) =
    (algebraMap Lp FTT (LaurentPolynomial.T 1)) ^ n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  | negSucc k =>
    rw [zpow_negSucc, ← map_pow, LaurentPolynomial.T_pow]
    symm
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, ← LaurentPolynomial.T_add, Int.negSucc_eq]
    have : ((k + 1 : ℕ) : ℤ) * 1 + (-((k : ℤ) + 1)) = 0 := by push_cast; ring
    rw [this, LaurentPolynomial.T_zero, map_one]

theorem toFT_T_ne_zero (n : ℤ) : algebraMap Lp FTT (LaurentPolynomial.T n) ≠ 0 := by
  intro h
  have h1 : algebraMap Lp FTT (LaurentPolynomial.T n) * algebraMap Lp FTT (LaurentPolynomial.T (-n)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem T_nat_sub_one_ne_zero (Q : ℕ) [NeZero Q] :
    algebraMap Lp FTT (LaurentPolynomial.T (Q : ℤ) - 1) ≠ 0 := by
  intro h0
  have h := (IsFractionRing.injective Lp FTT) (h0.trans (map_zero _).symm)
  have h1 : (LaurentPolynomial.T (Q : ℤ) : Lp) = LaurentPolynomial.T 0 := by
    rw [LaurentPolynomial.T_zero]; exact sub_eq_zero.1 h
  have := congrArg (fun g : Lp => g.coeff (Q : ℤ)) h1
  simp only [LaurentPolynomial.T_apply] at this
  rw [if_pos trivial, if_neg (by exact_mod_cast (NeZero.ne Q))] at this
  exact one_ne_zero this

theorem prodLin_ne_zero (Q : ℕ) :
    algebraMap Lp FTT (∏ k ∈ Finset.range (Q / 4),
      (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ Fq (zeta Q ^ k)))) ≠ 0 := by
  intro h0
  have h := (IsFractionRing.injective Lp FTT) (h0.trans (map_zero _).symm)
  exact (Finset.prod_ne_zero_iff.2 fun k _ => QC.T_sub_C_ne_zero _) h

/-! ## step 0 -/

theorem one_le_r {T : Trio m₁ m₂ m₃} (ED : EigenData T) (i₀ : Fin ED.n) (hd1 : ED.d i₀ = 1) {r : ℕ}
    (h2r : twoR T = 2 * r) : 1 ≤ r := by
  have h1 : ∑ s, 2 * ED.d s = 2 * r := ED.sum_d.trans h2r
  have h2 : 2 * ED.d i₀ ≤ ∑ s, 2 * ED.d s :=
    Finset.single_le_sum (f := fun s => 2 * ED.d s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  omega

/-! ## one factor is integral -/

theorem factor_le_one (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (ED : EigenData QM.T) (i₀ : Fin ED.n) {p r : ℕ} (hcard : p + 2 * r = Fintype.card ι)
    (κ : Kz) (w : Fin p → ι → Kz) (hwli : LinearIndependent Kz w)
    (hspan : Submodule.span Kz (Set.range w) = Hgen QM.T) (hnorm : IsPsiNorm QM.T r κ w)
    (ψb : 𝕂 →+* AlgebraicClosure FTT)
    (hψ : ∀ y : Kz, ψb (algebraMap Kz 𝕂 y) = algebraMap FTT (AlgebraicClosure FTT) (psiK QM Q hG y))
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure FTT) Γ)
    (hInt : ∀ h ∈ substSpan (psiK QM Q hG) (Hgen QM.T),
      (∀ a : ι, v (algebraMap FTT _ (h a)) ≤
          max (v (algebraMap FTT _ (algebraMap Lp FTT (LaurentPolynomial.T 1))) ^ (⌈(Q : ℝ) * QM.T.startOf a⌉ : ℤ))
              (v (algebraMap FTT _ (algebraMap Lp FTT (LaurentPolynomial.T 1))) ^ (⌊(Q : ℝ) * QM.T.endOf a⌋ : ℤ))) →
      ∀ s : Fin ED.n, s ∉ galOrbit ED i₀ →
        v (∑ a, algebraMap FTT _ (h a) * ψb (ED.lam s (fun b => if a = b then 1 else 0))) ≤ 1)
    (hWin : ∀ (I : {I : Finset ι // I.card = p}) (hI : I.1ᶜ.card = 2 * r),
        v.comap (algebraMap FTT (AlgebraicClosure FTT))
            (psiK QM Q hG (Matrix.pf ((omegaGen QM.T).submatrix (QC.cEmb I.1 hI) (QC.cEmb I.1 hI))) *
            algebraMap Lp FTT (LaurentPolynomial.T (∑ a : ι, ⌈(Q : ℝ) * QM.T.startOf a⌉))) ≤
          v.comap (algebraMap FTT (AlgebraicClosure FTT)) (algebraMap Lp FTT (∏ k ∈ Finset.range (Q / 4),
              (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ Fq (zeta Q ^ k))))) *
            v.comap (algebraMap FTT (AlgebraicClosure FTT))
              (algebraMap Lp FTT (LaurentPolynomial.T (Q : ℤ) - 1)) ^ (r - 1) *
            ∏ a ∈ I.1, max (v.comap (algebraMap FTT (AlgebraicClosure FTT))
                              (algebraMap Lp FTT (LaurentPolynomial.T 1)) ^ (⌈(Q : ℝ) * QM.T.startOf a⌉ : ℤ))
                           (v.comap (algebraMap FTT (AlgebraicClosure FTT))
                              (algebraMap Lp FTT (LaurentPolynomial.T 1)) ^ (⌊(Q : ℝ) * QM.T.endOf a⌋ : ℤ)))
    (t : Fin p → Fin ED.n) (ht : ∀ i, t i ∉ galOrbit ED i₀) :
    v (ψb (cFactor ED κ w t) *
        algebraMap FTT _ (algebraMap Lp FTT (LaurentPolynomial.T (∑ a : ι, ⌈(Q : ℝ) * QM.T.startOf a⌉))) /
        algebraMap FTT _ (algebraMap Lp FTT (∏ k ∈ Finset.range (Q / 4),
          (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ Fq (zeta Q ^ k)))))) ≤ 1 := by
  classical
  set v₀ : Valuation FTT Γ := v.comap (algebraMap FTT (AlgebraicClosure FTT)) with hv₀
  set TS : FTT := algebraMap Lp FTT (LaurentPolynomial.T (∑ a : ι, ⌈(Q : ℝ) * QM.T.startOf a⌉)) with hTS
  set PP : FTT := algebraMap Lp FTT (∏ k ∈ Finset.range (Q / 4),
          (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ Fq (zeta Q ^ k)))) with hPP
  set D : FTT := algebraMap Lp FTT (LaurentPolynomial.T (Q : ℤ) - 1) with hD
  set τ : FTT := algebraMap Lp FTT (LaurentPolynomial.T 1) with hτ
  have hPP0 : PP ≠ 0 := prodLin_ne_zero Q
  have hD0 : D ≠ 0 := T_nat_sub_one_ne_zero Q
  have hIc : ∀ I : {I : Finset ι // I.card = p}, I.1ᶜ.card = 2 * r := fun I => by
    rw [Finset.card_compl, I.2]; omega
  -- the frame
  let c : ι → FTT := fun a =>
    if v₀ τ ^ (⌊(Q : ℝ) * QM.T.endOf a⌋ : ℤ) ≤ v₀ τ ^ (⌈(Q : ℝ) * QM.T.startOf a⌉ : ℤ) then
      algebraMap Lp FTT (LaurentPolynomial.T ⌈(Q : ℝ) * QM.T.startOf a⌉)
    else algebraMap Lp FTT (LaurentPolynomial.T ⌊(Q : ℝ) * QM.T.endOf a⌋)
  have hc0 : ∀ a, c a ≠ 0 := by
    intro a
    simp only [c]
    split_ifs
    · exact toFT_T_ne_zero _
    · exact toFT_T_ne_zero _
  have hcv : ∀ a, v₀ (c a) = max (v₀ τ ^ (⌈(Q : ℝ) * QM.T.startOf a⌉ : ℤ))
      (v₀ τ ^ (⌊(Q : ℝ) * QM.T.endOf a⌋ : ℤ)) := by
    intro a
    simp only [c]
    split_ifs with h
    · rw [toFT_T, map_zpow₀, max_eq_left h]
    · rw [toFT_T, map_zpow₀, max_eq_right (le_of_not_ge h)]
  -- the substituted basis
  let W : Fin p → ι → FTT := fun j a => psiK QM Q hG (w j a)
  have hWli : LinearIndependent FTT W := by
    obtain ⟨f, hf⟩ := exists_minorDet_ne_zero w hwli
    refine linearIndependent_of_minorDet W f ?_
    have e : minorDet W f = psiK QM Q hG (minorDet w f) := by
      unfold minorDet
      rw [RingHom.map_det]
      rfl
    rw [e]
    exact fun h => hf ((psiK QM Q hG).injective (h.trans (map_zero _).symm))
  let κ' : FTT := psiK QM Q hG κ * TS / PP
  let Ψ' : {I : Finset ι // I.card = p} → FTT := fun I =>
    psiK QM Q hG (Matrix.pf ((omegaGen QM.T).submatrix (QC.cEmb I.1 (hIc I)) (QC.cEmb I.1 (hIc I)))) * TS /
      (PP * D ^ (r - 1))
  have hz : psiK QM Q hG (genPt (none : ZX m₁ m₂ m₃) - 1) = D := by
    rw [map_sub, map_one, psiK_genPt, sigmaH_none, hD, map_sub, map_one]
  have hΨ : ∀ I, κ' * QC.plk W I = Ψ' I ∨ κ' * QC.plk W I = -Ψ' I := by
    intro I
    have hplk : psiK QM Q hG (QC.plk w I) = QC.plk W I := QC.plk_map _ _ _
    rcases hnorm I (hIc I) with h | h
    · left
      have e := congrArg (psiK QM Q hG) h
      rw [map_mul, map_mul, map_pow, hz, hplk] at e
      simp only [κ', Ψ']
      rw [← e]
      field_simp
    · right
      have e := congrArg (psiK QM Q hG) h
      rw [map_mul, map_mul, map_pow, hz, hplk, map_neg] at e
      simp only [κ', Ψ']
      rw [← neg_eq_iff_eq_neg.2 e]
      field_simp
  have hwin : ∀ I : {I : Finset ι // I.card = p}, v₀ (Ψ' I) ≤ ∏ a ∈ I.1, v₀ (c a) := by
    intro I
    have h1 := hWin I (hIc I)
    have hpos : 0 < v₀ PP * v₀ D ^ (r - 1) :=
      pos_iff_ne_zero.2 (mul_ne_zero ((v₀.ne_zero_iff).2 hPP0) (pow_ne_zero _ ((v₀.ne_zero_iff).2 hD0)))
    simp only [Ψ']
    rw [map_div₀, map_mul v₀ PP, map_pow, div_le_iff₀ hpos, Finset.prod_congr rfl (fun a _ => hcv a),
      mul_comm (Finset.prod _ _)]
    exact h1
  obtain ⟨h, u, hhspan, hhb, hu, hdet⟩ := echelon_integral_ext (L' := AlgebraicClosure FTT) v₀ W hWli c hc0 κ' Ψ'
    hΨ hwin
  have hsub : ∀ j, h j ∈ substSpan (psiK QM Q hG) (Hgen QM.T) := by
    intro j
    refine Submodule.span_mono ?_ (hhspan j)
    rintro _ ⟨k, rfl⟩
    refine ⟨w k, ?_, rfl⟩
    rw [← hspan]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hentry : ∀ i j, v (∑ a, algebraMap FTT (AlgebraicClosure FTT) (h j a) *
      ψb (ED.lam (t i) (fun b => if a = b then 1 else 0))) ≤ 1 := by
    intro i j
    refine hInt (h j) (hsub j) (fun a => ?_) (t i) (ht i)
    have := hhb j a
    rw [hcv a] at this
    exact this
  have hdet1 := val_det_le_one v (Matrix.of fun i j : Fin p => ∑ a,
      algebraMap FTT (AlgebraicClosure FTT) (h j a) * ψb (ED.lam (t i) (fun b => if a = b then 1 else 0)))
    (fun i j => hentry i j)
  have hkey := hdet (fun i a => ψb (ED.lam (t i) (fun b => if a = b then 1 else 0)))
  have hrew : ψb (cFactor ED κ w t) * algebraMap FTT (AlgebraicClosure FTT) TS /
      algebraMap FTT (AlgebraicClosure FTT) PP =
      algebraMap FTT (AlgebraicClosure FTT) κ' *
        (Matrix.of fun i j : Fin p => ∑ a, algebraMap FTT (AlgebraicClosure FTT) (W j a) *
          ψb (ED.lam (t i) (fun b => if a = b then 1 else 0))).det := by
    rw [psib_cFactor QM Q hG ED ψb hψ]
    simp only [κ', map_div₀, map_mul]
    ring
  rw [hrew, hkey, map_mul]
  calc v (algebraMap FTT (AlgebraicClosure FTT) u) * v _ ≤ 1 * 1 := mul_le_mul' hu hdet1
    _ = 1 := one_mul 1

/-! ## step 2 -/

theorem cpStep2_of (hInt : QuarterIntegral)
    (hWin : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), PsiWindow QM) : CPStep2 := by
  intro m₁ m₂ m₃ QM SD ED hd i₀ hd1 hpol p r b₀ κ w t c₀ hND
  obtain ⟨h2r, hcard, hwli, hspan, hnorm, hinact, hc₀, -⟩ := hND
  have hr : 1 ≤ r := one_le_r ED i₀ hd1 h2r
  obtain ⟨q₁, Q₁, hq₁, H1⟩ := hInt QM SD ED hd i₀ hd1 hpol
  obtain ⟨q₂, Q₂, hq₂, H2⟩ := hWin QM
  refine ⟨q₁ * q₂, max Q₁ Q₂, Nat.mul_pos hq₁ hq₂, ?_⟩
  intro Q _ hadm hQ hG
  have hadm1 : Admissible q₁ Q := ⟨hadm.1, dvd_trans (dvd_mul_right _ _) hadm.2⟩
  have hadm2 : Admissible q₂ Q := ⟨hadm.1, dvd_trans (dvd_mul_left _ _) hadm.2⟩
  have hQ1 : Q₁ ≤ Q := le_trans (le_max_left _ _) hQ
  have hQ2 : Q₂ ≤ Q := le_trans (le_max_right _ _) hQ
  set TS : FT m₁ m₂ m₃ := algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
    (LaurentPolynomial.T (∑ a : Idx m₁ m₂ m₃, ⌈(Q : ℝ) * QM.T.startOf a⌉)) with hTS
  set PP : FT m₁ m₂ m₃ := algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
    (∏ k ∈ Finset.range (Q / 4),
      (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ k)))) with hPP
  have hPP0 : PP ≠ 0 := prodLin_ne_zero Q
  obtain ⟨ψb, hψ⟩ := exists_psib QM Q hG
  have hX : ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ),
      (∀ c : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _
        (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.C c))) ≤ 1) →
      v (algebraMap (FT m₁ m₂ m₃) _ (psiK QM Q hG c₀ * TS ^ b₀ / PP ^ b₀)) ≤ 1 := by
    intro Γ _ v hv
    have hfac : ∀ j, v (ψb (cFactor ED κ w (t j)) * algebraMap (FT m₁ m₂ m₃) _ TS /
        algebraMap (FT m₁ m₂ m₃) _ PP) ≤ 1 := fun j =>
      factor_le_one QM Q hG ED i₀ hcard κ w hwli hspan hnorm ψb hψ Γ v
        (fun h hh hb s hs => H1 Q hadm1 hQ1 hG ψb hψ Γ v hv h hh hb s hs)
        (fun I hI => H2 Q hadm2 hQ2 hG r p h2r hcard hr Γ
          (v.comap (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)))) hv I hI)
        (t j) (hinact j)
    have e : algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) (psiK QM Q hG c₀ * TS ^ b₀ / PP ^ b₀) =
        ∏ j, (ψb (cFactor ED κ w (t j)) * algebraMap (FT m₁ m₂ m₃) _ TS /
          algebraMap (FT m₁ m₂ m₃) _ PP) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← map_prod, ← hc₀, hψ, map_div₀, map_mul, map_pow, map_pow]
    rw [e, map_prod]
    exact Finset.prod_le_one fun j _ => hfac j
  obtain ⟨F, hF⟩ := const_of_integral (Fp m₁ m₂ m₃) _ hX
  refine ⟨F, ?_⟩
  unfold CPRel
  rw [← hF, div_mul_cancel₀ _ (pow_ne_zero _ hPP0)]

end Circle.QC2.CP

#print axioms Circle.QC2.CP.cpStep2_of
