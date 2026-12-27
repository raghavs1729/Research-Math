import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Roots

/-!
# The bordered-minor lemma for commuting operators (commuting.md l.19–44)

Copied from `P/Linalg/Commuting.lean` (only its coordinate-free half, in a
different namespace so that both files can be imported together).
-/

open Matrix Module

noncomputable section

namespace CommutingCore

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the bordered matrix `[[A₀+sA₁, s A₁k], [s hᵀA₁, s hᵀA₁k]]` on `J ⊕ Unit`, pushed by `f` -/
def bordered {R : Type*} [CommRing R] (A0 A1 : Matrix ι ι F) {κ : Type*} [Fintype κ] [DecidableEq κ] (r c : κ → ι) (h k : ι → F)
    (f : F →+* R) (s : R) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
  fromBlocks (of fun a b => f (A0 (r a) (c b)) + s * f (A1 (r a) (c b)))
    (of fun a _ => s * f ((A1 *ᵥ k) (r a)))
    (of fun _ b => s * f ((h ᵥ* A1) (c b))) (of fun _ _ => s * f (h ⬝ᵥ A1 *ᵥ k))

theorem bordered_eq (A0 A1 : Matrix ι ι F) {κ : Type*} [Fintype κ] [DecidableEq κ] (r c : κ → ι) (h k : ι → F)
    (hk : A0 *ᵥ k = 0) (hh : h ᵥ* A0 = 0) (s : F) :
    bordered A0 A1 r c h k (RingHom.id F) s =
      Matrix.of (Sum.elim (fun j : κ => (Pi.single (r j) (1 : F) : ι → F)) (fun _ => h)) *
        (A0 + s • A1) *
        (Matrix.of (Sum.elim (fun j : κ => (Pi.single (c j) (1 : F) : ι → F)) (fun _ => k)))ᵀ := by
  have hk' : ∀ a, (A0 *ᵥ k) a = 0 := fun a => by rw [hk]; rfl
  have hh' : ∀ b, (h ᵥ* A0) b = 0 := fun b => by rw [hh]; rfl
  ext (a | u) (b | v)
  · simp [bordered, Matrix.mul_apply, Pi.single_apply, Function.swap]
  · simp only [bordered, fromBlocks_apply₁₂, RingHom.id_apply, Matrix.mul_apply, of_apply,
      Sum.elim_inl, Sum.elim_inr, transpose_apply, Pi.single_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have := hk' (r a)
    simp only [mulVec, dotProduct] at this ⊢
    rw [show (∑ x, (A0 (r a) x + s * A1 (r a) x) * k x) =
      (∑ x, A0 (r a) x * k x) + s * ∑ x, A1 (r a) x * k x by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [this, zero_add]
  · simp only [bordered, fromBlocks_apply₂₁, RingHom.id_apply, Matrix.mul_apply, of_apply,
      Sum.elim_inl, Sum.elim_inr, transpose_apply, Pi.single_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have := hh' (c b)
    simp only [vecMul, dotProduct] at this ⊢
    rw [show (∑ x, h x * (A0 x (c b) + s * A1 x (c b))) =
      (∑ x, h x * A0 x (c b)) + s * ∑ x, h x * A1 x (c b) by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [this, zero_add]
  · have hrow : ∀ x, (Matrix.of (Sum.elim (fun j : κ => (Pi.single (r j) (1 : F) : ι → F))
        (fun _ => h)) * (A0 + s • A1)) (Sum.inr u) x = (h ᵥ* (A0 + s • A1)) x := fun x => rfl
    rw [Matrix.mul_apply]
    simp only [hrow, transpose_apply, of_apply, Sum.elim_inr]
    change s * (h ⬝ᵥ A1 *ᵥ k) = (h ᵥ* (A0 + s • A1)) ⬝ᵥ k
    rw [vecMul_add, vecMul_smul, hh, zero_add, smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]

theorem det_bordered (A0 A1 : Matrix ι ι F) {κ : Type*} [Fintype κ] [DecidableEq κ] (r c : κ → ι) (h k : ι → F)
    (hk : A0 *ᵥ k = 0) (hh : h ᵥ* A0 = 0) (hcard : Fintype.card κ = A0.rank)
    (hmax : ∀ s : F, (A0 + s • A1).rank ≤ A0.rank) (s : F) :
    (bordered A0 A1 r c h k (RingHom.id F) s).det = 0 := by
  by_contra hne
  have h1 := rank_of_det_ne_zero hne
  rw [bordered_eq A0 A1 r c h k hk hh s] at h1
  have key : ∀ (X : Matrix (κ ⊕ Unit) ι F) (Y : Matrix ι (κ ⊕ Unit) F),
      (X * (A0 + s • A1) * Y).rank ≤ A0.rank := fun X Y =>
    (rank_mul_le_left _ Y).trans ((rank_mul_le_right X _).trans (hmax s))
  have h2 : Fintype.card (κ ⊕ Unit) ≤ A0.rank := by rw [← h1]; exact key _ _
  simp only [Fintype.card_sum, Fintype.card_unit] at h2
  omega

theorem det_bordered_poly [Infinite F] (A0 A1 : Matrix ι ι F) {κ : Type*} [Fintype κ] [DecidableEq κ] (r c : κ → ι) (h k : ι → F)
    (hk : A0 *ᵥ k = 0) (hh : h ᵥ* A0 = 0) (hcard : Fintype.card κ = A0.rank)
    (hmax : ∀ s : F, (A0 + s • A1).rank ≤ A0.rank) :
    (bordered A0 A1 r c h k Polynomial.C Polynomial.X).det = 0 := by
  apply Polynomial.funext
  intro s
  rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have : (bordered A0 A1 r c h k Polynomial.C Polynomial.X).map (Polynomial.evalRingHom s) =
      bordered A0 A1 r c h k (RingHom.id F) s := by
    ext (a | u) (b | v) <;> simp [bordered] <;> ring
  rw [RingHom.mapMatrix_apply, this]
  exact det_bordered A0 A1 r c h k hk hh hcard hmax s

theorem det_bordered_ps [Infinite F] (A0 A1 : Matrix ι ι F) {κ : Type*} [Fintype κ] [DecidableEq κ] (r c : κ → ι) (h k : ι → F)
    (hk : A0 *ᵥ k = 0) (hh : h ᵥ* A0 = 0) (hcard : Fintype.card κ = A0.rank)
    (hmax : ∀ s : F, (A0 + s • A1).rank ≤ A0.rank) :
    (bordered A0 A1 r c h k PowerSeries.C PowerSeries.X).det = 0 := by
  have : (bordered A0 A1 r c h k Polynomial.C Polynomial.X).map
      (Polynomial.coeToPowerSeries.ringHom (R := F)) =
      bordered A0 A1 r c h k PowerSeries.C PowerSeries.X := by
    ext (a | u) (b | v) <;>
      simp [bordered, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
        Polynomial.coe_X] <;> ring
  rw [← this, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_bordered_poly A0 A1 r c h k hk hh hcard hmax, map_zero]

open PowerSeries in
/-- the two consequences of the vanishing bordered minors -/
theorem core [Infinite F] (A0 A1 : Matrix ι ι F) (hA0 : A0ᵀ = -A0) (hA1 : A1ᵀ = -A1)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (r c : κ → ι) (hJ : (A0.submatrix r c).det ≠ 0)
    (hcard : Fintype.card κ = A0.rank)
    (hmax : ∀ s : F, (A0 + s • A1).rank ≤ A0.rank) (h k : ι → F)
    (hh0 : A0 *ᵥ h = 0) (hk0 : A0 *ᵥ k = 0) :
    h ⬝ᵥ A1 *ᵥ k = 0 ∧
      (fun j : κ => (A1 *ᵥ h) (c j)) ⬝ᵥ ((A0.submatrix r c)⁻¹ *ᵥ
        fun j : κ => (A1 *ᵥ k) (r j)) = 0 := by
  have hh : h ᵥ* A0 = 0 := by rw [← mulVec_transpose, hA0, neg_mulVec, hh0, neg_zero]
  have hrow : h ᵥ* A1 = -(A1 *ᵥ h) := by rw [← mulVec_transpose, hA1, neg_mulVec]
  set MJ : Matrix κ κ F := A0.submatrix r c
  have h0 := det_bordered_ps A0 A1 r c h k hk0 hh hcard hmax
  set A : Matrix κ κ F⟦X⟧ := of fun a b => C (A0 (r a) (c b)) + X * C (A1 (r a) (c b)) with hAdef
  have hAmap : A.map (constantCoeff (R := F)) = MJ := by
    ext a b; simp [A, MJ]
  have hunit : IsUnit A.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hAmap]
    exact isUnit_iff_ne_zero.2 hJ
  let _ := invertibleOfIsUnitDet A hunit
  unfold bordered at h0
  rw [det_fromBlocks₁₁, mul_eq_zero, or_iff_right hunit.ne_zero, det_unique] at h0
  set cc : F := h ⬝ᵥ A1 *ᵥ k
  set Y : F⟦X⟧ := ∑ b : κ, (∑ a : κ, C ((h ᵥ* A1) (c a)) * (⅟A) a b) * C ((A1 *ᵥ k) (r b)) with hY
  have hS : X * (C cc - X * Y) = 0 := by
    rw [← h0]
    simp only [Matrix.sub_apply, of_apply, Matrix.mul_apply, hY, Finset.mul_sum, Finset.sum_mul,
      mul_sub]
    congr 1
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [mul_eq_zero, or_iff_right X_ne_zero, sub_eq_zero] at hS
  have hc : cc = 0 := by
    have := congrArg (constantCoeff (R := F)) hS
    simpa using this
  refine ⟨hc, ?_⟩
  rw [hc, map_zero, eq_comm, mul_eq_zero, or_iff_right X_ne_zero] at hS
  have hinv : (⅟A).map (constantCoeff (R := F)) = MJ⁻¹ := by
    refine (inv_eq_left_inv ?_).symm
    rw [← hAmap, ← Matrix.map_mul, invOf_mul_self, Matrix.map_one _ (map_zero _) (map_one _)]
  have hY0 := congrArg (constantCoeff (R := F)) hS
  simp only [hY, map_sum, map_mul, constantCoeff_C, map_zero] at hY0
  have hinv' : ∀ a b, constantCoeff (⅟A a b) = MJ⁻¹ a b := fun a b => by
    rw [← hinv]; rfl
  simp only [hinv', hrow] at hY0
  rw [dotProduct_mulVec]
  have : ((fun j : κ => (A1 *ᵥ h) (c j)) ᵥ* MJ⁻¹) ⬝ᵥ (fun j : κ => (A1 *ᵥ k) (r j)) =
      -(∑ b : κ, (∑ a : κ, (-(A1 *ᵥ h)) (c a) * MJ⁻¹ a b) * (A1 *ᵥ k) (r b)) := by
    simp only [dotProduct, vecMul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rw [this, hY0, neg_zero]

end CommutingCore
