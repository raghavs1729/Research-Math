import P.S3.InKernel
import Mathlib.LinearAlgebra.Vandermonde

/-!
# S3/GridDet — `det G(T) ≠ 0` (w2-a6.tex, Lemma `lem:w2-inputs`(a))

"Column `α` of `G_i` is `T^{B_α}(q^{(j−1)B_α} d_{B_α} + O(T))_j`, and `(q^{(j−1)B_α})_{j,α}` is a nonsingular Vandermonde
matrix times a diagonal one." Here: `G = N(T) · diag(T^{B_a})` with `N` polynomial in `T` and `N(0)` block diagonal,
each block a transposed Vandermonde matrix in `ζ^{B_a}` times `diag(1/D'(ζ^{B_a}))`; the `ζ^{B_a}` are distinct.

Groundwork for the remaining inputs `ManySections` and `DescentHyp` (fields from sections are nonzero; `p = (Gᵀ)⁻¹ x`).
-/

open MvPolynomial Matrix Circle Finset
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3

namespace IK

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)

theorem det_vand_diag {n : ℕ} (v : Fin n → ℂ) (hv : Function.Injective v) (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of fun i' i : Fin n => v i ^ (i' : ℕ) * d i).det ≠ 0 := by
  have : (Matrix.of fun i' i : Fin n => v i ^ (i' : ℕ) * d i) = (vandermonde v)ᵀ * diagonal d := by
    ext i' i; simp [vandermonde_apply, Matrix.mul_apply, diagonal, mul_comm]
  rw [this, det_mul, det_transpose, det_diagonal]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.2 hv) (Finset.prod_ne_zero_iff.2 fun i _ => hd i)

variable (hne : ∀ a, (T.digitsOfArc Q closed a).Nonempty)

/-- the first digit `B_a` -/
def firstDigit (a : Idx m₁ m₂ m₃) : ℤ := (T.digitsOfArc Q closed a).min' (hne a)

theorem firstDigit_mem (a : Idx m₁ m₂ m₃) : firstDigit T Q closed hne a ∈ T.digitsOfArc Q closed a :=
  Finset.min'_mem _ _

theorem firstDigit_le {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q closed a) :
    firstDigit T Q closed hne a ≤ u :=
  Finset.min'_le _ _ hu

theorem mem_digitsOfList_of {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q closed a) :
    u ∈ T.digitsOfList Q closed (listOf a) := by
  unfold Trio.digitsOfList
  exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, hu⟩

theorem Dprime_ne_zero (l : Fin 3) {u : ℤ} (hu : u ∈ T.digitsOfList Q closed l) : T.Dprime Q closed l u ≠ 0 := by
  rw [Trio.Dprime]
  refine Finset.prod_ne_zero_iff.2 fun u' hu' => sub_ne_zero.2 fun h => ?_
  have := zeta_injOn T Q closed l hu (Finset.mem_of_mem_erase hu') h
  exact (Finset.ne_of_mem_erase hu') this.symm

/-- the coefficient matrix of `N(0)` -/
def cMat : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun a' a =>
  if listOf a' = listOf a then
    zeta Q ^ ((jIndex a' : ℤ) * firstDigit T Q closed hne a) /
      T.Dprime Q closed (listOf a) (firstDigit T Q closed hne a)
  else 0

theorem firstDigit_injOn (l : Fin 3) {a a' : Idx m₁ m₂ m₃} (ha : listOf a = l) (ha' : listOf a' = l)
    (h : zeta Q ^ firstDigit T Q closed hne a = zeta Q ^ firstDigit T Q closed hne a') : a = a' := by
  by_contra hne'
  have h1 := mem_digitsOfList_of T Q closed (firstDigit_mem T Q closed hne a)
  have h2 := mem_digitsOfList_of T Q closed (firstDigit_mem T Q closed hne a')
  rw [ha] at h1; rw [ha'] at h2
  have he := zeta_injOn T Q closed l h1 h2 h
  have hd := digits_disjoint T Q closed l (by simp [ha]) (by simp [ha']) hne'
  exact Finset.disjoint_left.1 hd (firstDigit_mem T Q closed hne a) (he ▸ firstDigit_mem T Q closed hne a')

theorem cMat_det_ne_zero : (cMat T Q closed hne).det ≠ 0 := by
  classical
  set c := cMat T Q closed hne
  have hblock : ∀ (n o : Type) [Fintype n] [Fintype o] [DecidableEq n] [DecidableEq o]
      (M : Matrix (n ⊕ o) (n ⊕ o) ℂ), M.toBlocks₂₁ = 0 → M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
    intro n o _ _ _ _ M h
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h]
    exact Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hd : ∀ a, listOf a = listOf a → T.Dprime Q closed (listOf a) (firstDigit T Q closed hne a) ≠ 0 :=
    fun a _ => Dprime_ne_zero T Q closed _ (mem_digitsOfList_of T Q closed (firstDigit_mem T Q closed hne a))
  have hzp : ∀ (j : ℕ) (B : ℤ), zeta Q ^ ((j : ℤ) * B) = (zeta Q ^ B) ^ j := fun j B => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
  rw [hblock _ _ c (by ext i j; rcases i with i | i <;> simp [c, cMat, Matrix.toBlocks₂₁, listOf])]
  refine mul_ne_zero ?_ ?_
  · have : c.toBlocks₁₁ = Matrix.of fun i' i : Fin m₁ =>
        (zeta Q ^ firstDigit T Q closed hne (Sum.inl i)) ^ (i' : ℕ) *
          (T.Dprime Q closed 0 (firstDigit T Q closed hne (Sum.inl i)))⁻¹ := by
      ext i' i; simp [c, cMat, Matrix.toBlocks₁₁, listOf, jIndex, hzp, div_eq_mul_inv]
    rw [this]
    refine det_vand_diag _ (fun i i' h => ?_) _ fun i => inv_ne_zero (hd (Sum.inl i) rfl)
    have := firstDigit_injOn T Q closed hne 0 rfl rfl h
    simpa using this
  · rw [hblock _ _ c.toBlocks₂₂ (by ext i j; simp [c, cMat, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, listOf])]
    refine mul_ne_zero ?_ ?_
    · have : c.toBlocks₂₂.toBlocks₁₁ = Matrix.of fun i' i : Fin m₂ =>
          (zeta Q ^ firstDigit T Q closed hne (Sum.inr (Sum.inl i))) ^ (i' : ℕ) *
            (T.Dprime Q closed 1 (firstDigit T Q closed hne (Sum.inr (Sum.inl i))))⁻¹ := by
        ext i' i; simp [c, cMat, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, listOf, jIndex, hzp, div_eq_mul_inv]
      rw [this]
      refine det_vand_diag _ (fun i i' h => ?_) _ fun i => inv_ne_zero (hd (Sum.inr (Sum.inl i)) rfl)
      have := firstDigit_injOn T Q closed hne 1 rfl rfl h
      simpa using this
    · have : c.toBlocks₂₂.toBlocks₂₂ = Matrix.of fun i' i : Fin m₃ =>
          (zeta Q ^ firstDigit T Q closed hne (Sum.inr (Sum.inr i))) ^ (i' : ℕ) *
            (T.Dprime Q closed 2 (firstDigit T Q closed hne (Sum.inr (Sum.inr i))))⁻¹ := by
        ext i' i; simp [c, cMat, Matrix.toBlocks₂₂, listOf, jIndex, hzp, div_eq_mul_inv]
      rw [this]
      refine det_vand_diag _ (fun i i' h => ?_) _ fun i => inv_ne_zero (hd (Sum.inr (Sum.inr i)) rfl)
      have := firstDigit_injOn T Q closed hne 2 rfl rfl h
      simpa using this


/-- `N(T)`: column `a` of `G` divided by `T^{B_a}` -/
def NPoly : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Polynomial ℂ) := fun a' a =>
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q closed a, Polynomial.C (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q closed (listOf a) u) *
      Polynomial.X ^ (u - firstDigit T Q closed hne a).toNat
  else 0

theorem NPoly_eval_zero : (NPoly T Q closed hne).map (Polynomial.evalRingHom 0) = cMat T Q closed hne := by
  ext a' a
  simp only [NPoly, cMat, Matrix.map_apply]
  split_ifs with h
  · rw [Polynomial.coe_evalRingHom, Polynomial.eval_finsetSum, Finset.sum_eq_single (firstDigit T Q closed hne a)]
    · simp
    · intro u hu hne'
      have h1 := firstDigit_le T Q closed hne hu
      have : (u - firstDigit T Q closed hne a).toNat ≠ 0 := by omega
      simp [zero_pow this]
    · intro h'; exact absurd (firstDigit_mem T Q closed hne a) h'
  · simp

theorem varT_ne_zero' : (varT : KT m₁ m₂ m₃) ≠ 0 := varT_ne_zero

theorem G_factor : T.Gmat Q closed = ((NPoly T Q closed hne).map (Polynomial.aeval (varT : KT m₁ m₂ m₃)).toRingHom) *
    diagonal (fun a => (varT : KT m₁ m₂ m₃) ^ firstDigit T Q closed hne a) := by
  ext a' a
  rw [Matrix.mul_diagonal, Matrix.map_apply]
  simp only [Trio.Gmat, NPoly]
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_assoc, ← zpow_natCast,
      ← zpow_add₀ varT_ne_zero]
    congr 2
    have := firstDigit_le T Q closed hne hu
    rw [Int.toNat_of_nonneg (by omega)]; ring
  · simp

theorem aeval_varT_injective : Function.Injective (Polynomial.aeval (R := ℂ) (varT : KT m₁ m₂ m₃)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : Polynomial.aeval (R := ℂ) (varT : KT m₁ m₂ m₃) p =
      algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) _ (Polynomial.aeval (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) p) := by
    rw [← Polynomial.aeval_algebraMap_apply]; rfl
  rw [h1, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hp
  apply Polynomial.funext
  intro t
  have := congrArg (MvPolynomial.aeval (fun _ : ZX m₁ m₂ m₃ => t)) hp
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, map_zero] at this
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this

include hne in
/-- **`det G(T) ≠ 0`** (Lemma `w2-inputs`(a)), when every arc has a digit -/
theorem Gmat_det_ne_zero : (T.Gmat Q closed).det ≠ 0 := by
  rw [G_factor T Q closed hne, det_mul, det_diagonal]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ varT_ne_zero)
  have e : ((NPoly T Q closed hne).map (Polynomial.aeval (R := ℂ) (varT : KT m₁ m₂ m₃)).toRingHom).det =
      (Polynomial.aeval (R := ℂ) (varT : KT m₁ m₂ m₃)).toRingHom (NPoly T Q closed hne).det :=
    (RingHom.map_det _ _).symm
  rw [e]
  intro h0
  have h1 : (NPoly T Q closed hne).det = 0 := aeval_varT_injective (by simpa using h0)
  apply cMat_det_ne_zero T Q closed hne
  rw [← NPoly_eval_zero]
  have e2 : ((NPoly T Q closed hne).map (Polynomial.evalRingHom (0 : ℂ))).det =
      Polynomial.evalRingHom (0 : ℂ) (NPoly T Q closed hne).det := (RingHom.map_det _ _).symm
  rw [e2, h1, map_zero]

end IK

end S3
