import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Saturated polynomial bases of kernels (paper Lemma polybasis, first sentence)

For a polynomial matrix `M`, the polynomial kernel `ker M ∩ F[T]^n` is a free `F[T]`-module (submodule of a free
module over a principal ideal domain, `Submodule.basisOfPid`). A basis `Y` of it (as columns) is saturated (every
polynomial kernel vector is an `F[T]`-combination), its columns are independent over `F(T)` and span the rational
kernel (clear denominators). Hence the number of columns is `n − rank M` over `F(T)` (`satBasis_card`).
-/

open Polynomial Matrix Module

noncomputable section

namespace Claim4

variable {F : Type*} [Field F]

/-- `F(T)` -/
local notation "Rt" => FractionRing F[X]

theorem map_mulVec_poly {m n : ℕ} (M : Matrix (Fin m) (Fin n) F[X]) (y : Fin n → F[X]) :
    (M.map (algebraMap F[X] Rt)) *ᵥ (fun v => algebraMap F[X] Rt (y v)) =
      fun i => algebraMap F[X] Rt ((M *ᵥ y) i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum]

/-- clearing denominators of a rational vector -/
theorem exists_clear {n : ℕ} (v : Fin n → Rt) :
    ∃ (a : F[X]) (y : Fin n → F[X]), a ≠ 0 ∧ ∀ i, algebraMap F[X] Rt (y i) = algebraMap F[X] Rt a * v i := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors F[X]) Finset.univ v
  choose y hy using fun i => hb i (Finset.mem_univ i)
  refine ⟨b, y, nonZeroDivisors.coe_ne_zero b, fun i => ?_⟩
  rw [hy i, Algebra.smul_def]

/-- **a saturated basis of the polynomial kernel** -/
theorem exists_satBasis {m n : ℕ} (M : Matrix (Fin m) (Fin n) F[X]) :
    ∃ (k : ℕ) (Y : Matrix (Fin n) (Fin k) F[X]),
      LinearIndependent F[X] Y.col ∧ M * Y = 0 ∧
      (∀ y, M *ᵥ y = 0 → ∃ b, y = Y *ᵥ b) ∧
      (∀ v : Fin n → Rt, (M.map (algebraMap F[X] Rt)) *ᵥ v = 0 →
        ∃ b, v = (Y.map (algebraMap F[X] Rt)) *ᵥ b) ∧
      LinearIndependent Rt (Y.map (algebraMap F[X] Rt)).col := by
  classical
  set N := LinearMap.ker M.mulVecLin
  obtain ⟨k, b⟩ := Submodule.basisOfPid (Pi.basisFun F[X] (Fin n)) N
  let Y : Matrix (Fin n) (Fin k) F[X] := Matrix.of fun v j => (b j : Fin n → F[X]) v
  have hcol : Y.col = fun j => (b j : Fin n → F[X]) := by funext j v; rfl
  have hmem : ∀ j, M *ᵥ (b j : Fin n → F[X]) = 0 := fun j => (b j).2
  have hY : ∀ r, Y *ᵥ r = ((∑ j, r j • b j : N) : Fin n → F[X]) := by
    intro r; funext v
    simp [Y, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hinj := IsFractionRing.injective F[X] Rt
  have hpolyind : LinearIndependent F[X] Y.col := by
    rw [hcol]
    exact b.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
  have hker0 : ∀ r, Y *ᵥ r = 0 → r = 0 := by
    intro r hr
    rw [hY] at hr
    have h0 : (∑ j, r j • b j : N) = 0 := Subtype.ext hr
    have := Fintype.linearIndependent_iff.1 b.linearIndependent r h0
    funext j; exact this j
  refine ⟨k, Y, hpolyind, ?_, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    have := congrFun (hmem j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Y] using this
  · intro y hy
    refine ⟨fun j => b.repr ⟨y, hy⟩ j, ?_⟩
    rw [hY]
    have := b.sum_repr ⟨y, hy⟩
    exact (congrArg Subtype.val this).symm
  · intro v hv
    obtain ⟨a, y, ha, hy⟩ := exists_clear v
    have hyv : (fun i => algebraMap F[X] Rt (y i)) = algebraMap F[X] Rt a • v := by
      funext i; rw [hy i]; rfl
    have hMy : M *ᵥ y = 0 := by
      have h1 := map_mulVec_poly M y
      rw [hyv, Matrix.mulVec_smul, hv, smul_zero] at h1
      funext i
      exact hinj ((congrFun h1 i).symm.trans (by simp))
    have hNy : y ∈ N := hMy
    refine ⟨fun j => (algebraMap F[X] Rt a)⁻¹ * algebraMap F[X] Rt (b.repr ⟨y, hNy⟩ j), ?_⟩
    have hrep := congrArg Subtype.val (b.sum_repr ⟨y, hNy⟩)
    have hya : y = Y *ᵥ (fun j => b.repr ⟨y, hNy⟩ j) := by rw [hY]; exact hrep.symm
    have ha' : algebraMap F[X] Rt a ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap F[X] Rt)]; exact fun h => ha (hinj h)
    funext i
    set r := fun j => b.repr ⟨y, hNy⟩ j
    have hi : algebraMap F[X] Rt a * v i = ∑ j, algebraMap F[X] Rt (Y i j) * algebraMap F[X] Rt (r j) := by
      rw [← hy i, hya]
      simp [Matrix.mulVec, dotProduct, map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Eq.symm ?_
    calc ∑ j, algebraMap F[X] Rt (Y i j) * ((algebraMap F[X] Rt a)⁻¹ * algebraMap F[X] Rt (r j))
        = (algebraMap F[X] Rt a)⁻¹ * ∑ j, algebraMap F[X] Rt (Y i j) * algebraMap F[X] Rt (r j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = v i := by rw [← hi, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
  · rw [Fintype.linearIndependent_iff]
    intro r hr
    have hr' : (Y.map (algebraMap F[X] Rt)) *ᵥ r = 0 := by
      funext i
      have := congrFun hr i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm] using this
    obtain ⟨a, y, ha, hy⟩ := exists_clear r
    have hyv : (fun i => algebraMap F[X] Rt (y i)) = algebraMap F[X] Rt a • r := by
      funext i; rw [hy i]; rfl
    have h1 := map_mulVec_poly Y y
    rw [hyv, Matrix.mulVec_smul, hr', smul_zero] at h1
    have hY0 : Y *ᵥ y = 0 := by
      funext i; exact hinj ((congrFun h1 i).symm.trans (by simp))
    have hy0 := hker0 y hY0
    have ha' : algebraMap F[X] Rt a ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap F[X] Rt)]; exact fun h => ha (hinj h)
    intro j
    have := hy j
    rw [hy0, Pi.zero_apply, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left ha'

/-- the number of columns of a basis of the rational kernel -/
theorem card_add_rank {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Rt) (Y : Matrix (Fin n) (Fin k) Rt)
    (hMY : M * Y = 0) (hsp : ∀ v, M *ᵥ v = 0 → ∃ b, v = Y *ᵥ b) (hind : LinearIndependent Rt Y.col) :
    k + M.rank = n := by
  have hker : LinearMap.ker M.mulVecLin = Submodule.span Rt (Set.range Y.col) := by
    apply le_antisymm
    · intro v hv
      obtain ⟨b, rfl⟩ := hsp v hv
      have : Y *ᵥ b = ∑ j, b j • Y.col j := by
        funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self j))
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show M *ᵥ Y.col j = 0
      funext i
      have := congrFun (congrFun hMY i) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using this
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_span_eq_card hind, Fintype.card_fin, Module.finrank_fin_fun] at h1
  rw [Matrix.finrank_range_mulVecLin] at h1; omega

end Claim4
