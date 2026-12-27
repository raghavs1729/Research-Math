import P.Claim4.RankMax
import P.Claim4.DegreeCount2

/-!
# The two sides of the degree count are section spaces

`Claim4.degree_count₂` bounds `dim 𝒴_L + dim 𝒴_R` for a matrix `L` over `ℂ(T)` indexed by `Fin n`. For
`L = 𝓛_*` of an adapted basis of a pencil `M₀ + δ M` (Adapted.lean), reindexed by `e : ι ≃ Fin n`:
* `𝒴_R` (`L Y = 0`) is the space of bounded polynomial vectors in `radSpace M₀ M` (`finrank_secR_eq`), by
  `Adapted.mulVec_lstar_eq_zero_iff`;
* `𝒴_L` (`Yᵀ L = 0`) is the same space for the transposed pencil `M₀ᵀ + δ Mᵀ` (`finrank_secY_eq`), through the
  transposed adapted basis (`Adapted.trans`, `𝓛_*` of it is `𝓛_*ᵀ`).
For the grid pencil, `secBaseᵀ = −secBase` and `secDir(y)ᵀ = −secDir(y^swap)` (the two directions of each pair
exchanged), and `radSpace (−A) (−B) = radSpace A B`, so `𝒴_L` is `secSpace` of the swapped directions
(`Trio.secSpace_swap`).
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Adapted

variable {M₀ M : Matrix ι ι K} (D : Adapted M₀ M)

/-- **the transposed adapted basis** -/
def trans : Adapted M₀ᵀ Mᵀ where
  r := D.r
  s := D.s
  G := D.G
  H := D.H
  hGH := D.hGH
  hHG := D.hHG
  A := D.Aᵀ
  a := D.aᵀ
  b := D.cᵀ
  c := D.bᵀ
  hA := by rw [det_transpose]; exact D.hA
  h₀ := by
    have := congrArg transpose D.h₀
    rw [transpose_mul, transpose_mul, transpose_transpose, fromBlocks_transpose] at this
    simpa [Matrix.mul_assoc] using this
  h₁ := by
    have := congrArg transpose D.h₁
    rw [transpose_mul, transpose_mul, transpose_transpose, fromBlocks_transpose] at this
    simpa [Matrix.mul_assoc] using this

theorem dstar_transpose {r s : ℕ} (A : Matrix (Fin r) (Fin r) K) (b : Matrix (Fin r) (Fin s) K)
    (c : Matrix (Fin s) (Fin r) K) : dstar Aᵀ cᵀ bᵀ = (dstar A b c)ᵀ := by
  simp only [dstar, gam, fromBlocks_transpose, transpose_zero, transpose_neg, transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

theorem trans_lstar : D.trans.lstar = D.lstarᵀ := by
  show D.Hᵀ * dstar D.Aᵀ D.cᵀ D.bᵀ * D.H = (D.Hᵀ * dstar D.A D.b D.c * D.H)ᵀ
  rw [dstar_transpose, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem mulVec_lstar_transpose_eq_zero_iff (Y : ι → K) :
    D.lstarᵀ *ᵥ Y = 0 ↔ Y ∈ Circle.radSpace M₀ᵀ Mᵀ := by
  rw [← D.trans_lstar]; exact D.trans.mulVec_lstar_eq_zero_iff Y

end Adapted

theorem radSpace_neg (A B : Matrix ι ι K) : Circle.radSpace (-A) (-B) = Circle.radSpace A B := by
  ext Y
  simp only [Circle.radSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq,
    Matrix.neg_mulVec, neg_eq_zero, neg_inj, dotProduct_neg]

end Claim4

namespace Circle

/-- `ℂ(T)` -/
local notation "Kt" => Trio.RatT

local notation "φ" => algebraMap ℂ[X] Trio.RatT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- bounded polynomial vectors whose image lies in `radSpace M₀ M` -/
def polySec (M₀ M : Matrix ι ι Kt) (W : ι → ℕ) : Submodule ℂ (ι → ℂ[X]) where
  carrier := {Y | (∀ i, (Y i).natDegree ≤ W i) ∧ (fun i => φ (Y i)) ∈ radSpace M₀ M}
  zero_mem' := ⟨fun i => by simp, by
    have h0 : (fun i => φ ((0 : ι → ℂ[X]) i)) = 0 := by funext i; simp
    rw [h0]; exact (radSpace M₀ M).zero_mem⟩
  add_mem' := by
    rintro Y Y' ⟨hd, hr⟩ ⟨hd', hr'⟩
    refine ⟨fun i => (natDegree_add_le _ _).trans (max_le (hd i) (hd' i)), ?_⟩
    have := (radSpace M₀ M).add_mem hr hr'
    convert this using 1
    funext i; simp
  smul_mem' := by
    rintro s Y ⟨hd, hr⟩
    refine ⟨fun i => (natDegree_smul_le _ _).trans (hd i), ?_⟩
    have := (radSpace M₀ M).smul_mem (algebraMap ℂ Kt s) hr
    convert this using 1
    funext i
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt]

theorem secSpace_eq_polySec {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (n₀ : ℕ) (lj : Fin n₀ → Fin 3)
    (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    T.secSpace Q n₀ lj x y = polySec (T.secBase Q n₀ x) (T.secDir Q n₀ lj y) (fun i => T.degBound Q i.1) := rfl

theorem polySec_neg (M₀ M : Matrix ι ι Kt) (W : ι → ℕ) : polySec (-M₀) (-M) W = polySec M₀ M W := by
  ext Y; simp only [polySec, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq,
    Claim4.radSpace_neg]

/-- the reindexing of polynomial vectors -/
abbrev reidx {n : ℕ} (e : ι ≃ Fin n) : (Fin n → ℂ[X]) ≃ₗ[ℂ] (ι → ℂ[X]) := LinearEquiv.funCongrLeft ℂ ℂ[X] e

theorem finrank_eq_of_reidx {n : ℕ} (e : ι ≃ Fin n) (S : Submodule ℂ (Fin n → ℂ[X])) (S' : Submodule ℂ (ι → ℂ[X]))
    (h : ∀ Y, Y ∈ S ↔ reidx e Y ∈ S') : finrank ℂ S = finrank ℂ S' := by
  have hm : S.map (reidx e : (Fin n → ℂ[X]) →ₗ[ℂ] (ι → ℂ[X])) = S' := by
    ext Z
    constructor
    · rintro ⟨Y, hY, rfl⟩; exact (h Y).1 hY
    · intro hZ
      refine ⟨(reidx e).symm Z, (h _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hZ), ?_⟩
      exact (reidx e).apply_symm_apply Z
  rw [← hm, LinearEquiv.finrank_map_eq]

theorem reidx_apply {n : ℕ} (e : ι ≃ Fin n) (Y : Fin n → ℂ[X]) (i : ι) : reidx e Y i = Y (e i) := rfl

theorem mulVec_reindex {n : ℕ} (e : ι ≃ Fin n) (N : Matrix ι ι Kt) (v : Fin n → Kt) :
    (N.submatrix e.symm e.symm *ᵥ v = 0) ↔ N *ᵥ (v ∘ e) = 0 := by
  constructor
  · intro h; funext i
    have := congrFun h (e i)
    rw [Matrix.submatrix_mulVec_equiv] at this
    simpa using this
  · intro h; funext i
    rw [Matrix.submatrix_mulVec_equiv]
    simp [h]

variable {M₀ M : Matrix ι ι Kt} (D : Claim4.Adapted M₀ M)

/-- **`𝒴_R` is the space of sections** -/
theorem finrank_secR_eq {n : ℕ} (e : ι ≃ Fin n) (W : ι → ℕ) :
    finrank ℂ (Claim4.secR (D.lstar.submatrix e.symm e.symm) (W ∘ e.symm)) = finrank ℂ (polySec M₀ M W) := by
  refine finrank_eq_of_reidx e _ _ fun Y => ?_
  simp only [Claim4.secR, Claim4.secY, polySec, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_setOf_eq, Matrix.vecMul_transpose, reidx_apply, Function.comp_apply]
  rw [← D.mulVec_lstar_eq_zero_iff]
  constructor
  · rintro ⟨hd, hk⟩
    refine ⟨fun i => by simpa using hd (e i), ?_⟩
    have := (mulVec_reindex e D.lstar _).1 hk
    exact this
  · rintro ⟨hd, hk⟩
    refine ⟨fun i => by simpa using hd (e.symm i), (mulVec_reindex e D.lstar _).2 hk⟩

/-- **`𝒴_L` is the space of sections of the transposed pencil** -/
theorem finrank_secY_eq {n : ℕ} (e : ι ≃ Fin n) (W : ι → ℕ) :
    finrank ℂ (Claim4.secY (D.lstar.submatrix e.symm e.symm) (W ∘ e.symm)) = finrank ℂ (polySec M₀ᵀ Mᵀ W) := by
  refine finrank_eq_of_reidx e _ _ fun Y => ?_
  simp only [Claim4.secY, polySec, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_setOf_eq, reidx_apply, Function.comp_apply]
  rw [← D.mulVec_lstar_transpose_eq_zero_iff]
  have e1 : (D.lstar.submatrix e.symm e.symm)ᵀ = D.lstarᵀ.submatrix e.symm e.symm := rfl
  rw [← Matrix.mulVec_transpose, e1]
  constructor
  · rintro ⟨hd, hk⟩
    exact ⟨fun i => by simpa using hd (e i), (mulVec_reindex e D.lstarᵀ _).1 hk⟩
  · rintro ⟨hd, hk⟩
    exact ⟨fun i => by simpa using hd (e.symm i), (mulVec_reindex e D.lstarᵀ _).2 hk⟩

namespace Trio

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- the directions of each pair exchanged -/
def swapDir {n₀ : ℕ} (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) : Fin n₀ → Fin 2 → ZMod Q → ℂ :=
  fun j => ![y j 1, y j 0]

theorem secBase_transpose (n₀ : ℕ) (x : Fin 3 → ZMod Q → ℂ) : (T.secBase Q n₀ x)ᵀ = -T.secBase Q n₀ x := by
  rw [secBase, Matrix.kronecker, ← kroneckerMap_transpose, map_alt (T.gridMat_alt Q x), transpose_one]
  ext a b; simp [kroneckerMap_apply]

theorem secDir_transpose (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    (T.secDir Q n₀ lj y)ᵀ = -T.secDir Q n₀ lj (swapDir Q y) := by
  simp only [secDir, transpose_sum, transpose_add, Matrix.kronecker, ← kroneckerMap_transpose,
    map_alt (T.gridMatOn_alt Q _ _), secQ, transpose_transpose, ← Finset.sum_neg_distrib, swapDir]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  simp [kroneckerMap_apply, secQ]

/-- **the left sections are the sections of the swapped directions** -/
theorem polySec_transpose (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    polySec (T.secBase Q n₀ x)ᵀ (T.secDir Q n₀ lj y)ᵀ (fun i => T.degBound Q i.1) =
      T.secSpace Q n₀ lj x (swapDir Q y) := by
  rw [secBase_transpose, secDir_transpose, polySec_neg]; rfl

end Trio

end Circle
