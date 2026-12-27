import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Complex.Basic

/-!
# S45/TanGraphPt — the linear algebra at one point (generalized eigenspaces modulo the kernel)

`pt_core`: let `ω, A` be square matrices, `H = ker ω`, `A H ⊆ H`, and `U` a matrix with a right inverse whose
columns `U_a` satisfy `(A − μ_a)^N U_a ∈ H` (`N ≥ size`). If `A W ∈ H`, then `W` is, modulo `H`, a combination of
the columns `U_a` with `μ_a = 0`. (Generalized eigenspaces of the operator induced on `ℂⁿ / H` are independent.)

This is the step "`W_j ∈ K_y` is in the generalized `0`-eigenspace of the representing operator of the graph point
`y`, and only the distinguished eigenform vanishes at `y`" of the derivation of `ChartGInput`.
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem toLin'_pow_sub (A : Matrix n n ℂ) (μ : ℂ) (N : ℕ) (v : n → ℂ) :
    ((A - μ • 1) ^ N) *ᵥ v = ((Matrix.toLin' A - μ • 1) ^ N) v := by
  have : Matrix.toLin' ((A - μ • 1) ^ N) = (Matrix.toLin' A - μ • 1) ^ N := by
    rw [show (Matrix.toLin' : Matrix n n ℂ → _) = Matrix.toLinAlgEquiv' from rfl, map_pow, map_sub,
      map_smul, map_one]
  rw [← Matrix.toLin'_apply, this]

/-- **generalized eigenspaces modulo the kernel** -/
theorem pt_core (ω A U Uinv : Matrix n n ℂ) (hU : U * Uinv = 1) (μ : n → ℂ) (N : ℕ)
    (hAH : ∀ v, ω *ᵥ v = 0 → ω *ᵥ (A *ᵥ v) = 0)
    (hcol : ∀ a, ω *ᵥ (((A - μ a • 1) ^ N) *ᵥ fun b => U b a) = 0)
    (W : n → ℂ) (hW : ω *ᵥ (A *ᵥ W) = 0) :
    ∃ κ : n → ℂ, ∃ h : n → ℂ, ω *ᵥ h = 0 ∧
      W = (∑ a ∈ Finset.univ.filter (fun a => μ a = 0), κ a • fun b => U b a) + h := by
  classical
  set H : Submodule ℂ (n → ℂ) := LinearMap.ker (Matrix.toLin' ω) with hH
  have memH : ∀ v, v ∈ H ↔ ω *ᵥ v = 0 := fun v => by rw [hH, LinearMap.mem_ker, Matrix.toLin'_apply]
  set A' := Matrix.toLin' A
  have hA' : H ≤ H.comap A' := fun v hv => by
    rw [Submodule.mem_comap, memH, Matrix.toLin'_apply]; exact hAH v ((memH v).1 hv)
  set Ab := H.mapQ H A' hA'
  -- powers commute with the quotient map
  have hpow : ∀ (c : ℂ) (k : ℕ) (v : n → ℂ),
      ((Ab - c • 1) ^ k) (H.mkQ v) = H.mkQ (((A' - c • 1) ^ k) v) := by
    intro c k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
      have : (Ab - c • 1) (H.mkQ v) = H.mkQ ((A' - c • 1) v) := by
        simp [Ab, Submodule.mapQ_apply]
      rw [this, ih]
  set κ := Uinv *ᵥ W
  have hWsum : W = ∑ a, κ a • fun b => U b a := by
    have h1 : U *ᵥ (Uinv *ᵥ W) = W := by rw [mulVec_mulVec, hU, one_mulVec]
    conv_lhs => rw [← h1]
    funext b
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  -- the columns lie in generalized eigenspaces of `Ab`
  have hcolQ : ∀ a, H.mkQ (fun b => U b a) ∈ Module.End.genEigenspace Ab (μ a) ⊤ := by
    intro a
    rw [Module.End.mem_genEigenspace]
    refine ⟨N, le_top, ?_⟩
    rw [LinearMap.mem_ker, hpow, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, memH,
      ← toLin'_pow_sub]
    exact hcol a
  have hWQ : H.mkQ W ∈ Module.End.genEigenspace Ab 0 ⊤ := by
    rw [Module.End.mem_genEigenspace]
    refine ⟨1, le_top, ?_⟩
    rw [LinearMap.mem_ker, hpow, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, memH,
      ← toLin'_pow_sub, pow_one, zero_smul, sub_zero]
    exact hW
  set X0 := ∑ a ∈ Finset.univ.filter (fun a => μ a = 0), κ a • H.mkQ (fun b => U b a)
  set X1 := ∑ a ∈ Finset.univ.filter (fun a => μ a ≠ 0), κ a • H.mkQ (fun b => U b a)
  have hsplit : H.mkQ W = X0 + X1 := by
    rw [hWsum, map_sum]
    simp only [map_smul]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hX0 : X0 ∈ Module.End.genEigenspace Ab 0 ⊤ := by
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have := hcolQ a
    rwa [(Finset.mem_filter.1 ha).2] at this
  have hX1a : X1 ∈ Module.End.genEigenspace Ab 0 ⊤ := by
    have : X1 = H.mkQ W - X0 := by rw [hsplit]; abel
    rw [this]; exact Submodule.sub_mem _ hWQ hX0
  have hX1b : X1 ∈ ⨆ (j) (_ : j ≠ (0 : ℂ)), Module.End.genEigenspace Ab j ⊤ := by
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem (μ a)
      (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 ha).2 (hcolQ a))
  have hdisj := (iSupIndep_def.1 (Module.End.independent_genEigenspace Ab ⊤)) 0
  have hX1 : X1 = 0 := (Submodule.disjoint_def.1 hdisj) X1 hX1a hX1b
  refine ⟨κ, W - ∑ a ∈ Finset.univ.filter (fun a => μ a = 0), κ a • fun b => U b a, ?_, by abel⟩
  rw [← memH, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hsplit, hX1,
    add_zero, map_sum]
  simp only [map_smul]
  exact sub_self _

end TG

end S45

end Circle
