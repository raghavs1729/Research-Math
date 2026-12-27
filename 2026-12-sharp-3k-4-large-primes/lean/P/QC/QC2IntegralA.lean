import P.QC.QC2Integral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# QC/QC2IntegralA — step (I1) of `lem:w3-integral`

`eigen_val_le`: for any valuation `v` of a field, a root of `det(μ − M)` for a matrix `M` with `v`-integral entries
is `v`-integral (`w3-orbit.tex` l.196–197: "every eigenvalue `λ(h)` is a root of a monic polynomial with
coefficients in the local ring … hence integral"). Proof: the characteristic polynomial is monic with coefficients in
the valuation subring of `v` (`Matrix.charpoly_map`), and `S3.PV.val_root_le` (`P/S3/OrdRoots.lean`).
-/

open Polynomial

noncomputable section

namespace Circle.QC2

/-- a root of a monic polynomial with `v`-integral coefficients is `v`-integral (any valuation) -/
theorem val_root_le' {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {p : K[X]} (hm : p.Monic) (hc : ∀ i, v (p.coeff i) ≤ 1) {x : K} (hx : p.eval x = 0) : v x ≤ 1 := by
  have h := S3.PV.val_root_le v.valuationSubring hm
    (fun i => (ValuationSubring.valuation_le_one_iff _ _).2 ((Valuation.mem_valuationSubring_iff v _).2 (hc i))) hx
  exact (Valuation.mem_valuationSubring_iff v x).1 ((ValuationSubring.valuation_le_one_iff _ _).1 h)

/-- **(I1)**: eigenvalues of a `v`-integral matrix are `v`-integral -/
theorem eigen_val_le {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, v (M i j) ≤ 1) {μ : K}
    (hμ : (Matrix.scalar n μ - M).det = 0) : v μ ≤ 1 := by
  set A := v.valuationSubring
  let M' : Matrix n n A := Matrix.of fun i j => ⟨M i j, (Valuation.mem_valuationSubring_iff v _).2 (hM i j)⟩
  have hMM : M = M'.map A.subtype := by ext i j; rfl
  refine val_root_le' v (M.charpoly_monic) (fun i => ?_) (by rw [Matrix.eval_charpoly]; exact hμ)
  rw [hMM, Matrix.charpoly_map, Polynomial.coeff_map]
  exact (Valuation.mem_valuationSubring_iff v _).1 (M'.charpoly.coeff i).2

end Circle.QC2
