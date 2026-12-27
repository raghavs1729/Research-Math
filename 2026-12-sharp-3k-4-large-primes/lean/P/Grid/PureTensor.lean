import P.Grid.PureRank
import P.Linalg.TensorFacts

/-!
# Grid/PureTensor — `Σ_v (ι_{e_v} J) ⊗ X_v` has rank at most `2ν` (w1-second.tex)

If `ν × ν` matrices `X_v` (one per arc `v`) commute whenever `v, v'` lie in different lists, then
`Σ_v (ι_{e_v} J) ⊗ X_v` has rank `≤ 2ν` (`rank_pureTensor_le`): its entry at `((a, α), (b, β))` is
the entry of the cross block `𝔐` of the list sums `X^{(l)} = Σ_{v ∈ list l} X_v` at
`((list a, α), (list b, β))` (`J(e_v, e_a, e_b) = det(e_{list v}, e_{list a}, e_{list b})`), so the
matrix is a submatrix (with repetitions) of `𝔐`, and `rank_crossBlock_le` applies.

This is the rank statement of (O1) in identity (5): at a root of unity the grid matrix
`L̃(0, δ) = Σ_v (ι_{e_v} J) ⊗ X_v` with `X_v = v_v(n) I + δ(…)`, the pair terms of list `i(j)` acting on
the `j`-th tensor factor. With `pow_dvd_minor_of_rank` (`Grid/MinorOrder.lean`) every minor of order
`q` then vanishes there to order `≥ q − 2ν`.
-/

open Matrix Kronecker

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- the list sums `X^{(l)}` -/
def listMat (X : Idx m₁ m₂ m₃ → Matrix ι ι K) (l : Fin 3) : Matrix ι ι K :=
  ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), X v

theorem listMat_comm (X : Idx m₁ m₂ m₃ → Matrix ι ι K)
    (hc : ∀ v w, listOf v ≠ listOf w → X v * X w = X w * X v) (i j : Fin 3) :
    listMat X i * listMat X j = listMat X j * listMat X i := by
  by_cases hij : i = j
  · rw [hij]
  simp only [listMat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun v hv => ?_
  refine hc w v ?_
  rw [(Finset.mem_filter.1 hw).2, (Finset.mem_filter.1 hv).2]
  first | exact hij | exact Ne.symm hij

theorem crossBlocks_apply (Y : Fin 3 → Matrix ι ι K) (i j : Fin 3) (α β : ι) :
    crossBlocks Y i j α β = ∑ l, ((Pi.single l 1 : Fin 3 → K) ⬝ᵥ
      ((Pi.single i 1 : Fin 3 → K) ⨯₃ Pi.single j 1)) * Y l α β := by
  fin_cases i <;> fin_cases j <;>
    simp [crossBlocks, Fin.sum_univ_three, cross_apply, dotProduct, Pi.single_apply]

/-- **the rank on a pure tensor** -/
theorem rank_pureTensor_le (X : Idx m₁ m₂ m₃ → Matrix ι ι K)
    (hc : ∀ v w, listOf v ≠ listOf w → X v * X w = X w * X v) :
    (∑ v, contract (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → K)
      (Pi.single v 1) ⊗ₖ X v).rank ≤ 2 * Fintype.card ι := by
  classical
  have hN : (∑ v, contract (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → K)
      (Pi.single v 1) ⊗ₖ X v) =
      (crossBlock (listMat X)).submatrix (fun p => (listOf p.1, p.2)) (fun p => (listOf p.1, p.2)) := by
    ext ⟨a, α⟩ ⟨b, β⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, submatrix_apply, crossBlock]
    rw [crossBlocks_apply]
    have hcon : ∀ v, contract (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → K)
        (Pi.single v 1) a b = Jform v a b := by
      intro v
      simp only [contract, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    simp only [hcon, Jform_eq, listMat, Matrix.sum_apply, Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ (fun v : Idx m₁ m₂ m₃ => listOf v)]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v hv => ?_
    rw [(Finset.mem_filter.1 hv).2]
  rw [hN]
  exact (rank_submatrix_le _ _ _).trans (rank_crossBlock_le _ (listMat_comm X hc))

end Circle.Grid
