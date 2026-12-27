import P.Claim4.Reparam
import P.Claim4.GenRank
import P.Claim4.Refined

/-!
# Toward `g ≤ b` (secondsections.md l.169–173)

* `Trio.gGen_eq_gNeg`: `g = g_neg(genE4, genPt + β genE4)`, the simultaneous test for `S_neg = τ'(1)` (entries `−K`),
  which is what the curve `z = 1 + t` through `τ_z` produces (`τ_{1+t} = J + t S_neg + O(t²)`).
* `rank_eval_le_rank_fraction`: one-variable specialization of rank: for a polynomial matrix, the rank at `t = a`
  is at most the rank over `K(t)`.

Still open (named in `Claim4Data.g_le_b`): the specialization of second forms along the curve `z = 1 + t`,
`x(t) = genE4 + t p`, and the identification of the generic point of the curve with the generic point of `b`.
-/

open Matrix Polynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `g` of the source as the simultaneous test for `S_neg` at a shifted point -/
theorem Trio.gGen_eq_gNeg (T : Trio m₁ m₂ m₃) :
    T.gGen = T.gNeg (xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃)
      ((genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) + T.startMul (genE4 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) :=
  T.gNum_eq_gNeg _ _

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]

/-- **rank at a point `≤` rank over the rational function field** (one variable) -/
theorem rank_eval_le_rank_fraction (M : Matrix ι κ K[X]) (a : K) :
    (M.map (evalRingHom a)).rank ≤ (M.map (algebraMap K[X] (FractionRing K[X]))).rank := by
  obtain ⟨r, c, h⟩ := GenRank.exists_submatrix_det_ne_zero (M.map (evalRingHom a))
  apply GenRank.le_rank_of_det_submatrix_ne_zero _ r c
  have hp : (M.submatrix r c).det ≠ 0 := by
    intro h0
    apply h
    rw [show (M.map (evalRingHom a)).submatrix r c = (M.submatrix r c).map (evalRingHom a) from rfl,
      show ((M.submatrix r c).map (evalRingHom a)).det = evalRingHom a (M.submatrix r c).det from
        (RingHom.map_det _ _).symm, h0, map_zero]
  rw [show (M.map (algebraMap K[X] (FractionRing K[X]))).submatrix r c =
      (M.submatrix r c).map (algebraMap K[X] (FractionRing K[X])) from rfl,
    show ((M.submatrix r c).map (algebraMap K[X] (FractionRing K[X]))).det =
      algebraMap K[X] (FractionRing K[X]) (M.submatrix r c).det from (RingHom.map_det _ _).symm]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hp

end Circle
