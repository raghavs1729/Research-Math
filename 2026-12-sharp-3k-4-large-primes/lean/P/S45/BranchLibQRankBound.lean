import P.S45.BranchLibQBase
import P.S45.BranchLibQJacobian
import P.S3.FocalMatrix

/-!
# The rank of `L_t(y)` is at most the generic rank (B3.1, step C)

`τ(t)_{uvw} = e^{t s_u} e^{t s_v} e^{t s_w} (τ_{e^t})_{uvw}` with `s` the lifted starts
(`tauExp_eq_shift`), so `L_t(y) = D · ι_{D y} τ_{e^t} · D` with `D = diag e^{t s}`
(`Lt_eq_conj`). Evaluating the polynomial model `omegaP` gives `rank ι_x τ_z ≤ twoR` for `z ≠ 0`
(`rank_contract_tauZ_le_twoR`), hence `rank L_t(y) ≤ twoR` (`rank_Lt_le_twoR`).
-/

open Matrix MvPolynomial Circle Fuchs

noncomputable section

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

/-- the start-shift factors -/
def shift (T : Trio m₁ m₂ m₃) (t : ℂ) (a : Idx m₁ m₂ m₃) : ℂ :=
  Complex.exp (t * (T.startOf a : ℂ))

theorem exp_dexp (T : Trio m₁ m₂ m₃) (t : ℂ) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    Complex.exp (t * ((T.A.b i + T.B.b j + T.C.b k - T.K i j k : ℝ) : ℂ)) =
      Complex.exp (t * (T.A.b i : ℂ)) * Complex.exp (t * (T.B.b j : ℂ)) *
        Complex.exp (t * (T.C.b k : ℂ)) * Complex.exp t ^ (-(T.K i j k)) := by
  rw [← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem tauExp_eq_shift (T : Trio m₁ m₂ m₃) (t : ℂ) (u v w : Idx m₁ m₂ m₃) :
    T.tauExp t u v w = shift T t u * shift T t v * shift T t w * T.tauZ (Complex.exp t) u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp only [Trio.tauExp, Trio.tauZ, altExtend, shift, Trio.startOf, exp_dexp, mul_zero,
      mul_neg] <;> ring

theorem Lt_eq_conj (T : Trio m₁ m₂ m₃) (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) :
    T.Lt t y = diagonal (shift T t) *
      contract (T.tauZ (Complex.exp t)) (fun a => shift T t a * y a) * diagonal (shift T t) := by
  ext v w
  simp only [Trio.Lt, contract, diagonal_mul, mul_diagonal, tauExp_eq_shift, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem isUnit_det_shift (T : Trio m₁ m₂ m₃) (t : ℂ) : IsUnit (diagonal (shift T t)).det := by
  rw [det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)

/-- evaluation of the polynomial model at a point with `z ≠ 0` -/
theorem map_eval_omegaP (T : Trio m₁ m₂ m₃) {z : ℂ} (hz : z ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ) :
    (omegaP T).map (eval (fun o => Option.elim o z x)) =
      z ^ Dexp T • contract (T.tauZ z) x := by
  ext v w
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [omegaP, contract, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, tauP, map_altExtend', Trio.tauZ, mul_left_comm, mul_altExtend (z ^ Dexp T)]
  congr 1
  · simp
  congr 1
  funext i j k
  rw [map_pow, zpow_mul_zpow_toNat hz (K_le_Dexp T i j k)]
  simp

theorem rank_contract_tauZ_le_twoR (T : Trio m₁ m₂ m₃) {z : ℂ} (hz : z ≠ 0)
    (x : Idx m₁ m₂ m₃ → ℂ) : (contract (T.tauZ z) x).rank ≤ twoR T := by
  have h := rank_eval_le_genRank (omegaP T) (fun o => Option.elim o z x)
  rw [map_eval_omegaP T hz x, rank_smul_ne_zero (zpow_ne_zero _ hz), map_omegaP,
    rank_smul_ne_zero (zpow_ne_zero _ genPt_none_ne_zero)] at h
  exact h

theorem rank_Lt_le_twoR (T : Trio m₁ m₂ m₃) (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) :
    (T.Lt t y).rank ≤ twoR T := by
  rw [Lt_eq_conj, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_shift T t),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_shift T t)]
  exact rank_contract_tauZ_le_twoR T (Complex.exp_ne_zero t) _

end S3Q
