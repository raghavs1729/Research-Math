import P.S3.Residual
import P.Fuchs.Specialize
import P.Circle.S3Statements
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The scaled contraction of B3.1 (focallocus.md l.31–33)

`M(t, w, p) = ι_w τ₁(t) + ι_{e p} τ(t)` with `τ(t) = J + t τ₁(t)`: the entries of `τ₁` are the
entire functions `(e^{t d} − 1)/t` (`dslope`). For `w ∈ E` and `t ≠ 0`,
`L_t(w + t e p) = t M(t, w, p)` (`Lt_eq_smul_M`), so both have the same rank; at `t = 0`,
`M(0, w, p) = ι_w S + ι_{e p} J` (`M_zero`).
-/

open Matrix Circle Fuchs

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- `(e^{t c} − 1)/t`, entire -/
def phiE (c : ℂ) : ℂ → ℂ := dslope (fun t => Complex.exp (t * c)) 0

theorem differentiable_phiE (c : ℂ) : Differentiable ℂ (phiE c) := by
  have h : DifferentiableOn ℂ (phiE c) Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (fun t _ => ((differentiableAt_id.mul_const c).cexp).differentiableWithinAt)
  exact fun t => h.differentiableAt Filter.univ_mem

theorem phiE_zero (c : ℂ) : phiE c 0 = c := by
  rw [phiE, dslope_same]
  have : HasDerivAt (fun t : ℂ => Complex.exp (t * c)) (Complex.exp (0 * c) * (1 * c)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).mul_const c).cexp
  rw [this.deriv]; simp

theorem mul_phiE (c t : ℂ) : t * phiE c t = Complex.exp (t * c) - 1 := by
  have := sub_smul_dslope (fun t : ℂ => Complex.exp (t * c)) 0 t
  simpa [phiE] using this

/-- the exponents `d_{ijk} = b_i + b_j + b_k − K_{ijk}` -/
def dexp (T : Trio m₁ m₂ m₃) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : ℂ :=
  ((T.A.b i + T.B.b j + T.C.b k - T.K i j k : ℝ) : ℂ)

/-- `τ₁(t) = (τ(t) − J)/t` -/
def tau1 (T : Trio m₁ m₂ m₃) (t : ℂ) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
  altExtend fun i j k => phiE (dexp T i j k) t

theorem tauExp_eq (T : Trio m₁ m₂ m₃) (t : ℂ) (u v w : Idx m₁ m₂ m₃) :
    T.tauExp t u v w = Jform u v w + t * tau1 T t u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp only [Trio.tauExp, tau1, Jform, altExtend, mul_phiE, dexp, mul_neg, mul_zero,
      add_zero] <;> ring

theorem tau1_zero (T : Trio m₁ m₂ m₃) : tau1 T 0 = T.Sexp (F := ℂ) := by
  funext u v w
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [tau1, Trio.Sexp, altExtend, phiE_zero, dexp]

theorem tauExp_zero (T : Trio m₁ m₂ m₃) : T.tauExp 0 = Jform (F := ℂ) := by
  funext u v w; rw [tauExp_eq]; simp

/-- `e p = Σ_l p_l e_l` -/
def eOf (p : Fin 3 → ℂ) : Idx m₁ m₂ m₃ → ℂ := ∑ l, p l • eVec l

/-- the scaled contraction `M(t, w, p)` -/
def Mmat (T : Trio m₁ m₂ m₃) (t : ℂ) (w : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  contract (tau1 T t) w + contract (T.tauExp t) (eOf p)

theorem contract_add_vec {τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ}
    (x y : Idx m₁ m₂ m₃ → ℂ) : contract τ (x + y) = contract τ x + contract τ y := by
  ext v w; simp [contract, add_mul, Finset.sum_add_distrib]

theorem contract_smul_vec {τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ} (c : ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) : contract τ (c • x) = c • contract τ x := by
  ext v w
  simp only [contract, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem contract_Jform_eq_zero {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ _)) :
    contract (Jform (F := ℂ)) w = 0 := by
  ext a b
  simp only [contract, Matrix.zero_apply, Jform_eq_lcF]
  have := sum_listOf_mul_eq_zero (fun l => (lcF l (listOf a) (listOf b) : ℂ)) hw
  rw [← this]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

theorem Lt_eq_smul_M (T : Trio m₁ m₂ m₃) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ (zeroSum : Submodule ℂ _)) (t : ℂ) (p : Fin 3 → ℂ) :
    T.Lt t (w + t • eOf p) = t • Mmat T t w p := by
  have hτ : T.tauExp t = fun u v x => Jform u v x + t * tau1 T t u v x := by
    funext u v x; exact tauExp_eq T t u v x
  have hJt : contract (T.tauExp t) w = t • contract (tau1 T t) w := by
    rw [hτ]
    ext a b
    have h0 := congrFun (congrFun (contract_Jform_eq_zero hw) a) b
    simp only [contract, Matrix.zero_apply] at h0
    simp only [contract, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, h0,
      zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [Trio.Lt, contract_add_vec, hJt, contract_smul_vec, Mmat, smul_add]

theorem rank_Lt_eq_rank_M (T : Trio m₁ m₂ m₃) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ (zeroSum : Submodule ℂ _)) {t : ℂ} (ht : t ≠ 0) (p : Fin 3 → ℂ) :
    (T.Lt t (w + t • eOf p)).rank = (Mmat T t w p).rank := by
  rw [Lt_eq_smul_M T hw, rank_smul_ne_zero ht]

theorem M_zero (T : Trio m₁ m₂ m₃) (w : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) :
    Mmat T 0 w p = contract (T.Sexp (F := ℂ)) w + contract (Jform (F := ℂ)) (eOf p) := by
  rw [Mmat, tau1_zero, tauExp_zero]

end S3
