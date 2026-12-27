import P.S5.MarkedHyp
import P.S5.JacEval
import P.S5.MarkedBasic

/-!
# S5/GermRank — exponential versus arc coordinates; the projection to `E` as a linear map

For B5.7(c): with `z = e^t` and `x_a = e^{t b_a} y_a`, `ω(z, x) = D · L_t(y) · D` with
`D = diag(e^{−t b})`, so the ranks agree (`rank_omega_exp`). `projE'` (Line.lean) is linear, the
identity on `E`, and `u_l ∘ projE' = 0` (`piE`).
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.S5c

open Circle

variable {m₁ m₂ m₃ : ℕ}

theorem altExtend_weight {F : Type*} [Field F] (φ : Idx m₁ m₂ m₃ → F)
    (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u v w : Idx m₁ m₂ m₃) :
    altExtend (fun i j k => φ (Sum.inl i) * φ (Sum.inr (Sum.inl j)) * φ (Sum.inr (Sum.inr k)) *
      g i j k) u v w = φ u * φ v * φ w * altExtend g u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp only [altExtend, mul_zero] <;> ring

theorem tauExp_eq (T : Trio m₁ m₂ m₃) (t : ℂ) (u v w : Idx m₁ m₂ m₃) :
    T.tauExp t u v w = Complex.exp (t * T.startOf u) * Complex.exp (t * T.startOf v) *
      Complex.exp (t * T.startOf w) * T.tauZ (Complex.exp t) u v w := by
  have h : T.tauExp t = altExtend (fun i j k =>
      Complex.exp (t * T.startOf (Sum.inl i)) * Complex.exp (t * T.startOf (Sum.inr (Sum.inl j))) *
        Complex.exp (t * T.startOf (Sum.inr (Sum.inr k))) * Complex.exp t ^ (-(T.K i j k))) := by
    unfold Trio.tauExp
    congr 1
    funext i j k
    rw [← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [Trio.startOf]
    push_cast
    ring
  rw [h, altExtend_weight (fun a => Complex.exp (t * T.startOf a))]
  rfl

/-- `ω(e^t, e^{tb} y) = D L_t(y) D`, `D = diag(e^{−tb})` -/
theorem omega_exp (T : Trio m₁ m₂ m₃) (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) :
    omegaAt T (Complex.exp t) (fun a => Complex.exp (t * T.startOf a) * y a) =
      diagonal (fun a => Complex.exp (-(t * T.startOf a))) * T.Lt t y *
        diagonal (fun a => Complex.exp (-(t * T.startOf a))) := by
  ext v w
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [omegaAt, contract, Trio.Lt, tauExp_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hv : Complex.exp (-(t * T.startOf v)) * Complex.exp (t * T.startOf v) = 1 := by
    rw [← Complex.exp_add]; simp
  have hw : Complex.exp (t * T.startOf w) * Complex.exp (-(t * T.startOf w)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination -(Complex.exp (t * T.startOf u) * y u * T.tauZ (Complex.exp t) u v w) *
      (Complex.exp (t * T.startOf w) * Complex.exp (-(t * T.startOf w))) * hv -
    (Complex.exp (t * T.startOf u) * y u * T.tauZ (Complex.exp t) u v w) * hw

/-- **ranks agree** in exponential and arc coordinates -/
theorem rank_omega_exp (T : Trio m₁ m₂ m₃) (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) :
    (omegaAt T (Complex.exp t) (fun a => Complex.exp (t * T.startOf a) * y a)).rank =
      (T.Lt t y).rank := by
  classical
  have hD : IsUnit (diagonal (fun a : Idx m₁ m₂ m₃ => Complex.exp (-(t * T.startOf a)))).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => Complex.exp_ne_zero _
  rw [omega_exp, rank_mul_eq_left_of_isUnit_det _ _ hD, rank_mul_eq_right_of_isUnit_det _ _ hD]

theorem mem_zeroSum_iff (x : Idx m₁ m₂ m₃ → ℂ) :
    x ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ↔ ∀ l, listSum l x = 0 := by
  simp [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]

/-- the list containing `v` -/
abbrev listOfSet (v : Idx m₁ m₂ m₃) : Finset (Idx m₁ m₂ m₃) :=
  Finset.univ.filter (fun w => listOf w = listOf v)

/-- `projE'` as a linear map -/
def piEl : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) where
  toFun := projE'
  map_add' x y := by
    funext v
    simp only [projE', Pi.add_apply, Finset.sum_add_distrib, add_div]
    ring
  map_smul' c x := by
    funext v
    simp only [projE', Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum,
      mul_div_assoc]
    ring

/-- `projE'` as a continuous linear map -/
def piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] (Idx m₁ m₂ m₃ → ℂ) := LinearMap.toContinuousLinearMap piEl

theorem piE_apply (x : Idx m₁ m₂ m₃ → ℂ) : piE x = projE' x := rfl

theorem listSum_projE' (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ) : listSum l (projE' x) = 0 := by
  change ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), projE' x v = 0
  have h : ∀ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), projE' x v =
      x v - (∑ w ∈ Finset.univ.filter (fun w => listOf w = l), x w) /
        ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)).card : ℂ) := by
    intro v hv
    rw [(Finset.mem_filter.mp hv).2.symm]
    rfl
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)).card : ℂ) = 0
  · have : Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l) = ∅ := by
      rw [← Finset.card_eq_zero]; exact_mod_cast hc
    simp [this]
  · field_simp
    ring

theorem projE'_mem (x : Idx m₁ m₂ m₃ → ℂ) : projE' x ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
  (mem_zeroSum_iff _).mpr fun l => listSum_projE' l x

theorem projE'_of_mem (x : Idx m₁ m₂ m₃ → ℂ) (hx : ∀ l, listSum l x = 0) : projE' x = x := by
  funext v
  have h := hx (listOf v)
  change ∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf v), x w = 0 at h
  simp [projE', h]

/-- **chain rule for `evalZX`** along a curve `(z(ε), x(ε))` -/
theorem hasDerivAt_evalZX (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : ℂ → ℂ)
    (x : ℂ → Idx m₁ m₂ m₃ → ℂ) (z' : ℂ) (x' : Idx m₁ m₂ m₃ → ℂ) (t₀ : ℂ)
    (hz : HasDerivAt z z' t₀) (hx : ∀ a, HasDerivAt (fun ε => x ε a) (x' a) t₀) :
    HasDerivAt (fun ε => evalZX (z ε, x ε) f)
      (evalZX (z t₀, x t₀) (MvPolynomial.pderiv none f) * z' +
        ∑ a, evalZX (z t₀, x t₀) (MvPolynomial.pderiv (some a) f) * x' a) t₀ := by
  classical
  have h := hasDerivAt_mvEval f (fun ε o => Option.elim o (z ε) (x ε))
    (fun o => Option.elim o z' x') t₀ (fun o => by cases o <;> simpa using (by first | exact hz | exact hx _))
  simpa [evalZX, Fintype.sum_option] using h

end Circle.S5c
