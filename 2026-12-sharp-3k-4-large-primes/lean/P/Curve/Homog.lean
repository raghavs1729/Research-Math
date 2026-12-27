import P.Curve.Library
import P.Circle.B2Statements

/-!
# Homogeneity from scaling invariance (the L5 for `HomogX`, B3.8)

`scale w μ f` multiplies the coefficient of `xᶜ` by `μ^{Σ_i w_i c_i}` (it is `f(μ^{w_i} x_i)`,
`eval_scale`). If `f ≠ 0` divides `scale w 2 f`, the quotient has degree `0` (same support), so
`2^{wt c}` is the same for all monomials of `f`: `f` is `w`-homogeneous. With `w = 1` on the `x`-variables
and `0` on `z`, this is `HomogX` (`homogX_of_dvd_scale`, stated for `Option ι`).
-/

open MvPolynomial Finset

namespace CirclePlan.Curve

variable {σ : Type*} [Fintype σ]

/-- the weight `Σ_i w_i c_i` of a monomial -/
def wt (w : σ → ℕ) (c : σ →₀ ℕ) : ℕ := ∑ i, c i * w i

/-- `f(μ^{w_i} x_i)` -/
noncomputable def scale (w : σ → ℕ) (μ : ℂ) (f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ c ∈ f.support, monomial c (μ ^ wt w c * f.coeff c)

theorem coeff_scale (w : σ → ℕ) (μ : ℂ) (f : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (scale w μ f).coeff m = μ ^ wt w m * f.coeff m := by
  classical
  rw [scale, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

theorem support_scale (w : σ → ℕ) {μ : ℂ} (hμ : μ ≠ 0) (f : MvPolynomial σ ℂ) :
    (scale w μ f).support = f.support := by
  ext m
  rw [mem_support_iff, mem_support_iff, coeff_scale]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ hμ) h⟩

theorem eval_scale (w : σ → ℕ) (μ : ℂ) (f : MvPolynomial σ ℂ) (x : σ → ℂ) :
    eval x (scale w μ f) = eval (fun i => μ ^ w i * x i) f := by
  rw [scale, map_sum, eval_eq']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, wt, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (c i) (w i))]
  ring

/-- **homogeneity from scaling**: `f ≠ 0`, `f ∣ f(2^{w_i} x_i)` ⇒ all monomials of `f` have the same weight -/
theorem exists_wt_eq_of_dvd_scale (w : σ → ℕ) {f : MvPolynomial σ ℂ} (hf : f ≠ 0)
    (hdvd : f ∣ scale w 2 f) : ∃ d, ∀ c ∈ f.support, wt w c = d := by
  obtain ⟨g, hg⟩ := hdvd
  have hsupp := support_scale w (two_ne_zero) f
  have htd : (scale w 2 f).totalDegree = f.totalDegree := by
    simp only [totalDegree, hsupp]
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    have := congrArg Finset.card hsupp
    rw [hg, support_zero, Finset.card_empty, eq_comm, Finset.card_eq_zero, support_eq_empty] at this
    exact hf this
  rw [hg, totalDegree_mul_of_isDomain hf hg0] at htd
  have hgC := totalDegree_eq_zero_iff_eq_C.mp (by omega : g.totalDegree = 0)
  set a := g.coeff 0
  rw [hgC] at hg
  have key : ∀ c ∈ f.support, (2 : ℂ) ^ wt w c = a := fun c hc => by
    have h1 := coeff_scale w 2 f c
    rw [hg, mul_comm, coeff_C_mul] at h1
    exact (mul_right_cancel₀ (mem_support_iff.mp hc) h1).symm
  obtain ⟨c₀, hc₀⟩ := support_nonempty.mpr hf
  refine ⟨wt w c₀, fun c hc => ?_⟩
  have h := (key c hc).trans (key c₀ hc₀).symm
  have : ((2 ^ wt w c : ℕ) : ℂ) = ((2 ^ wt w c₀ : ℕ) : ℂ) := by push_cast; exact h
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective this)

/-- the form of `HomogX` (`P/Circle/S3Defs.lean`, variables `Option ι`, `none = z` of weight `0`) -/
theorem homogX_of_dvd_scale {ι : Type*} [Fintype ι] {f : MvPolynomial (Option ι) ℂ} (hf : f ≠ 0)
    (hdvd : f ∣ scale (fun o => Option.elim o 0 fun _ => 1) 2 f) :
    ∃ d : ℕ, ∀ c ∈ f.support, (∑ a : ι, c (some a)) = d := by
  obtain ⟨d, hd⟩ := exists_wt_eq_of_dvd_scale _ hf hdvd
  refine ⟨d, fun c hc => ?_⟩
  rw [← hd c hc, wt, Fintype.sum_option]
  simp

/-- check against `HomogX` (`P/Circle/S3Defs.lean`; body copied, since
`ZX` is the same `Option (Idx m₁ m₂ m₃)`) -/
example {m₁ m₂ m₃ : ℕ} {f : MvPolynomial (Circle.ZX m₁ m₂ m₃) ℂ} (hf : f ≠ 0)
    (h : f ∣ scale (fun o => Option.elim o 0 fun _ => 1) 2 f) :
    ∃ d : ℕ, ∀ c ∈ f.support, (∑ a : Circle.Idx m₁ m₂ m₃, c (some a)) = d :=
  homogX_of_dvd_scale hf h

end CirclePlan.Curve
