import P.Poly.Window
import P.Poly.ReducedWidthAlg

/-!
# B5.1, the linear form `ℓ = Σ_v w^{j_v} x_v`

reducedwidth.md l.93–97: "The displayed linear form is prime in the Laurent polynomial ring with the
`x` variables adjoined, since a coefficient is a unit. Its window contains the lifts `k_v + d[b_v,e_v]`
of `dX`" — so its width exceeds `1 - 2a` under the hypothesis that `dX` fits no closed arc of length
`1 - 2a`.

* `weight_wt` — the weight of `w^r x^β` is `r + d Σ β_v c_v`;
* `irreducible_linForm` — `ℓ` is irreducible when some `j_{v₁} = 0` (the unit coefficient);
* `width_linForm_gt` — the width bound.
-/

open MvPolynomial Finsupp

namespace CirclePlan.Poly.ReducedWidth

open Window

variable {k V : Type*} [Field k] [Fintype V] [DecidableEq V]

/-- the weight `(1, d·c)` on the variables `(w, x)` -/
def wt (d : ℕ) (c : V → ℝ) : Option V → ℝ := fun o => o.elim 1 fun v => d * c v

theorem weight_wt (d : ℕ) (c : V → ℝ) (s : Option V →₀ ℕ) :
    weight (wt d c) s = (s none : ℝ) + d * ∑ v, (s (some v) : ℝ) * c v := by
  rw [weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fintype.sum_option]
  simp only [wt, Option.elim, nsmul_eq_mul, mul_one, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

theorem wt_mono (d : ℕ) {b e : V → ℝ} (hbe : ∀ v, b v ≤ e v) (o : Option V) :
    wt d b o ≤ wt d e o := by
  rcases o with _ | v
  · simp [wt]
  · simp only [wt, Option.elim]
    exact mul_le_mul_of_nonneg_left (hbe v) (Nat.cast_nonneg d)

/-- `ℓ = Σ_v w^{j_v} x_v` -/
noncomputable def linForm (j : V → ℕ) : MvPolynomial (Option V) k :=
  ∑ v, X none ^ j v * X (some v)

/-- exponent of the term `w^{j_v} x_v` -/
noncomputable def lexp (j : V → ℕ) (v : V) : Option V →₀ ℕ := single none (j v) + single (some v) 1

theorem linForm_eq (j : V → ℕ) : linForm (k := k) j = ∑ v, monomial (lexp j v) 1 := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [lexp, X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]

theorem lexp_some (j : V → ℕ) (v w : V) : lexp j v (some w) = if v = w then 1 else 0 := by
  simp [lexp, single_apply, eq_comm]

theorem lexp_injective (j : V → ℕ) : Function.Injective (lexp j) := by
  intro v w h
  have := congrArg (fun s => s (some v)) h
  simp only [lexp_some, ite_true] at this
  split_ifs at this with hh
  exact hh.symm

theorem coeff_linForm_lexp (j : V → ℕ) (w : V) : (linForm (k := k) j).coeff (lexp j w) = 1 := by
  rw [linForm_eq, coeff_sum]
  simp [coeff_monomial, (lexp_injective j).eq_iff]

theorem lexp_mem_support (j : V → ℕ) (w : V) : lexp j w ∈ (linForm (k := k) j).support := by
  rw [MvPolynomial.mem_support_iff, coeff_linForm_lexp]; exact one_ne_zero

theorem mem_support_linForm {j : V → ℕ} {s : Option V →₀ ℕ}
    (hs : s ∈ (linForm (k := k) j).support) : ∃ v, s = lexp j v := by
  classical
  rw [linForm_eq] at hs
  obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.mp (support_sum hs)
  rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hv
  exact ⟨v, hv⟩

theorem linForm_ne_zero [Nonempty V] (j : V → ℕ) : linForm (k := k) j ≠ 0 := by
  intro h
  have := lexp_mem_support (k := k) j (Classical.arbitrary V)
  rw [h, MvPolynomial.support_zero] at this
  simp at this

theorem topWeight_congr {σ : Type*} {w : σ → ℝ} {f g : MvPolynomial σ k} (h : f = g) (hf : f ≠ 0)
    (hg : g ≠ 0) : topWeight w f hf = topWeight w g hg := by
  subst h; rfl

/-- the `x`-degree as a real weight -/
def xw : Option V → ℝ := fun o => (xWeight o : ℝ)

theorem weight_xw (s : Option V →₀ ℕ) : weight xw s = ((weight xWeight s : ℕ) : ℝ) := by
  simp only [weight_apply, Finsupp.sum, xw, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    smul_eq_mul]

theorem weight_xw_lexp (j : V → ℕ) (v : V) : weight xw (lexp j v) = 1 := by
  rw [lexp, map_add, weight_single, weight_single]
  simp [xw, xWeight]

theorem irreducible_linForm [Nonempty V] (j : V → ℕ) (v₁ : V) (hv₁ : j v₁ = 0) :
    Irreducible (linForm (k := k) j) := by
  classical
  set ℓ := linForm (k := k) j
  have hℓ : ℓ ≠ 0 := linForm_ne_zero j
  have htop : topWeight xw ℓ hℓ = 1 := by
    obtain ⟨s, hs, hst⟩ := exists_topWeight xw hℓ
    obtain ⟨v, rfl⟩ := mem_support_linForm hs
    rw [← hst, weight_xw_lexp]
  have hnat : ∀ (P : MvPolynomial (Option V) k) (hP : P ≠ 0),
      ∃ n : ℕ, topWeight xw P hP = n := by
    intro P hP
    obtain ⟨s, -, hst⟩ := exists_topWeight xw hP
    exact ⟨_, hst.symm.trans (weight_xw s)⟩
  -- a factor of `x`-degree zero is fixed by `x_{v₁} ↦ 1`, `x_v ↦ 0`
  set ρ : MvPolynomial (Option V) k →ₐ[k] MvPolynomial (Option V) k :=
    aeval fun o => o.elim (X none) fun v => if v = v₁ then 1 else 0
  have hρℓ : ρ ℓ = 1 := by
    simp only [ℓ, linForm, map_sum, map_mul, map_pow, ρ, aeval_X, Option.elim, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hv₁, pow_zero]
  have hfix : ∀ P : MvPolynomial (Option V) k, (∀ s ∈ P.support, weight xWeight s = 0) →
      ρ P = P := by
    intro P hP
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs0 : s = single none (s none) := by
      ext o
      rcases o with _ | v
      · simp
      · have := le_weight xWeight (s := some v) (by simp [xWeight]) s
        rw [hP s hs] at this
        simp only [single_apply, reduceCtorEq, if_false]
        omega
    rw [hs0, ← C_mul_X_pow_eq_monomial]
    simp [ρ]
  have hdeg0 : ∀ (P : MvPolynomial (Option V) k) (hP : P ≠ 0), topWeight xw P hP = 0 →
      ∀ s ∈ P.support, weight xWeight s = 0 := by
    intro P hP h0 s hs
    have := weight_le_topWeight xw hP hs
    rw [h0, weight_xw] at this
    exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
  refine ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
  · obtain ⟨u, hu1⟩ := hu.exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu1
    have h1 := topWeight_mul xw hℓ hu0
    obtain ⟨n, hn⟩ := hnat u hu0
    have h2 : topWeight xw (ℓ * u) (mul_ne_zero hℓ hu0) = 0 := by
      obtain ⟨s, hs, hst⟩ := exists_topWeight xw (mul_ne_zero hℓ hu0)
      rw [hu1] at hs
      rw [← hst]
      rw [support_one, Finset.mem_singleton] at hs
      rw [hs]; simp
    rw [h1, htop, hn] at h2
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · have hP : P ≠ 0 := by rintro rfl; rw [zero_mul] at hPQ; exact hℓ hPQ
    have hQ : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hPQ; exact hℓ hPQ
    have h1 := topWeight_mul xw hP hQ
    rw [topWeight_congr hPQ.symm _ hℓ, htop] at h1
    obtain ⟨n₁, hn₁⟩ := hnat P hP
    obtain ⟨n₂, hn₂⟩ := hnat Q hQ
    rw [hn₁, hn₂] at h1
    have h12 : n₁ + n₂ = 1 := by exact_mod_cast h1.symm
    have hρPQ : ρ P * ρ Q = 1 := by rw [← map_mul, ← hPQ, hρℓ]
    rcases Nat.eq_zero_or_pos n₁ with h | h
    · left
      rw [hfix P (hdeg0 P hP (by rw [hn₁, h]; simp))] at hρPQ
      exact isUnit_iff_exists_inv.mpr ⟨_, hρPQ⟩
    · right
      have : n₂ = 0 := by omega
      rw [hfix Q (hdeg0 Q hQ (by rw [hn₂, this]; simp))] at hρPQ
      exact isUnit_iff_exists_inv'.mpr ⟨_, hρPQ⟩

/-- **Width of the linear form.** If `dX` fits no closed arc of length `1 - 2a` (in terms of lifts),
then the window of `ℓ = Σ w^{j_v} x_v` is longer than `1 - 2a`. -/
theorem width_linForm_gt [Nonempty V] (d : ℕ) (b e : V → ℝ) (a : ℝ)
    (hfit : ∀ (t : ℝ) (κ : V → ℤ), ∃ v, ¬ (t ≤ κ v + d * b v ∧ κ v + d * e v ≤ t + (1 - 2 * a)))
    (j : V → ℕ) :
    1 - 2 * a < topWeight (wt d e) (linForm (k := k) j) (linForm_ne_zero j) -
      lowW (wt d b) (linForm (k := k) j) (linForm_ne_zero j) := by
  set ℓ := linForm (k := k) j
  have hwin := inWin_self (lo := wt d b) (hi := wt d e) (linForm_ne_zero (k := k) j)
  have hw : ∀ (c : V → ℝ) v, weight (wt d c) (lexp j v) = j v + d * c v := by
    intro c v
    rw [weight_wt]
    simp only [lexp, Finsupp.add_apply, single_apply, reduceCtorEq, if_false, if_true,
      zero_add, add_zero, Option.some.injEq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

    simp [Finset.sum_ite_eq', ite_mul]
  obtain ⟨v, hv⟩ := hfit (lowW (wt d b) ℓ (linForm_ne_zero j)) (fun v => (j v : ℤ))
  have h1 := hwin _ (lexp_mem_support (k := k) j v)
  rw [hw, hw] at h1
  push_cast at hv
  by_contra hcon
  exact hv ⟨h1.1, by linarith [h1.2]⟩

end CirclePlan.Poly.ReducedWidth
