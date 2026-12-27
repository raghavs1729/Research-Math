import P.Poly.LPDuality

/-!
# M11: finite LP duality in the forms used by the circle reduction and by the bridge

The core (conic Carathéodory, closedness of finitely generated cones, Farkas for a family of vectors,
the first-order condition `CirclePlan.Poly.lp_first_order` used by B1.8) is `P/Poly/LPDuality.lean`
, imported unchanged. Added here, for vectors `κ → ℝ` with `κ` any finite type:
* `farkas_alt` — the Farkas alternative (bridge B7, 6.3: "separation + LP duality ⇒ weights");
* `farkas_ineq` — infeasibility of `a_t · x ≤ b_t` ⇔ an infeasibility certificate exists;
* `certificate_sound` — the certificate direction over any ordered field (for checkers with
  coefficients in `ℚ`, bridge PAIR3);
* `dual_feasible_of_bounded`, `weak_duality`, `lp_duality_of_max` — duality of optimal values.
-/

open Matrix

noncomputable section

namespace Duality

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma sum_smul_dotProduct {R : Type*} [CommSemiring R] (lam : ι → R) (a : ι → κ → R) (y : κ → R) :
    (∑ t, lam t • a t) ⬝ᵥ y = ∑ t, lam t * (a t ⬝ᵥ y) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **Farkas alternative.** `c` is a nonnegative combination of the `a_t` iff no `y` has
`a_t · y ≤ 0` for all `t` and `c · y > 0`. -/
theorem farkas_alt (a : ι → κ → ℝ) (c : κ → ℝ) :
    (∃ lam : ι → ℝ, (∀ t, 0 ≤ lam t) ∧ c = ∑ t, lam t • a t) ↔
      ¬ ∃ y : κ → ℝ, (∀ t, a t ⬝ᵥ y ≤ 0) ∧ 0 < c ⬝ᵥ y := by
  constructor
  · rintro ⟨lam, hlam, rfl⟩ ⟨y, hy, hcy⟩
    rw [sum_smul_dotProduct] at hcy
    have : ∑ t, lam t * (a t ⬝ᵥ y) ≤ 0 :=
      Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (hlam t) (hy t)
    linarith
  · intro hno
    by_contra hc
    obtain ⟨f, hf, hfc⟩ := CirclePlan.Poly.Cone.farkas a (w := c)
      (by rintro ⟨lam, hlam, h⟩; exact hc ⟨lam, hlam, h⟩)
    set d : κ → ℝ := fun i => -f (fun j => if i = j then 1 else 0)
    have hfd : ∀ u : κ → ℝ, u ⬝ᵥ d = -f u := by
      intro u
      conv_rhs => rw [pi_eq_sum_univ u]
      simp [d, dotProduct, map_sum, Finset.sum_neg_distrib, mul_comm]
    exact hno ⟨d, fun t => by rw [hfd]; linarith [hf t], by rw [hfd]; linarith⟩

/-- **Certificates of infeasibility are sound**, over any ordered field. -/
theorem certificate_sound {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (a : ι → κ → 𝕜) (b : ι → 𝕜) (lam : ι → 𝕜) (hlam : ∀ t, 0 ≤ lam t)
    (hsum : ∑ t, lam t • a t = 0) (hneg : ∑ t, lam t * b t < 0) :
    ¬ ∃ x : κ → 𝕜, ∀ t, a t ⬝ᵥ x ≤ b t := by
  rintro ⟨x, hx⟩
  have h1 : (∑ t, lam t • a t) ⬝ᵥ x = 0 := by rw [hsum, zero_dotProduct]
  rw [sum_smul_dotProduct] at h1
  have : ∑ t, lam t * (a t ⬝ᵥ x) ≤ ∑ t, lam t * b t :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hx t) (hlam t)
  linarith

/-- **Farkas for inequality systems.** -/
theorem farkas_ineq (a : ι → κ → ℝ) (b : ι → ℝ) :
    (¬ ∃ x : κ → ℝ, ∀ t, a t ⬝ᵥ x ≤ b t) ↔
      ∃ lam : ι → ℝ, (∀ t, 0 ≤ lam t) ∧ ∑ t, lam t • a t = 0 ∧ ∑ t, lam t * b t < 0 := by
  constructor
  · intro hinf
    set r : Option ι → Option κ → ℝ := fun o k =>
      match o, k with
      | none, none => 1
      | none, some _ => 0
      | some t, none => b t
      | some t, some j => a t j
    set c : Option κ → ℝ := fun k => match k with
      | none => -1
      | some _ => 0
    by_cases h : ∃ lam : Option ι → ℝ, (∀ o, 0 ≤ lam o) ∧ c = ∑ o, lam o • r o
    · obtain ⟨lam, hlam, hc⟩ := h
      refine ⟨fun t => lam (some t), fun t => hlam _, ?_, ?_⟩
      · funext j
        have := congrFun hc (some j)
        simp only [c, r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option,
          mul_zero, zero_add] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact this.symm
      · have := congrFun hc none
        simp only [c, r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option,
          mul_one] at this
        linarith [hlam none]
    · obtain ⟨y, hy, hcy⟩ := not_not.mp ((not_congr (farkas_alt r c)).mp h)
      have hs : y none < 0 := by
        simp only [c, dotProduct, Fintype.sum_option, zero_mul, Finset.sum_const_zero,
          add_zero] at hcy
        linarith
      exfalso
      apply hinf
      refine ⟨fun j => y (some j) / (-y none), fun t => ?_⟩
      have := hy (some t)
      simp only [r, dotProduct, Fintype.sum_option] at this
      have hs' : 0 < -y none := by linarith
      simp only [dotProduct, mul_div_assoc', ← Finset.sum_div]
      rw [div_le_iff₀ hs']
      linarith
  · rintro ⟨lam, hlam, hsum, hneg⟩
    exact certificate_sound a b lam hlam hsum hneg

/-- weak duality -/
theorem weak_duality (a : ι → κ → ℝ) (b : ι → ℝ) (c x : κ → ℝ) (hx : ∀ t, a t ⬝ᵥ x ≤ b t)
    (lam : ι → ℝ) (hlam : ∀ t, 0 ≤ lam t) (hc : c = ∑ t, lam t • a t) :
    c ⬝ᵥ x ≤ ∑ t, lam t * b t := by
  rw [hc, sum_smul_dotProduct]
  exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hx t) (hlam t)

/-- a bounded feasible linear program has a feasible dual -/
theorem dual_feasible_of_bounded (a : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ)
    (hfeas : ∃ x : κ → ℝ, ∀ t, a t ⬝ᵥ x ≤ b t)
    (hbdd : ∃ M : ℝ, ∀ x : κ → ℝ, (∀ t, a t ⬝ᵥ x ≤ b t) → c ⬝ᵥ x ≤ M) :
    ∃ lam : ι → ℝ, (∀ t, 0 ≤ lam t) ∧ c = ∑ t, lam t • a t := by
  by_contra hno
  obtain ⟨y, hy, hcy⟩ := not_not.mp ((not_congr (farkas_alt a c)).mp hno)
  obtain ⟨x, hx⟩ := hfeas
  obtain ⟨M, hM⟩ := hbdd
  have hxM := hM x hx
  set s := (M + 1 - c ⬝ᵥ x) / (c ⬝ᵥ y)
  have hs : 0 ≤ s := div_nonneg (by linarith) hcy.le
  have hfe : ∀ t, a t ⬝ᵥ (x + s • y) ≤ b t := fun t => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith [hx t, hy t]
  have := hM _ hfe
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcy.ne'] at this
  linarith

/-- **strong duality at a maximizer**, with complementary slackness -/
theorem lp_duality_of_max {n : ℕ} (a : ι → Fin n → ℝ) (b : ι → ℝ) (c x : Fin n → ℝ)
    (hx : ∀ t, a t ⬝ᵥ x ≤ b t) (hmax : ∀ y, (∀ t, a t ⬝ᵥ y ≤ b t) → c ⬝ᵥ y ≤ c ⬝ᵥ x) :
    ∃ lam : ι → ℝ, (∀ t, 0 ≤ lam t) ∧ (∀ t, a t ⬝ᵥ x < b t → lam t = 0) ∧
      c = ∑ t, lam t • a t ∧ c ⬝ᵥ x = ∑ t, lam t * b t := by
  obtain ⟨lam, hlam, hslack, hc⟩ := CirclePlan.Poly.lp_first_order a b c x hx hmax
  refine ⟨lam, hlam, hslack, hc, ?_⟩
  rw [hc, sum_smul_dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases (hx t).lt_or_eq with h | h
  · rw [hslack t h, zero_mul, zero_mul]
  · rw [h]

end Duality
