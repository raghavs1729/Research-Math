import P.Curve.Library

/-!
# L2: the vanishing ideal of a holomorphic image of a connected open set is prime

mathlib proves analyticity of holomorphic maps only in one variable. `eqOn_zero_ball` is the identity theorem
on a ball in `ℂᵏ` along complex lines (one-variable identity theorem on the convex set `ℓ⁻¹(ball)`),
`eqOn_zero_of_preconnected` the identity theorem on a connected open set, and `vanishingIdealPrime : VanishingIdealPrime`
follows: if `pq` vanishes on `φ(U)` and `p(φ(u)) ≠ 0`, then `q ∘ φ` vanishes near `u`, hence on `U`.
-/

open MvPolynomial Filter Topology

namespace CirclePlan.Curve

variable {k : ℕ}

/-- identity theorem on a ball, along complex lines -/
theorem eqOn_zero_ball {h : (Fin k → ℂ) → ℂ} {c : Fin k → ℂ} {R : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball c R)) {q : Fin k → ℂ} (hq : q ∈ Metric.ball c R)
    (hq0 : h =ᶠ[𝓝 q] 0) : ∀ r ∈ Metric.ball c R, h r = 0 := by
  intro r hr
  let ℓ : ℂ → (Fin k → ℂ) := fun t => q + t • (r - q)
  have hℓd : Differentiable ℂ ℓ := (differentiable_const _).add (differentiable_id.smul_const _)
  have hℓ : Continuous ℓ := hℓd.continuous
  set S := ℓ ⁻¹' Metric.ball c R with hS
  have hSo : IsOpen S := Metric.isOpen_ball.preimage hℓ
  have haff : ∀ (t₁ t₂ : ℂ) (a b : ℝ), a + b = 1 → ℓ (a • t₁ + b • t₂) = a • ℓ t₁ + b • ℓ t₂ := by
    intro t₁ t₂ a b hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    ext i
    simp only [ℓ, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Pi.sub_apply]
    linear_combination (-(q i)) * hab'
  have hSc : Convex ℝ S := by
    intro t₁ h₁ t₂ h₂ a b ha hb hab
    show ℓ (a • t₁ + b • t₂) ∈ Metric.ball c R
    rw [haff t₁ t₂ a b hab]
    exact convex_ball c R h₁ h₂ ha hb hab
  have h0 : (0 : ℂ) ∈ S := by rw [hS, Set.mem_preimage]; simpa [ℓ] using hq
  have h1 : (1 : ℂ) ∈ S := by rw [hS, Set.mem_preimage]; simpa [ℓ] using hr
  have hg : DifferentiableOn ℂ (h ∘ ℓ) S := hh.comp hℓd.differentiableOn (fun t ht => ht)
  have hg0 : (h ∘ ℓ) =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto ℓ (𝓝 0) (𝓝 q) := by
      have := hℓ.tendsto 0; simpa [ℓ] using this
    exact hq0.comp_tendsto ht
  have := (hg.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0 hg0 h1
  simpa [ℓ] using this

/-- identity theorem for holomorphic functions on a connected open set of `ℂᵏ` -/
theorem eqOn_zero_of_preconnected {h : (Fin k → ℂ) → ℂ} {U : Set (Fin k → ℂ)} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hh : DifferentiableOn ℂ h U) {q : Fin k → ℂ} (hq : q ∈ U)
    (hq0 : h =ᶠ[𝓝 q] 0) : ∀ u ∈ U, h u = 0 := by
  set Z := {u | h =ᶠ[𝓝 u] 0}
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hsub : U ⊆ Z := hUc.subset_of_closure_inter_subset hZo ⟨q, hq, hq0⟩ (by
    rintro u ⟨huc, huU⟩
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU u huU
    obtain ⟨q', hq'Z, hq'd⟩ := Metric.mem_closure_iff.mp huc R hR
    have hq'B : q' ∈ Metric.ball u R := by rw [Metric.mem_ball, dist_comm]; exact hq'd
    have hzero := eqOn_zero_ball (hh.mono hball) hq'B hq'Z
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds u hR) fun r hr => hzero r hr)
  intro u hu
  exact (hsub hu).self_of_nhds

/-- **L2** -/
theorem vanishingIdealPrime : VanishingIdealPrime := by
  intro k σ _ U φ hU hUc hne hφ
  have hcoord : ∀ i, DifferentiableOn ℂ (fun u => φ u i) U := differentiableOn_pi.mp hφ
  have hpoly : ∀ p : MvPolynomial σ ℂ, DifferentiableOn ℂ (fun u => aeval (φ u) p) U := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp only [aeval_C]; exact differentiableOn_const _
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hcoord i)
  have hmem : ∀ p, p ∈ vanishingIdeal ℂ (φ '' U) ↔ ∀ u ∈ U, aeval (φ u) p = 0 := by
    intro p
    constructor
    · intro hp u hu; exact hp _ ⟨u, hu, rfl⟩
    · rintro hp _ ⟨u, hu, rfl⟩; exact hp u hu
  refine Ideal.isPrime_iff.mpr ⟨fun htop => ?_, fun {p q} hpq => ?_⟩
  · obtain ⟨u, hu⟩ := hne
    have := (hmem 1).mp (htop ▸ Submodule.mem_top) u hu
    simp at this
  · rw [hmem] at hpq
    by_contra hcon
    rw [not_or, hmem, hmem] at hcon
    push Not at hcon
    obtain ⟨⟨u, hu, hpu⟩, ⟨w, hw, hqw⟩⟩ := hcon
    have hcont : ContinuousAt (fun x => aeval (φ x) p) u :=
      (hpoly p).continuousOn.continuousAt (hU.mem_nhds hu)
    have hev : ∀ᶠ x in 𝓝 u, aeval (φ x) p ≠ 0 := hcont.eventually_ne hpu
    have hq0 : (fun x => aeval (φ x) q) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hev, hU.mem_nhds hu] with x hx hxU
      have := hpq x hxU
      rw [map_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hx
    exact hqw (eqOn_zero_of_preconnected hU hUc (hpoly q) hu hq0 w hw)

end CirclePlan.Curve
