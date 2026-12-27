import P.S45.TanGraphStmt
import P.S45.GspSat
import P.S45.PadicExist

/-!
# S45/TanGraphBridge — from the valuation-defined `Tangent` to a pointwise bound

The source (w2-a7.tex l.538–541): "At the generic point of each component the local ring is a discrete valuation
ring, the saturated lattice of `G` is free with a basis whose reduction spans its reduction, and the holomorphic
section `h_j` of `G` is a combination of that basis with coefficients regular there. By tangency
`d_xΠ(h_j) = Σ_i d_iΠ(P_ih_j)` vanishes on `{Π = 0}` near such points".

Formalized here without analysis (`tangent_bridge`). With `v` an extension of the `D`-adic order and the saturated
rational basis of `G` (`gsp_sat_basis`), cleared to polynomial vectors `P_k` (common denominator prime to `D`):
* tangency gives `D ∣ Σ_a ∂_aD · P_{k,a}` (`dvd_of_val`);
* the maximal minor `μ = det (P_{k, J j})` is prime to `D` (unit minor);
* Cramer: every rational section `p/q` of `G` satisfies the polynomial identity `μ p = Σ_k (adj N · p_J)_k P_k`
  (`cramer_id`); its pointwise form `SG x w` is a closed condition on `(x, w)`;
* near a point with `μ(x₀) ≠ 0`, every `w` with `SG x w` satisfies `|dD_x(w)| ≤ M ‖w‖ |D(x)|`.
-/

open MvPolynomial Filter Topology Matrix

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Kz" => Kzx m₁ m₂ m₃

section Val

variable {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {v : Valuation (Kbar m₁ m₂ m₃) Γq}

theorem expNeg_le_iff (a b : ℚ) : expNeg a ≤ expNeg b ↔ b ≤ a := by
  rw [expNeg, expNeg, WithZero.coe_le_coe, Multiplicative.ofAdd_le, neg_le_neg_iff]

/-- an element of `ℂ(z,x)` regular at `v` has a representation with denominator prime to `D` -/
theorem exists_reg_rep (hD : Irreducible D) (hv : IsPadicExt D v) (y : Kz)
    (hy : v (algebraMap Kz 𝕂 y) ≤ 1) :
    ∃ n d : Rx, ¬ D ∣ d ∧ algebraMap Rx Kz n = y * algebraMap Rx Kz d := by
  by_cases hy0 : y = 0
  · refine ⟨0, 1, fun h => hD.1 (isUnit_of_dvd_one h), by simp [hy0]⟩
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := Rx) y
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hP0 : P ≠ 0 := by rintro rfl; simp at hy0
  obtain ⟨i, P', hP', rfl⟩ := WfDvdMonoid.max_power_factor hP0 hD
  obtain ⟨j, Q', hQ', rfl⟩ := WfDvdMonoid.max_power_factor hQ0 hD
  have hP'0 : P' ≠ 0 := by rintro rfl; simp at hP0
  have hQ'0 : Q' ≠ 0 := by rintro rfl; simp at hQ0
  have hval : v (algebraMap Kz 𝕂 (algebraMap Rx Kz (D ^ i * P') / algebraMap Rx Kz (D ^ j * Q'))) =
      expNeg ((i : ℚ) - j) := by
    rw [map_div₀, map_div₀]
    change v (polyBar _) / v (polyBar _) = _
    rw [hv P' i hP'0 hP', hv Q' j hQ'0 hQ', expNeg_sub']
  rw [hval, ← expNeg_zero', expNeg_le_iff] at hy
  have hij : j ≤ i := by exact_mod_cast (show (j : ℚ) ≤ i by linarith)
  have hD0 : D ≠ 0 := hD.ne_zero
  refine ⟨D ^ (i - j) * P', Q', hQ', ?_⟩
  have hK : (algebraMap Rx Kz (D ^ j)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Rx Kz)).2 (pow_ne_zero _ hD0)
  have hKQ : (algebraMap Rx Kz Q') ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Rx Kz)).2 hQ'0
  rw [map_mul, map_mul, map_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hK hKQ)]
  have : D ^ i = D ^ (i - j) * D ^ j := by rw [← pow_add, Nat.sub_add_cancel hij]
  rw [this, map_mul]; ring

/-- a polynomial with `v ≤ expNeg 1` is divisible by `D` -/
theorem dvd_of_val (hv : IsPadicExt D v) {f : Rx} (hf : v (polyBar f) ≤ expNeg 1) : D ∣ f := by
  by_contra h
  have hf0 : f ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  rw [v_polyBar_eq_one hv hf0 h] at hf
  exact absurd (lt_of_le_of_lt hf expNeg_one_lt_one) (lt_irrefl _)

/-- a multiple of `D` has `v ≤ expNeg 1` -/
theorem val_le_of_dvd (hD : Irreducible D) (hv : IsPadicExt D v) {f : Rx} (hf : D ∣ f) :
    v (polyBar f) ≤ expNeg 1 := by
  obtain ⟨r, rfl⟩ := hf
  by_cases hr : r = 0
  · subst hr; simp [polyBar]
  obtain ⟨i, r', hr', rfl⟩ := WfDvdMonoid.max_power_factor hr hD
  have hr'0 : r' ≠ 0 := by rintro rfl; simp at hr
  rw [← mul_assoc, ← pow_succ', hv r' (i + 1) hr'0 hr', expNeg_le_iff]
  push_cast; linarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)]

end Val

section Bridge

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}

/-- the pointwise Cramer condition: `μ(x) w = Σ_k (adj N(x) · w_J)_k P_k(x)` -/
def SG {m : ℕ} (P : Fin m → Idx m₁ m₂ m₃ → Rx) (J : Fin m → Idx m₁ m₂ m₃) (x : ZX m₁ m₂ m₃ → ℂ)
    (w : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ a, (of fun j k => eval x (P k (J j))).det * w a =
    ∑ k, (adjugate (of fun j k => eval x (P k (J j))) *ᵥ fun j => w (J j)) k * eval x (P k a)

theorem isClosed_SG {m : ℕ} (P : Fin m → Idx m₁ m₂ m₃ → Rx) (J : Fin m → Idx m₁ m₂ m₃) :
    IsClosed {p : (ZX m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) | SG P J p.1 p.2} := by
  have hM : Continuous fun p : (ZX m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) =>
      (of fun j k => eval p.1 (P k (J j)) : Matrix (Fin m) (Fin m) ℂ) :=
    continuous_pi fun j => continuous_pi fun k => (MvPolynomial.continuous_eval _).comp continuous_fst
  have hw : Continuous fun p : (ZX m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => fun j => p.2 (J j) :=
    continuous_pi fun j => (continuous_apply (J j)).comp continuous_snd
  simp only [SG, Set.setOf_forall]
  refine isClosed_iInter fun a => isClosed_eq ?_ ?_
  · exact hM.matrix_det.mul ((continuous_apply a).comp continuous_snd)
  · refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_apply k).comp (hM.matrix_adjugate.matrix_mulVec hw)).mul
      ((MvPolynomial.continuous_eval _).comp continuous_fst)

/-- **the bridge** (w2-a7.tex l.538–541) -/
theorem tangent_bridge (hcl : GalClosed ED Δ) {D : Rx} (hD : Irreducible D)
    (hDx : ∃ a, some a ∈ D.vars) (htan : Tangent ED Δ D) :
    ∃ (S : (ZX m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) → Prop) (E : Rx), ¬ D ∣ E ∧
      IsClosed {p : (ZX m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) | S p.1 p.2} ∧
      (∀ x, ∀ w ∈ Gpt ED Δ x, S x w) ∧
      ∀ x₀, eval x₀ E ≠ 0 → ∃ M δ : ℝ, 0 < δ ∧ ∀ x, dist x x₀ < δ → ∀ w, S x w →
        ‖∑ a, w a * eval x (pderiv (some a) D)‖ ≤ M * ‖w‖ * ‖eval x D‖ := by
  classical
  obtain ⟨v, hv⟩ := exists_padicExt_D hD hDx
  obtain ⟨m, hs, J, hG, hreg, hdet⟩ := gsp_sat_basis hcl v
  have hprime : Prime D := hD.prime
  -- common denominator prime to `D`
  have hrep : ∀ ka : Fin m × Idx m₁ m₂ m₃, ∃ nd : Rx × Rx, ¬ D ∣ nd.2 ∧
      algebraMap Rx Kz nd.1 = hs ka.1 ka.2 * algebraMap Rx Kz nd.2 := fun ka => by
    obtain ⟨n, d, h1, h2⟩ := exists_reg_rep hD hv (hs ka.1 ka.2) (hreg ka.1 ka.2)
    exact ⟨(n, d), h1, h2⟩
  choose nd hnd1 hnd2 using hrep
  set q₀ : Rx := ∏ ka, (nd ka).2 with hq₀
  have hq₀D : ¬ D ∣ q₀ := by
    rw [hq₀]; intro h
    obtain ⟨ka, -, hka⟩ := (Prime.dvd_finsetProd_iff hprime _).1 h
    exact hnd1 ka hka
  have hq₀0 : q₀ ≠ 0 := fun h => hq₀D (h ▸ dvd_zero _)
  set P : Fin m → Idx m₁ m₂ m₃ → Rx := fun k a =>
    (nd (k, a)).1 * ∏ ka ∈ Finset.univ.erase (k, a), (nd ka).2 with hP
  have hPq : ∀ k a, algebraMap Rx Kz (P k a) = hs k a * algebraMap Rx Kz q₀ := by
    intro k a
    simp only [hP, hq₀, map_mul, map_prod, hnd2]
    rw [← Finset.mul_prod_erase Finset.univ (fun ka => algebraMap Rx Kz (nd ka).2)
      (Finset.mem_univ (k, a))]
    ring
  have hPbar : ∀ k, toBar (fun a => algebraMap Rx Kz (P k a)) = polyBar q₀ • toBar (hs k) := by
    intro k; funext a
    simp only [toBar, hPq, map_mul, Pi.smul_apply, smul_eq_mul, polyBar]; ring
  have hq₀bar : polyBar q₀ ≠ 0 := by
    intro h; exact hq₀0 (polyBar_injective (h.trans (by simp [polyBar])))
  have hPmem : ∀ k, toBar (fun a => algebraMap Rx Kz (P k a)) ∈ Gsp ED Δ := by
    intro k; rw [hPbar, hG]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hspan : ∀ g ∈ Gsp ED Δ, ∃ c : Fin m → 𝕂,
      g = ∑ k, c k • toBar (fun a => algebraMap Rx Kz (P k a)) := by
    intro g hg
    rw [hG] at hg
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).1 hg
    refine ⟨fun k => c k / polyBar q₀, Finset.sum_congr rfl fun k _ => ?_⟩
    rw [hPbar, smul_smul, div_mul_cancel₀ _ hq₀bar]
  -- tangency on the polynomial basis
  have htanP : ∀ k, ∃ u : Rx, ∑ a, pderiv (some a) D * P k a = D * u := by
    intro k
    refine dvd_of_val hv ?_
    have hsum : polyBar (∑ a, pderiv (some a) D * P k a) =
        ∑ i : Fin 3, dListApply D i (toBar fun a => algebraMap Rx Kz (P k a)) := by
      simp only [dListApply, toBar]
      rw [Finset.sum_fiberwise Finset.univ listOf
        (fun a => polyBar (pderiv (some a) D) * algebraMap Kz 𝕂 (algebraMap Rx Kz (P k a)))]
      simp [polyBar, map_sum, map_mul]
    rw [hsum]
    refine Valuation.map_sum_le _ fun i _ => htan v hv i _ (hPmem k) fun a => ?_
    exact v_polyBar_le_one hD hv (P k a)
  choose u hu using htanP
  -- the minor
  set N : Matrix (Fin m) (Fin m) Rx := of fun j k => P k (J j) with hN
  set μ : Rx := N.det with hμ
  have hNbar : N.map polyBar = polyBar q₀ • (of fun j k => toBar (hs k) (J j)) := by
    ext j k
    simp only [hN, map_apply, of_apply, Pi.smul_apply, smul_eq_mul]
    have := congrFun (hPbar k) (J j)
    simpa [toBar, polyBar] using this
  have hμD : ¬ D ∣ μ := by
    intro h
    have h1 := val_le_of_dvd hD hv h
    have hpb : polyBar μ = (N.map polyBar).det := by
      rw [hμ]; exact RingHom.map_det (algebraMap Kz 𝕂 |>.comp (algebraMap Rx Kz)) N
    rw [hpb, hNbar, det_smul, map_mul, hdet, mul_one, map_pow,
      v_polyBar_eq_one hv hq₀0 hq₀D, one_pow] at h1
    exact absurd (lt_of_le_of_lt h1 expNeg_one_lt_one) (lt_irrefl _)
  refine ⟨SG P J, μ, hμD, isClosed_SG P J, ?_, ?_⟩
  · -- rational sections satisfy the Cramer condition
    rintro x w ⟨p, q, hq, hmem, rfl⟩
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have hqbar : polyBar q ≠ 0 := by
      intro h; exact hq0 (polyBar_injective (h.trans (by simp [polyBar])))
    have hg' : toBar (fun a => algebraMap Rx Kz (p a)) ∈ Gsp ED Δ := by
      have : toBar (fun a => algebraMap Rx Kz (p a)) =
          polyBar q • toBar (fun a => algebraMap Rx Kz (p a) / algebraMap Rx Kz q) := by
        funext a
        have hK : algebraMap Rx Kz q ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Rx Kz)).2 hq0
        simp only [toBar, Pi.smul_apply, smul_eq_mul, polyBar, map_div₀]
        rw [mul_div_cancel₀]
        exact (map_ne_zero_iff _ (algebraMap Kz 𝕂).injective).2 hK
      rw [this]; exact Submodule.smul_mem _ _ hmem
    obtain ⟨c, hc⟩ := hspan _ hg'
    -- the polynomial identity
    have hid : ∀ a, μ * p a = ∑ k, (adjugate N *ᵥ fun j => p (J j)) k * P k a := by
      intro a
      apply polyBar_injective
      set φ : Rx →+* 𝕂 := (algebraMap Kz 𝕂).comp (algebraMap Rx Kz) with hφ
      have hφe : ∀ r, φ r = polyBar r := fun r => rfl
      have hrow : (fun j => φ (p (J j))) = N.map φ *ᵥ c := by
        funext j
        have := congrFun hc (J j)
        simp only [toBar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        simp only [mulVec, dotProduct, map_apply, hN, of_apply]
        rw [show φ (p (J j)) = algebraMap Kz 𝕂 (algebraMap Rx Kz (p (J j))) from rfl, this]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hcr : (adjugate (N.map φ) *ᵥ fun j => φ (p (J j))) = (N.map φ).det • c := by
        rw [hrow, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
      have hmapv : (adjugate (N.map φ) *ᵥ fun j => φ (p (J j))) =
          fun k => φ ((adjugate N *ᵥ fun j => p (J j)) k) := by
        funext k
        rw [RingHom.map_mulVec, show (adjugate N).map φ = adjugate (N.map φ) from
          RingHom.map_adjugate φ N]
        rfl
      rw [← hφe, ← hφe, map_mul, map_sum]
      simp only [map_mul]
      have hdetφ : φ μ = (N.map φ).det := by rw [hμ]; exact RingHom.map_det φ N
      have hpa := congrFun hc a
      simp only [toBar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpa
      rw [show φ (p a) = algebraMap Kz 𝕂 (algebraMap Rx Kz (p a)) from rfl, hpa, hdetφ,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrFun hcr k
      rw [hmapv] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this, mul_assoc]; rfl
    -- evaluate at `x`, divide by `q(x)`
    intro a
    have hev := congrArg (eval x) (hid a)
    have hdet' : eval x μ = (of fun j k => eval x (P k (J j))).det := by
      rw [hμ, RingHom.map_det]; rfl
    have hadj : ∀ b : Fin m → Rx, (fun k => eval x ((adjugate N *ᵥ b) k)) =
        adjugate (of fun j k => eval x (P k (J j))) *ᵥ fun j => eval x (b j) := by
      intro b
      have h1 : (of fun j k => eval x (P k (J j))) = N.map (eval x) := by ext j k; rfl
      rw [h1]
      funext k
      rw [RingHom.map_mulVec, show (adjugate N).map (eval x) = adjugate (N.map (eval x)) from
        RingHom.map_adjugate (eval x) N]
      rfl
    rw [map_mul, map_sum] at hev
    simp only [map_mul] at hev
    have hev' := congrFun (hadj fun j => p (J j))
    rw [← hdet']
    have hw : (fun j => eval x (p (J j)) / eval x q) = (eval x q)⁻¹ • fun j => eval x (p (J j)) := by
      funext j; simp [div_eq_inv_mul]
    simp only
    rw [hw, mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_assoc', hev, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hev' k]; field_simp
  · -- the bound
    intro x₀ hx₀
    set Mx : (ZX m₁ m₂ m₃ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun x => of fun j k => eval x (P k (J j))
      with hMx
    have hMc : Continuous Mx :=
      continuous_pi fun j => continuous_pi fun k => MvPolynomial.continuous_eval _
    have hdetx₀ : (Mx x₀).det ≠ 0 := by
      have : eval x₀ μ = (Mx x₀).det := by rw [hμ, RingHom.map_det]; rfl
      rwa [← this]
    set A0 := ‖(Mx x₀).det‖ with hA0
    have hA0pos : 0 < A0 := norm_pos_iff.2 hdetx₀
    set C : ℝ := ∑ k, (∑ j, (‖adjugate (Mx x₀) k j‖ + 1)) * (‖eval x₀ (u k)‖ + 1) with hC
    have hev1 : ∀ᶠ x in 𝓝 x₀, A0 / 2 < ‖(Mx x).det‖ := by
      have hcont : Continuous fun x => ‖(Mx x).det‖ := hMc.matrix_det.norm
      exact hcont.continuousAt.eventually (lt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ x in 𝓝 x₀, ∀ k j, ‖adjugate (Mx x) k j‖ < ‖adjugate (Mx x₀) k j‖ + 1 := by
      rw [eventually_all]; intro k; rw [eventually_all]; intro j
      have hcont : Continuous fun x => ‖adjugate (Mx x) k j‖ :=
        ((continuous_apply j).comp ((continuous_apply k).comp hMc.matrix_adjugate)).norm
      exact hcont.continuousAt.eventually (gt_mem_nhds (by linarith))
    have hev3 : ∀ᶠ x in 𝓝 x₀, ∀ k, ‖eval x (u k)‖ < ‖eval x₀ (u k)‖ + 1 := by
      rw [eventually_all]; intro k
      have hcont : Continuous fun x => ‖eval x (u k)‖ := (MvPolynomial.continuous_eval _).norm
      exact hcont.continuousAt.eventually (gt_mem_nhds (by linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev1.and (hev2.and hev3))
    refine ⟨2 / A0 * C, δ, hδ, fun x hx w hS => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hball hx
    have hdet0 : (Mx x).det ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; linarith
    set c := adjugate (Mx x) *ᵥ fun j => w (J j) with hcdef
    -- the identity
    have hkey : (Mx x).det * ∑ a, w a * eval x (pderiv (some a) D) =
        ∑ k, c k * (eval x D * eval x (u k)) := by
      rw [Finset.mul_sum]
      have : ∀ a, (Mx x).det * (w a * eval x (pderiv (some a) D)) =
          ∑ k, c k * eval x (P k a) * eval x (pderiv (some a) D) := by
        intro a
        rw [← mul_assoc, hS a, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrArg (eval x) (hu k)
      rw [map_sum, map_mul] at hk
      simp only [map_mul] at hk
      rw [← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hck : ∀ k, ‖c k‖ ≤ (∑ j, (‖adjugate (Mx x₀) k j‖ + 1)) * ‖w‖ := by
      intro k
      simp only [hcdef, mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (h2 k j).le (norm_le_pi_norm w (J j)) (norm_nonneg _)
        (by positivity)
    have hlhs : ‖∑ a, w a * eval x (pderiv (some a) D)‖ =
        ‖∑ k, c k * (eval x D * eval x (u k))‖ / ‖(Mx x).det‖ := by
      rw [← hkey, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hdet0)]
    rw [hlhs, div_le_iff₀ (norm_pos_iff.2 hdet0)]
    have hsum : ‖∑ k, c k * (eval x D * eval x (u k))‖ ≤ C * ‖w‖ * ‖eval x D‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [hC, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_mul]
      have := hck k
      have h3k := (h3 k).le
      calc ‖c k‖ * (‖eval x D‖ * ‖eval x (u k)‖)
          ≤ ((∑ j, (‖adjugate (Mx x₀) k j‖ + 1)) * ‖w‖) * (‖eval x D‖ * (‖eval x₀ (u k)‖ + 1)) :=
            mul_le_mul this (mul_le_mul_of_nonneg_left h3k (norm_nonneg _))
              (by positivity) (by positivity)
        _ = _ := by ring
    have hCnn : 0 ≤ C := by rw [hC]; positivity
    calc ‖∑ k, c k * (eval x D * eval x (u k))‖ ≤ C * ‖w‖ * ‖eval x D‖ := hsum
      _ = (2 / A0 * C * ‖w‖ * ‖eval x D‖) * (A0 / 2) := by field_simp
      _ ≤ 2 / A0 * C * ‖w‖ * ‖eval x D‖ * ‖(Mx x).det‖ := by
          refine mul_le_mul_of_nonneg_left h1.le ?_
          positivity

end Bridge

end TG

end S45

end Circle
