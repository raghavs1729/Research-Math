import P.Bridge.Limit.IndLim
/-!
# Block `Limit`: triple counts and their limit `Θ` (3.5, l.408–423)

`theta L A B C = ∬ 1_A(y) 1_B(z) 1_C(−y−z) dμ dμ`.

* `tendsto_trip`: for grid sets with indicator limits, `trip(S₁,S₂,S₃)(0)/p² → Θ(E₁,E₂,E₃)`.
* `theta_swap`, `theta_perm13`: symmetries; `theta_le_add`: `Θ(A,B,C) ≤ Θ(A',B,C) + μ(A ∖ A')`.
* `theta_supp`: `Θ(A,B,C) = 0 ⇒ Θ(Supp A, B, C) = 0` (the inner integral is continuous on `G`:
  translation continuity in `L¹(μ)`, MISSING G9, from `q_exists_approx01` and uniform continuity).
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

variable {F : FailSeq} (L : LimitGroup F)

/-- The inner integral `∫ 1_B(z) 1_C(−y−z) dμ(z)`. -/
noncomputable def pairF (B C : Set Amb) (y : Amb) : ℝ :=
  ∫ z, B.indicator 1 z * C.indicator 1 (-y - z) ∂(L.μ : Measure Amb)

/-- `Θ(A,B,C) = ∬ 1_A(y) 1_B(z) 1_C(−y−z)`. -/
noncomputable def theta (A B C : Set Amb) : ℝ :=
  ∫ y, A.indicator 1 y * pairF L B C y ∂(L.μ : Measure Amb)

variable {L}

theorem mind {D : Set Amb} (hD : MeasurableSet D) : Measurable (D.indicator (1 : Amb → ℝ)) :=
  measurable_one.indicator hD

theorem pairF_bounds (B C : Set Amb) (y : Amb) : 0 ≤ pairF L B C y ∧ pairF L B C y ≤ 1 := by
  constructor
  · exact integral_nonneg fun z => mul_nonneg (q_ind01 B z).1 (q_ind01 C _).1
  · calc pairF L B C y ≤ ∫ _z, (1 : ℝ) ∂(L.μ : Measure Amb) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (q_ind01 B z).1 (q_ind01 C _).1)
            (integrable_const 1) (Eventually.of_forall fun z =>
              mul_le_one₀ (q_ind01 B z).2 (q_ind01 C _).1 (q_ind01 C _).2)
      _ = 1 := by simp

theorem measurable_pairF {B C : Set Amb} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Measurable (pairF L B C) := by
  have hm : Measurable fun q : Amb × Amb => B.indicator (1 : Amb → ℝ) q.2 * C.indicator 1 (-q.1 - q.2) :=
    ((mind hB).comp measurable_snd).mul ((mind hC).comp (measurable_fst.neg.sub measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (L.μ : Measure Amb))).measurable

theorem theta_nonneg (A B C : Set Amb) : 0 ≤ theta L A B C :=
  integral_nonneg fun y => mul_nonneg (q_ind01 A y).1 (pairF_bounds B C y).1

theorem integrable_ind_mul {A : Set Amb} (hA : MeasurableSet A) {f : Amb → ℝ} (hf : Measurable f)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) : Integrable (fun y => A.indicator 1 y * f y) (L.μ : Measure Amb) :=
  q_integrable_of_le_bound ((mind hA).mul hf).aestronglyMeasurable 1 fun y => by
    rw [abs_of_nonneg (mul_nonneg (q_ind01 A y).1 (hb y).1)]
    exact mul_le_one₀ (q_ind01 A y).2 (hb y).1 (hb y).2

/-- One slot at a time. -/
theorem theta_le_add {A A' B C : Set Amb} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    theta L A B C ≤ theta L A' B C + (L.μ : Measure Amb).real (A \ A') := by
  have hp := measurable_pairF (L := L) hB hC
  rw [← integral_indicator_one (hA.diff hA'), theta, theta]
  rw [← integral_add (f := fun y => A'.indicator 1 y * pairF L B C y) (g := (A \ A').indicator 1)
      (integrable_ind_mul hA' hp (pairF_bounds B C))
      ((integrable_const (1 : ℝ)).indicator (hA.diff hA'))]
  refine integral_mono (integrable_ind_mul hA hp (pairF_bounds B C))
    ((integrable_ind_mul hA' hp (pairF_bounds B C)).add
      ((integrable_const (1 : ℝ)).indicator (hA.diff hA'))) fun y => ?_
  have hb := pairF_bounds (L := L) B C y
  show A.indicator 1 y * pairF L B C y ≤ A'.indicator 1 y * pairF L B C y + (A \ A').indicator 1 y
  by_cases h1 : y ∈ A
  · by_cases h2 : y ∈ A'
    · rw [indicator_of_mem h1, indicator_of_mem h2,
        indicator_of_notMem (show y ∉ A \ A' from fun h => h.2 h2)]; simp
    · rw [indicator_of_mem h1, indicator_of_notMem h2,
        indicator_of_mem (show y ∈ A \ A' from ⟨h1, h2⟩)]; simp [hb.2]
  · rw [indicator_of_notMem h1, zero_mul]
    exact add_nonneg (mul_nonneg (q_ind01 _ _).1 hb.1) (q_ind01 _ _).1

/-- The integrand of `Θ` on the product. -/
theorem integrable_theta_prod {A B C : Set Amb} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) :
    Integrable (fun q : Amb × Amb => A.indicator (1 : Amb → ℝ) q.1 * (B.indicator 1 q.2 *
      C.indicator 1 (-q.1 - q.2))) ((L.μ : Measure Amb).prod (L.μ : Measure Amb)) :=
  q_integrable_of_le_bound (((mind hA).comp measurable_fst).mul (((mind hB).comp measurable_snd).mul
    ((mind hC).comp (measurable_fst.neg.sub measurable_snd)))).aestronglyMeasurable 1 fun q => by
      have a := q_ind01 A q.1; have b := q_ind01 B q.2; have c := q_ind01 C (-q.1 - q.2)
      rw [abs_of_nonneg (mul_nonneg a.1 (mul_nonneg b.1 c.1))]
      exact mul_le_one₀ a.2 (mul_nonneg b.1 c.1) (mul_le_one₀ b.2 c.1 c.2)

theorem theta_eq_double (A B C : Set Amb) :
    theta L A B C = ∫ y, ∫ z, A.indicator (1 : Amb → ℝ) y * (B.indicator 1 z *
      C.indicator 1 (-y - z)) ∂(L.μ : Measure Amb) ∂(L.μ : Measure Amb) := by
  unfold theta pairF
  congr 1; ext y
  rw [integral_const_mul]

theorem theta_swap {A B C : Set Amb} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) : theta L A B C = theta L B A C := by
  rw [theta_eq_double, theta_eq_double]
  have := integral_integral_swap (f := fun y z => A.indicator (1 : Amb → ℝ) y * (B.indicator 1 z *
      C.indicator 1 (-y - z))) (integrable_theta_prod (L := L) hA hB hC)
  rw [this]
  congr 1; ext z; congr 1; ext y
  rw [show -y - z = -z - y by abel]; ring

theorem theta_perm13 {A B C : Set Amb} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) : theta L A B C = theta L C B A := by
  rw [theta_swap hC hB hA, theta_swap hA hB hC]
  unfold theta
  refine integral_congr_ae ((show ∀ᵐ z ∂(L.μ : Measure Amb), z ∈ (L.G : Set Amb) from L.carried).mono
    fun z hz => ?_)
  simp only
  congr 1
  unfold pairF
  have h := L.q_integral_reflect (L.G.neg_mem hz)
    (g := fun w => C.indicator (1 : Amb → ℝ) (-z - w) * A.indicator 1 w)
    (((mind hC).comp (measurable_const.sub measurable_id)).mul (mind hA))
  simp only [sub_sub_cancel] at h
  rw [h]
  congr 1; ext w
  ring

/-! ### Continuity of the inner integral on `G` -/

theorem integrable_bdd {f : Amb → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable f (L.μ : Measure Amb) := q_integrable_of_le_bound hf.aestronglyMeasurable M hM

theorem pairF_close {B C : Set Amb} (hB : MeasurableSet B) (hC : MeasurableSet C) {δ : ℝ}
    (hδ : 0 < δ) : ∃ W ∈ 𝓝 (0 : Amb), ∀ y ∈ L.G, ∀ y' ∈ L.G, y - y' ∈ W →
      |pairF L B C y' - pairF L B C y| ≤ δ := by
  obtain ⟨G₃, hG₃, eG₃⟩ := q_exists_approx01 L hC (show 0 < δ / 3 by linarith)
  obtain ⟨W, hW, hWG⟩ := unif_shift G₃ (show 0 < δ / 3 by linarith)
  refine ⟨W, hW, fun y hy y' hy' hyy => ?_⟩
  set μ' : Measure Amb := (L.μ : Measure Amb)
  have mC := mind hC
  have mG := G₃.continuous.measurable
  have hr : Measurable fun z : Amb => -y - z := measurable_const.sub measurable_id
  have hr' : Measurable fun z : Amb => -y' - z := measurable_const.sub measurable_id
  set e : Amb → ℝ := fun v => |C.indicator 1 v - G₃ v|
  have me : Measurable e := continuous_abs.measurable.comp (mC.sub mG)
  have be : ∀ v, |e v| ≤ 2 := fun v => by
    simp only [e, abs_abs]
    have := q_ind01 C v; have := hG₃ v
    rw [abs_le]; constructor <;> linarith
  have i1 : Integrable (fun z => e (-y' - z)) μ' := integrable_bdd (me.comp hr') fun z => be _
  have i2 : Integrable (fun z => e (-y - z)) μ' := integrable_bdd (me.comp hr) fun z => be _
  have i3 : Integrable (fun _z : Amb => δ / 3) μ' := integrable_const _
  have hint : ∀ t ∈ L.G, ∫ z, e (t - z) ∂μ' ≤ δ / 3 := fun t ht => by
    rw [L.q_integral_reflect ht me]; exact eG₃
  have k1 := hint _ (L.G.neg_mem hy')
  have k2 := hint _ (L.G.neg_mem hy)
  have ia : Integrable (fun z => B.indicator (1 : Amb → ℝ) z * C.indicator 1 (-y' - z)) μ' :=
    integrable_ind_mul hB (mC.comp hr') fun z => q_ind01 C _
  have ib : Integrable (fun z => B.indicator (1 : Amb → ℝ) z * C.indicator 1 (-y - z)) μ' :=
    integrable_ind_mul hB (mC.comp hr) fun z => q_ind01 C _
  unfold pairF
  rw [← integral_sub ia ib]
  refine (abs_integral_le_integral_abs).trans ?_
  have hsum : ∫ z, (e (-y' - z) + δ / 3 + e (-y - z)) ∂μ' ≤ δ := by
    have e2 : ∫ z, (e (-y' - z) + δ / 3 + e (-y - z)) ∂μ' =
        ∫ z, e (-y' - z) ∂μ' + ∫ _z, δ / 3 ∂μ' + ∫ z, e (-y - z) ∂μ' := by
      rw [integral_add (f := fun z => e (-y' - z) + δ / 3) (g := fun z => e (-y - z)) (i1.add i3) i2,
        integral_add i1 i3]
    rw [e2, integral_const]
    simp only [smul_eq_mul, probReal_univ, one_mul]
    linarith
  refine le_trans (integral_mono (ia.sub ib).abs ((i1.add i3).add i2) fun z => ?_) hsum
  simp only [Pi.add_apply, e]
  rw [← mul_sub, abs_mul, abs_of_nonneg (q_ind01 B z).1]
  have h3 := hWG (-y - z) (y - y') hyy
  rw [show -y - z + (y - y') = -y' - z by abel] at h3
  calc B.indicator 1 z * |C.indicator 1 (-y' - z) - C.indicator 1 (-y - z)|
      ≤ 1 * |C.indicator 1 (-y' - z) - C.indicator 1 (-y - z)| :=
        mul_le_mul_of_nonneg_right (q_ind01 B z).2 (abs_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      have := abs_sub_le (C.indicator (1 : Amb → ℝ) (-y' - z)) (G₃ (-y' - z)) (C.indicator 1 (-y - z))
      have := abs_sub_le (G₃ (-y' - z)) (G₃ (-y - z)) (C.indicator (1 : Amb → ℝ) (-y - z))
      rw [abs_sub_comm (G₃ (-y - z))] at this
      linarith

/-- **`Θ = 0` passes to the support in the first slot.** -/
theorem theta_supp {A B C : Set Amb} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (h0 : theta L A B C = 0) : theta L (Supp L A) B C = 0 := by
  set μ' : Measure Amb := (L.μ : Measure Amb)
  have hp := measurable_pairF (L := L) hB hC
  have hzero : ∀ x ∈ Supp L A, pairF L B C x = 0 := by
    intro x hx
    have hxG := Supp_subset_G L A hx
    by_contra hne
    have hc : 0 < pairF L B C x := lt_of_le_of_ne (pairF_bounds B C x).1 (Ne.symm hne)
    set c := pairF L B C x
    obtain ⟨W, hW, hWc⟩ := pairF_close (L := L) hB hC (show 0 < c / 2 by linarith)
    set U := {y : Amb | x - y ∈ interior W}
    have hU : IsOpen U := isOpen_interior.preimage (continuous_const.sub continuous_id)
    have hxU : x ∈ U := by simpa [U] using mem_interior_iff_mem_nhds.2 hW
    have hpos := mem_Supp L hx hU hxU
    have hm : MeasurableSet (U ∩ A ∩ (L.G : Set Amb)) :=
      (hU.measurableSet.inter hA).inter L.closed.measurableSet
    have hge : (c / 2) * μ'.real (U ∩ A ∩ (L.G : Set Amb)) ≤ theta L A B C := by
      rw [← integral_indicator_one hm, ← integral_const_mul]
      refine integral_mono (((integrable_const (1 : ℝ)).indicator hm).const_mul _)
        (integrable_ind_mul hA hp (pairF_bounds B C)) fun y => ?_
      by_cases hy : y ∈ U ∩ A ∩ (L.G : Set Amb)
      · rw [indicator_of_mem hy, indicator_of_mem hy.1.2]
        have := hWc x hxG y hy.2 (interior_subset hy.1.1)
        simp only [Pi.one_apply, mul_one, one_mul]
        rw [abs_le] at this; linarith
      · rw [indicator_of_notMem hy, mul_zero]
        exact mul_nonneg (q_ind01 _ _).1 (pairF_bounds B C y).1
    have hpos' : 0 < μ' (U ∩ A ∩ (L.G : Set Amb)) := by
      refine lt_of_lt_of_le hpos ?_
      calc μ' (U ∩ A) ≤ μ' (U ∩ A ∩ (L.G : Set Amb) ∪ (L.G : Set Amb)ᶜ) :=
            measure_mono fun y hy => by
              by_cases h : y ∈ (L.G : Set Amb)
              · exact Or.inl ⟨hy, h⟩
              · exact Or.inr h
        _ ≤ μ' (U ∩ A ∩ (L.G : Set Amb)) + μ' (L.G : Set Amb)ᶜ := measure_union_le _ _
        _ = μ' (U ∩ A ∩ (L.G : Set Amb)) := by rw [L.carried, add_zero]
    have : 0 < μ'.real (U ∩ A ∩ (L.G : Set Amb)) := ENNReal.toReal_pos hpos'.ne' (measure_ne_top _ _)
    rw [h0] at hge
    nlinarith
  unfold theta
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Supp L A
  · simp [hzero y hy]
  · simp [indicator_of_notMem hy]

end BridgePlan


/-!
# Block `Limit`: convergence of triple counts (l.416–423)

`tendsto_trip`: if `S₁, S₂, S₃` have indicator limits `E₁, E₂, E₃`, then
`trip(S₁,S₂,S₃)(0)/p² → Θ(E₁,E₂,E₃)`. Replace `1_{S₂}, 1_{S₃}` by continuous approximants
(`IndLim.approx`), use the uniform convergence of the grid averages of `z ↦ G₂(z) G₃(−x−z)` in `x`
(`unif_grid`, a finite net from the tube lemma), and weak convergence of `S₁`.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

variable {F : FailSeq} {L : LimitGroup F}

/-- Grid indicator. -/
def gind {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℝ := if x ∈ S then 1 else 0

theorem gind01 {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : 0 ≤ gind S x ∧ gind S x ≤ 1 := by
  unfold gind; split_ifs <;> norm_num

theorem trip_eq_sum {p : ℕ} [Fact p.Prime] (A B C : Finset (ZMod p)) :
    (trip A B C 0 : ℝ) = ∑ a : ZMod p, ∑ b : ZMod p, gind A a * (gind B b * gind C (-a - b)) := by
  classical
  have h : trip A B C 0 = ((A ×ˢ B).filter fun q => -q.1 - q.2 ∈ C).card := by
    unfold trip
    refine Finset.card_nbij' (fun x => (x.1, x.2.1)) (fun q => (q.1, q.2, -q.1 - q.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
      refine ⟨⟨hx.1.1, hx.1.2.1⟩, ?_⟩
      rw [show -x.1 - x.2.1 = x.2.2 by linear_combination -hx.2]; exact hx.1.2.2
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2, hq.2⟩, by ring⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx
      ext <;> simp only
      linear_combination -hx.2
    · intro q _; rfl
  rw [h, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  have e : ∀ a : ZMod p, ∑ b : ZMod p, gind A a * (gind B b * gind C (-a - b)) =
      if a ∈ A then ∑ b ∈ B, ((if -a - b ∈ C then 1 else 0 : ℕ) : ℝ) else 0 := by
    intro a
    by_cases ha : a ∈ A
    · rw [if_pos ha, ← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_congr rfl fun b hb => ?_
        simp only [gind, if_pos ha, if_pos hb, one_mul]
        split_ifs <;> simp
      · intro b _ hb
        simp [gind, hb]
    · rw [if_neg ha]
      exact Finset.sum_eq_zero fun b _ => by simp [gind, ha]
  simp only [e]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Uniform convergence of parametrized grid averages.** -/
theorem unif_grid (L : LimitGroup F) (Φ : Amb → Amb → ℝ)
    (hΦ : Continuous fun q : Amb × Amb => Φ q.1 q.2) {δ : ℝ} (hδ : 0 < δ) :
    (∀ x₀, ∀ᶠ x in 𝓝 x₀, ∀ z, |Φ x z - Φ x₀ z| < δ) ∧
    ∀ᶠ n in Uf, ∀ x, |(letI := F.fact n; (F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), Φ x (L.φ n b)) -
      ∫ z, Φ x z ∂(L.μ : Measure Amb)| ≤ 3 * δ := by
  have htube : ∀ x₀, ∀ᶠ x in 𝓝 x₀, ∀ z, |Φ x z - Φ x₀ z| < δ := by
    intro x₀
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x₀)
      (P := fun x z => |Φ x z - Φ x₀ z| < δ) fun z _ => by
        have hc : Continuous fun q : Amb × Amb => Φ q.1 q.2 - Φ x₀ q.2 :=
          hΦ.sub (hΦ.comp (continuous_const.prodMk continuous_snd))
        have := (hc.tendsto (x₀, z))
        simp only [sub_self] at this
        have h2 := (Metric.tendsto_nhds.1 this) δ hδ
        filter_upwards [h2] with q hq
        rwa [Real.dist_eq, sub_zero] at hq
    filter_upwards [this] with x hx z using hx z (mem_univ z)
  refine ⟨htube, ?_⟩
  have hcx : ∀ x, Continuous (Φ x) := fun x => hΦ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x₀ => interior {x | ∀ z, |Φ x z - Φ x₀ z| < δ}) (fun _ => isOpen_interior)
    (fun x₀ _ => mem_iUnion.2 ⟨x₀, mem_interior_iff_mem_nhds.2 (htube x₀)⟩)
  have hnet : ∀ᶠ n in Uf, ∀ x₀ ∈ t, |(letI := F.fact n; (F.p n : ℝ)⁻¹ *
      ∑ b : ZMod (F.p n), Φ x₀ (L.φ n b)) - ∫ z, Φ x₀ z ∂(L.μ : Measure Amb)| < δ := by
    refine t.eventually_all.2 fun x₀ _ => ?_
    have := (Metric.tendsto_nhds.1 (L.equidist ⟨Φ x₀, hcx x₀⟩)) δ hδ
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    exact hn
  filter_upwards [hnet] with n hn x
  have := F.fact n
  have hp := F.p_pos n
  obtain ⟨x₀, hx₀t, hx₀⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  have hx := interior_subset hx₀
  simp only [mem_ofPred_eq] at hx
  have a1 : |(F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), Φ x (L.φ n b) -
      (F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), Φ x₀ (L.φ n b)| ≤ δ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _b : ZMod (F.p n), δ := Finset.sum_le_sum fun b _ => (hx _).le
      _ = F.p n * δ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have a2 : |∫ z, Φ x z ∂(L.μ : Measure Amb) - ∫ z, Φ x₀ z ∂(L.μ : Measure Amb)| ≤ δ := by
    have ix : Integrable (Φ x) (L.μ : Measure Amb) := integrable_cont (L := L) ⟨Φ x, hcx x⟩
    have ix₀ : Integrable (Φ x₀) (L.μ : Measure Amb) := integrable_cont (L := L) ⟨Φ x₀, hcx x₀⟩
    rw [← integral_sub ix ix₀]
    have := norm_integral_le_of_norm_le_const (μ := (L.μ : Measure Amb)) (C := δ)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (hx z).le)
    simpa using this
  have a3 := (hn x₀ hx₀t).le
  have := abs_sub_le ((F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), Φ x (L.φ n b))
    ((F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), Φ x₀ (L.φ n b)) (∫ z, Φ x z ∂(L.μ : Measure Amb))
  have := abs_sub_le ((F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), Φ x₀ (L.φ n b))
    (∫ z, Φ x₀ z ∂(L.μ : Measure Amb)) (∫ z, Φ x z ∂(L.μ : Measure Amb))
  rw [abs_sub_comm (∫ z, Φ x₀ z ∂(L.μ : Measure Amb))] at this
  linarith

/-- The finite approximation step. -/
theorem trip_approx (n : ℕ) (S₁ S₂ S₃ : Finset (ZMod (F.p n))) (G₂ G₃ : C(Amb, ℝ))
    (hG₂ : ∀ v, 0 ≤ G₂ v ∧ G₂ v ≤ 1) (hG₃ : ∀ v, 0 ≤ G₃ v ∧ G₃ v ≤ 1) :
    |(@trip _ (F.fact n) S₁ S₂ S₃ 0 : ℝ) / (F.p n : ℝ) ^ 2 - (letI := F.fact n; (F.p n : ℝ)⁻¹ *
      ∑ a : ZMod (F.p n), gind S₁ a * ((F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n),
        G₂ (L.φ n b) * G₃ (-(L.φ n a) - L.φ n b)))| ≤ gridL1 L n S₂ G₂ + gridL1 L n S₃ G₃ := by
  have := F.fact n
  have hp := F.p_pos n
  set φ := L.φ n
  have hinner : ∀ a : ZMod (F.p n), |(F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), gind S₂ b * gind S₃ (-a - b) -
      (F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), G₂ (φ b) * G₃ (-(φ a) - φ b)| ≤
      gridL1 L n S₂ G₂ + gridL1 L n S₃ G₃ := by
    intro a
    have e3 : gridL1 L n S₃ G₃ = (F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n),
        |gind S₃ (-a - b) - G₃ (-(φ a) - φ b)| := by
      unfold gridL1
      congr 1
      rw [← (Equiv.subLeft (-a)).sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Equiv.subLeft_apply, gind, φ, map_sub, map_neg]
    rw [e3, gridL1, ← mul_add, ← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.2 hp)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => ?_)) (inv_pos.2 hp).le
    have := q_abs_mul_sub_mul_le (gind01 S₂ b) (gind01 S₃ (-a - b)) (hG₂ (φ b)) (hG₃ (-(φ a) - φ b))
    exact this
  rw [trip_eq_sum]
  have e : (∑ a : ZMod (F.p n), ∑ b : ZMod (F.p n), gind S₁ a * (gind S₂ b * gind S₃ (-a - b))) /
      (F.p n : ℝ) ^ 2 = (F.p n : ℝ)⁻¹ * ∑ a : ZMod (F.p n), gind S₁ a *
        ((F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), gind S₂ b * gind S₃ (-a - b)) := by
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  rw [e, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _a : ZMod (F.p n), (gridL1 L n S₂ G₂ + gridL1 L n S₃ G₃) :=
        Finset.sum_le_sum fun a _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (gind01 S₁ a).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (gind01 S₁ a).2).trans (hinner a)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- The limit step: `∫_{E₁} K` is close to `Θ`. -/
theorem theta_approx {E₁ E₂ E₃ : Set Amb} (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂)
    (h₃ : MeasurableSet E₃) (G₂ G₃ : C(Amb, ℝ)) (hG₂ : ∀ v, 0 ≤ G₂ v ∧ G₂ v ≤ 1)
    (hG₃ : ∀ v, 0 ≤ G₃ v ∧ G₃ v ≤ 1) :
    |∫ y in E₁, (∫ z, G₂ z * G₃ (-y - z) ∂(L.μ : Measure Amb)) ∂(L.μ : Measure Amb) - theta L E₁ E₂ E₃| ≤
      ∫ v, |E₂.indicator 1 v - G₂ v| ∂(L.μ : Measure Amb) +
        ∫ v, |E₃.indicator 1 v - G₃ v| ∂(L.μ : Measure Amb) := by
  set μ' : Measure Amb := (L.μ : Measure Amb)
  set e₂ := ∫ v, |E₂.indicator 1 v - G₂ v| ∂μ'
  set e₃ := ∫ v, |E₃.indicator 1 v - G₃ v| ∂μ'
  have hK : Measurable fun y => ∫ z, G₂ z * G₃ (-y - z) ∂μ' := by
    have hm : Measurable fun q : Amb × Amb => G₂ q.2 * G₃ (-q.1 - q.2) :=
      (G₂.continuous.measurable.comp measurable_snd).mul
        (G₃.continuous.measurable.comp (measurable_fst.neg.sub measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ')).measurable
  have hKb : ∀ y, 0 ≤ ∫ z, G₂ z * G₃ (-y - z) ∂μ' ∧ ∫ z, G₂ z * G₃ (-y - z) ∂μ' ≤ 1 := fun y => by
    constructor
    · exact integral_nonneg fun z => mul_nonneg (hG₂ z).1 (hG₃ _).1
    · calc ∫ z, G₂ z * G₃ (-y - z) ∂μ' ≤ ∫ _z, (1 : ℝ) ∂μ' :=
            integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (hG₂ z).1 (hG₃ _).1)
              (integrable_const 1) (Eventually.of_forall fun z =>
                mul_le_one₀ (hG₂ z).2 (hG₃ _).1 (hG₃ _).2)
        _ = 1 := by simp
  have hp := measurable_pairF (L := L) h₂ h₃
  have hpt : ∀ y ∈ L.G, |∫ z, G₂ z * G₃ (-y - z) ∂μ' - pairF L E₂ E₃ y| ≤ e₂ + e₃ := by
    intro y hy
    have mr : Measurable fun z : Amb => -y - z := measurable_const.sub measurable_id
    have i1 : Integrable (fun z => G₂ z * G₃ (-y - z)) μ' :=
      integrable_bdd ((G₂.continuous.measurable).mul (G₃.continuous.measurable.comp mr)) fun z => by
        rw [abs_of_nonneg (mul_nonneg (hG₂ z).1 (hG₃ _).1)]
        exact mul_le_one₀ (hG₂ z).2 (hG₃ _).1 (hG₃ _).2
    have i2 : Integrable (fun z => E₂.indicator (1 : Amb → ℝ) z * E₃.indicator 1 (-y - z)) μ' :=
      integrable_ind_mul h₂ ((mind h₃).comp mr) fun z => q_ind01 E₃ _
    have j2 : Integrable (fun z => |E₂.indicator (1 : Amb → ℝ) z - G₂ z|) μ' := integrable_ind_sub h₂ G₂
    have j3 : Integrable (fun z => |E₃.indicator (1 : Amb → ℝ) (-y - z) - G₃ (-y - z)|) μ' :=
      integrable_bdd (M := 2) (continuous_abs.measurable.comp (((mind h₃).comp mr).sub
        (G₃.continuous.measurable.comp mr))) fun z => by
          rw [abs_abs, abs_le]
          have := q_ind01 E₃ (-y - z); have := hG₃ (-y - z)
          exact ⟨by linarith, by linarith⟩
    have hr3 : ∫ z, |E₃.indicator (1 : Amb → ℝ) (-y - z) - G₃ (-y - z)| ∂μ' = e₃ :=
      L.q_integral_reflect (L.G.neg_mem hy) (g := fun v => |E₃.indicator (1 : Amb → ℝ) v - G₃ v|)
        (continuous_abs.measurable.comp ((mind h₃).sub G₃.continuous.measurable))
    unfold pairF
    rw [← integral_sub i1 i2, ← hr3]
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_add j2 j3]
    refine integral_mono (i1.sub i2).abs (j2.add j3) fun z => ?_
    simp only [Pi.add_apply]
    have := q_abs_mul_sub_mul_le (hG₂ z) (hG₃ (-y - z)) (q_ind01 E₂ z) (q_ind01 E₃ (-y - z))
    rw [abs_sub_comm (G₂ z), abs_sub_comm (G₃ (-y - z))] at this
    exact this
  have iK : Integrable (fun y => E₁.indicator 1 y * ∫ z, G₂ z * G₃ (-y - z) ∂μ') μ' :=
    integrable_ind_mul h₁ hK hKb
  have iP : Integrable (fun y => E₁.indicator 1 y * pairF L E₂ E₃ y) μ' :=
    integrable_ind_mul h₁ hp (pairF_bounds E₂ E₃)
  have e1 : ∫ y in E₁, (∫ z, G₂ z * G₃ (-y - z) ∂μ') ∂μ' =
      ∫ y, E₁.indicator 1 y * ∫ z, G₂ z * G₃ (-y - z) ∂μ' ∂μ' := by
    rw [← integral_indicator h₁]
    congr 1; ext y
    by_cases hy : y ∈ E₁ <;> simp [hy]
  rw [e1, theta, ← integral_sub iK iP]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ y, |E₁.indicator 1 y * (∫ z, G₂ z * G₃ (-y - z) ∂μ') - E₁.indicator 1 y * pairF L E₂ E₃ y| ∂μ'
      ≤ ∫ _y, (e₂ + e₃) ∂μ' := by
        refine integral_mono_ae (iK.sub iP).abs (integrable_const _)
          ((show ∀ᵐ y ∂μ', y ∈ (L.G : Set Amb) from L.carried).mono fun y hy => ?_)
        simp only
        rw [← mul_sub, abs_mul, abs_of_nonneg (q_ind01 E₁ y).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (q_ind01 E₁ y).2).trans (hpt y hy)
    _ = e₂ + e₃ := by simp

/-- **Triple counts converge.** -/
theorem tendsto_trip {S₁ S₂ S₃ : (n : ℕ) → Finset (ZMod (F.p n))} {E₁ E₂ E₃ : Set Amb}
    (h₁ : IndLim L S₁ E₁) (h₂ : IndLim L S₂ E₂) (h₃ : IndLim L S₃ E₃) :
    Tendsto (fun n => (@trip _ (F.fact n) (S₁ n) (S₂ n) (S₃ n) 0 : ℝ) / (F.p n : ℝ) ^ 2) Uf
      (𝓝 (theta L E₁ E₂ E₃)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / 10
  have hδ : 0 < δ := by positivity
  obtain ⟨G₂, hG₂, iG₂, eG₂⟩ := h₂.approx hδ
  obtain ⟨G₃, hG₃, iG₃, eG₃⟩ := h₃.approx hδ
  set Φ : Amb → Amb → ℝ := fun x z => G₂ z * G₃ (-x - z)
  have hΦ : Continuous fun q : Amb × Amb => Φ q.1 q.2 :=
    (G₂.continuous.comp continuous_snd).mul (G₃.continuous.comp (continuous_fst.neg.sub continuous_snd))
  obtain ⟨htube, hunif⟩ := unif_grid L Φ hΦ hδ
  have hKc : Continuous fun x => ∫ z, Φ x z ∂(L.μ : Measure Amb) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨_, hcl⟩ := unif_grid L Φ hΦ (half_pos hη)
    have := (unif_grid L Φ hΦ (half_pos hη)).1 x₀
    filter_upwards [this] with x hx
    have hcx : ∀ x, Continuous (Φ x) := fun x => hΦ.comp (continuous_const.prodMk continuous_id)
    have ix : Integrable (Φ x) (L.μ : Measure Amb) := integrable_cont (L := L) ⟨Φ x, hcx x⟩
    have ix₀ : Integrable (Φ x₀) (L.μ : Measure Amb) := integrable_cont (L := L) ⟨Φ x₀, hcx x₀⟩
    rw [Real.dist_eq, ← integral_sub ix ix₀]
    have := norm_integral_le_of_norm_le_const (μ := (L.μ : Measure Amb)) (C := η / 2)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (hx z).le)
    simp only [Real.norm_eq_abs, probReal_univ, one_mul] at this
    exact lt_of_le_of_lt (by simpa using this) (half_lt_self hη)
  set K : C(Amb, ℝ) := ⟨fun x => ∫ z, Φ x z ∂(L.μ : Measure Amb), hKc⟩
  have hw := Metric.tendsto_nhds.1 (h₁.weak K) δ hδ
  have hth := theta_approx (L := L) h₁.meas h₂.meas h₃.meas G₂ G₃ hG₂ hG₃
  filter_upwards [eG₂, eG₃, hunif, hw] with n hn2 hn3 hnu hnw
  have := F.fact n
  have hp := F.p_pos n
  have a1 := trip_approx (L := L) n (S₁ n) (S₂ n) (S₃ n) G₂ G₃ hG₂ hG₃
  have a2 : |(F.p n : ℝ)⁻¹ * ∑ a : ZMod (F.p n), gind (S₁ n) a * ((F.p n : ℝ)⁻¹ *
      ∑ b : ZMod (F.p n), G₂ (L.φ n b) * G₃ (-(L.φ n a) - L.φ n b)) - gridAvg (L.φ n) (S₁ n) K| ≤
      3 * δ := by
    have e : gridAvg (L.φ n) (S₁ n) K = (F.p n : ℝ)⁻¹ * ∑ a : ZMod (F.p n), gind (S₁ n) a * K (L.φ n a) := by
      unfold gridAvg gind
      congr 1
      simp [ite_mul, Finset.sum_ite_mem]
    rw [e, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _a : ZMod (F.p n), 3 * δ := Finset.sum_le_sum fun a _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (gind01 _ a).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (gind01 _ a).2).trans (hnu (L.φ n a))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [Real.dist_eq] at hnw ⊢
  have t1 := abs_sub_le ((@trip _ (F.fact n) (S₁ n) (S₂ n) (S₃ n) 0 : ℝ) / (F.p n : ℝ) ^ 2)
    ((F.p n : ℝ)⁻¹ * ∑ a : ZMod (F.p n), gind (S₁ n) a * ((F.p n : ℝ)⁻¹ *
      ∑ b : ZMod (F.p n), G₂ (L.φ n b) * G₃ (-(L.φ n a) - L.φ n b))) (theta L E₁ E₂ E₃)
  have t2 := abs_sub_le ((F.p n : ℝ)⁻¹ * ∑ a : ZMod (F.p n), gind (S₁ n) a * ((F.p n : ℝ)⁻¹ *
      ∑ b : ZMod (F.p n), G₂ (L.φ n b) * G₃ (-(L.φ n a) - L.φ n b)))
    (gridAvg (L.φ n) (S₁ n) K) (theta L E₁ E₂ E₃)
  have t3 := abs_sub_le (gridAvg (L.φ n) (S₁ n) K) (∫ x in E₁, K x ∂(L.μ : Measure Amb))
    (theta L E₁ E₂ E₃)
  have e4 : ∫ x in E₁, K x ∂(L.μ : Measure Amb) =
      ∫ y in E₁, (∫ z, G₂ z * G₃ (-y - z) ∂(L.μ : Measure Amb)) ∂(L.μ : Measure Amb) := rfl
  rw [e4] at t3 hnw
  have hδe : δ = ε / 10 := rfl
  linarith

end BridgePlan
