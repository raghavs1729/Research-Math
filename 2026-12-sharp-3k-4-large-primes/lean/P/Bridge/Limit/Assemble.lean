import P.Bridge.Limit.Period

/-!
# Block `Limit`: the first trace inclusion (3.8, l.474–476)

`traceSub'` proves the field `traceSub` of `GoodLimit` for any limit data: for `x ∈ K_i` the pair
count of sides `j, k` at `−x_n` is zero (avoidance), so its limit
`∫ 1_{D_j}(v) 1_{D_k}(−x − v) dμ` vanishes (`tendsto_pairAvg`); a point `y` of `O*_j` has a
neighbourhood almost contained in `D_j`, so `−x − y` cannot be a support point of `1_{D_k} μ`.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

/-- Avoidance for every ordering of the three sides. -/
theorem FailSeq.avoid3 (F : FailSeq) (n : ℕ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : ∀ x ∈ F.X i n, ∀ b ∈ F.X j n, ∀ c ∈ F.X k n, x + b + c ≠ 0 := by
  have := F.fact n
  have av := (F.extremal n).bad.1.2.2.2.1
  intro x hx b hb c hc h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik <;>
    simp only [FailSeq.X, side] at hx hb hc
  all_goals first
    | exact av x hx b hb c hc h
    | exact av x hx c hc b hb (by linear_combination h)
    | exact av b hb x hx c hc (by linear_combination h)
    | exact av b hb c hc x hx (by linear_combination h)
    | exact av c hc x hx b hb (by linear_combination h)
    | exact av c hc b hb x hx (by linear_combination h)

/-- Points of a trace lie in the limit group. -/
theorem LimitCores.K_subset_G {F : FailSeq} {L : LimitGroup F} (Cr : LimitCores F L) (i : Fin 3) :
    Cr.K i ⊆ L.G := by
  intro x hx
  by_contra h
  obtain ⟨V, hV, hVc, hVs⟩ := exists_mem_nhds_isClosed_subset (L.closed.isOpen_compl.mem_nhds h)
  have h1 := L.hausdorff Vᶜ hVc.isOpen_compl (fun g hg hgV => hVs hgV hg)
  have h2 := Cr.traceDense i (interior V) isOpen_interior ⟨x, mem_interior_iff_mem_nhds.2 hV, hx⟩
  refine Uf_false ?_
  filter_upwards [h1, h2] with n hn hn'
  obtain ⟨_, hzV, z, -, rfl⟩ := hn'
  exact hn ⟨z, rfl⟩ (interior_subset hzV)

/-- Points of a trace are limits of points of the side. -/
theorem LimitCores.exists_seq {F : FailSeq} {L : LimitGroup F} (Cr : LimitCores F L) (i : Fin 3)
    {x : Amb} (hx : x ∈ Cr.K i) :
    ∃ s : (n : ℕ) → ZMod (F.p n), (∀ᶠ n in Uf, s n ∈ F.X i n) ∧
      Tendsto (fun n => L.φ n (s n)) Uf (𝓝 x) := by
  classical
  have hmem : x ∈ limSet (fun n => ((F.X i n : Set (ZMod (F.p n)))).image (L.φ n)) := by
    intro U hU
    filter_upwards [Cr.traceDense i (interior U) isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.2 hU, hx⟩] with n hn
    exact hn.mono (inter_subset_inter_left _ interior_subset)
  obtain ⟨y, hy, hyt⟩ := exists_seq_of_mem_limSet hmem
  let s : (n : ℕ) → ZMod (F.p n) := fun n =>
    if h : y n ∈ ((F.X i n : Set (ZMod (F.p n)))).image (L.φ n) then h.choose else 0
  have hs : ∀ᶠ n in Uf, s n ∈ F.X i n ∧ L.φ n (s n) = y n := by
    filter_upwards [hy] with n hn
    simp only [s, dif_pos hn]
    exact hn.choose_spec
  exact ⟨s, hs.mono fun n h => h.1, hyt.congr' (hs.mono fun n h => h.2.symm)⟩

/-- **3.8, first inclusion**: `K_i + O*_j ⊆ G ∖ (−X_k)`. -/
theorem traceSub' {F : FailSeq} {L : LimitGroup F} (Cr : LimitCores F L) (i j k : Fin 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Cr.K i + Cr.openCore j ⊆ (L.G : Set Amb) \ (-(Cr.core k)) := by
  classical
  rintro z ⟨x, hx, y, hy, rfl⟩
  have hxG := Cr.K_subset_G i hx
  refine ⟨L.G.add_mem hxG hy.1, fun hz => ?_⟩
  rw [Set.mem_neg, neg_add] at hz
  set μ' : Measure Amb := (L.μ : Measure Amb)
  -- the pair count of sides `j, k` at `-x` vanishes in the limit
  obtain ⟨s, hsX, hs⟩ := Cr.exists_seq i hx
  have ht : Tendsto (fun n => L.φ n (-s n)) Uf (𝓝 (-x)) := by
    simpa [map_neg] using hs.neg
  have hpair := tendsto_pairAvg L (F.X j) (F.X k) (Cr.measD j) (Cr.measD k) (Cr.weak j)
    (Cr.weak k) (fun n => -s n) ht
  have hzero : ∀ᶠ n in Uf, (letI := F.fact n; (F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n),
      (if b ∈ F.X j n ∧ -s n - b ∈ F.X k n then (1 : ℝ) else 0)) = 0 := by
    filter_upwards [hsX] with n hn
    have := F.fact n
    rw [Finset.sum_eq_zero fun b _ => ?_, mul_zero]
    rw [if_neg]
    rintro ⟨hb, hc⟩
    exact F.avoid3 n hij hjk hik (s n) hn b hb (-s n - b) hc (by ring)
  have hI : ∫ v, (Cr.D j).indicator (1 : Amb → ℝ) v * (Cr.D k).indicator 1 (-x - v) ∂μ' = 0 :=
    tendsto_nhds_unique (hpair.congr' hzero) tendsto_const_nhds
  -- `y` has a neighbourhood almost contained in `D_j`
  have hy2 := hy.2
  rw [Measure.mem_support_iff_forall] at hy2
  push Not at hy2
  obtain ⟨U, hU, hU0⟩ := hy2
  set W := interior U
  have hyW : y ∈ W := mem_interior_iff_mem_nhds.2 hU
  have hW0 : μ' (W ∩ ((L.G : Set Amb) \ Cr.D j)) = 0 := by
    have := le_antisymm (le_trans (measure_mono interior_subset) hU0) zero_le
    rwa [Measure.restrict_apply isOpen_interior.measurableSet] at this
  have hae : ∀ᵐ v ∂μ', v ∈ W → v ∈ Cr.D j := by
    have hGc : μ' (L.G : Set Amb)ᶜ = 0 := L.carried
    have : μ' ((W ∩ ((L.G : Set Amb) \ Cr.D j)) ∪ (L.G : Set Amb)ᶜ) = 0 :=
      measure_union_null hW0 hGc
    refine measure_mono_null (fun v hv => ?_) this
    have h1 : v ∈ W := by
      by_contra h; exact hv (fun hw => absurd hw h)
    have h2 : v ∉ Cr.D j := fun h => hv (fun _ => h)
    by_cases hvG : v ∈ (L.G : Set Amb)
    · exact Or.inl ⟨h1, hvG, h2⟩
    · exact Or.inr hvG
  -- hence the reflected measure of `D_k` near `-x - y` vanishes
  have mW : Measurable (W.indicator (1 : Amb → ℝ)) := measurable_one.indicator isOpen_interior.measurableSet
  have mDj : Measurable ((Cr.D j).indicator (1 : Amb → ℝ)) := measurable_one.indicator (Cr.measD j)
  have mDk : Measurable ((Cr.D k).indicator (1 : Amb → ℝ)) := measurable_one.indicator (Cr.measD k)
  have mr : Measurable fun v : Amb => -x - v := measurable_const.sub measurable_id
  have hJ : ∫ v, W.indicator (1 : Amb → ℝ) v * (Cr.D k).indicator 1 (-x - v) ∂μ' ≤ 0 := by
    rw [← hI]
    refine integral_mono_ae ?_ ?_ (hae.mono fun v hv => ?_)
    · exact integrable_of_le_bound (mW.mul (mDk.comp mr)).aestronglyMeasurable 1 fun v => by
        rw [abs_of_nonneg (mul_nonneg (ind01 W v).1 (ind01 _ _).1)]
        exact mul_le_one₀ (ind01 W v).2 (ind01 _ _).1 (ind01 _ _).2
    · exact integrable_of_le_bound (mDj.mul (mDk.comp mr)).aestronglyMeasurable 1 fun v => by
        rw [abs_of_nonneg (mul_nonneg (ind01 _ v).1 (ind01 _ _).1)]
        exact mul_le_one₀ (ind01 _ v).2 (ind01 _ _).1 (ind01 _ _).2
    · simp only
      by_cases hvW : v ∈ W
      · rw [indicator_of_mem hvW, indicator_of_mem (hv hvW)]
      · rw [indicator_of_notMem hvW, zero_mul]
        exact mul_nonneg (ind01 _ v).1 (ind01 _ _).1
  have hrefl := L.integral_reflect (L.G.neg_mem hxG)
    (g := fun u => W.indicator 1 (-x - u) * (Cr.D k).indicator 1 u) ((mW.comp mr).mul mDk)
  simp only [sub_sub_cancel] at hrefl
  rw [hrefl] at hJ
  set O := (fun u : Amb => -x - u) ⁻¹' W
  have hO : IsOpen O := isOpen_interior.preimage (continuous_const.sub continuous_id)
  have e : (fun u => W.indicator (1 : Amb → ℝ) (-x - u) * (Cr.D k).indicator 1 u) =
      (O ∩ Cr.D k).indicator 1 := by
    rw [inter_indicator_one]; rfl
  rw [e, integral_indicator_one (hO.measurableSet.inter (Cr.measD k))] at hJ
  have hpos : 0 < μ' (O ∩ Cr.D k) := by
    have := (Measure.mem_support_iff_forall _).1 hz O (hO.mem_nhds (by simpa [O] using hyW))
    rwa [Measure.restrict_apply hO.measurableSet] at this
  have : 0 < μ'.real (O ∩ Cr.D k) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  linarith

end BridgePlan


/-!
# Block `Limit`: `GoodLimit` from what is proved (§3 output)

`goodLimit_exists'` proves the statement of `BridgePlan.goodLimit_existsStatement` from the lowdensity
hypotheses and **one named hypothesis `Regularity38`**, assumed only for the limit group
`theLimitGroup F` built in `Coords.lean` (for an arbitrary limit group with the spectral property
`aperiodic` can fail: an extra coordinate whose frequencies have `o(p)` coefficients on every side is
a free direction of `G`, along which every translation is a common period). It collects the six fields of `GoodLimit` from 3.4–3.7
and the second trace identity of 3.8. Proved and used here: limit group
and spectral property (3.0), cores (3.3), `α` and its range, sizes (3.2), `coreSubTrace`, the first
trace inclusion `traceSub` (`traceSub'`) and `aperiodic` (3.4, `aperiodic'` in `Period.lean`).
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise


namespace BridgePlan

open LowDensity

/-- **Named hypothesis**: the conclusions of 3.4–3.8 for given limit data. -/
structure Regularity38 (F : FailSeq) (L : LimitGroup F) (Cr : LimitCores F L) : Prop where
  regular : ∀ i, IsRegularClosed (rel L.G (Cr.core i))
  nullFrontier : ∀ i, (L.μ : Measure Amb) (Subtype.val '' frontier (rel L.G (Cr.core i))) = 0
  aeD : ∀ i, Cr.D i =ᵐ[(L.μ : Measure Amb)] Cr.core i
  openCore_eq : ∀ i, Subtype.val '' interior (rel L.G (Cr.core i)) = Cr.openCore i
  traceEq : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    Cr.K i + Cr.core j = (L.G : Set Amb) \ (-(Cr.openCore k))

/-- **§3 output**: the statement of `goodLimit_exists`, from the lowdensity hypotheses and the named
hypothesis `Regularity38` (3.4–3.8). -/
theorem goodLimit_exists' (hR : RemovalHyp) (hB : BalanceCoversHyp) (hRE : RunExchangeHyp)
    (hLD : LowDensityHyp) (hSS : SmallSidesHyp) (hT : Limit.T63Hyp) (F : FailSeq)
    (hHT : ∀ F' : FailSeq, ¬ HalfTurn F')
    (hReg : ∀ Cr : LimitCores F (theLimitGroup F), Regularity38 F (theLimitGroup F) Cr) :
    Nonempty (GoodLimit F) := by
  obtain ⟨Cr⟩ := exists_limitCores' hR hB hRE hLD F (hHT F) (theLimitGroup F)
    (theLimitGroup_spectral F)
  have reg := hReg Cr
  obtain ⟨α, hα, hα1, hα2⟩ := exists_alpha hT F
  obtain ⟨sA, sB, sC⟩ := sizes_tendsto' hSS F α hα
  exact ⟨{ L := theLimitGroup F, Cr := Cr, α := α, ratio := hα, α_range := ⟨hα1, hα2⟩,
           sizeA := sA, sizeB := sB, sizeC := sC, spectral := theLimitGroup_spectral F,
           regular := reg.regular, nullFrontier := reg.nullFrontier, aeD := reg.aeD,
           openCore_eq := reg.openCore_eq, aperiodic := fun i g hg h => aperiodic' hRE hLD F Cr i g hg h,
           traceSub := traceSub' Cr, traceEq := reg.traceEq,
           coreSubTrace := core_subset_trace F (theLimitGroup F) Cr }⟩

end BridgePlan
