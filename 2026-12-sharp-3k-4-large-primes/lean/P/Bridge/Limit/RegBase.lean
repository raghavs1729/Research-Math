import P.Bridge.Limit.Haar
import P.Bridge.Limit.Gain
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Block `Limit`: base facts for 3.5–3.8, copied under `q_` names

Copies (with proofs) of short lemmas of `Indicator.lean`, `Cores.lean`, `Pairs.lean`, `Period.lean`
used by the regularity files. They keep the import chain short.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

theorem q_integrable_of_le_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hg (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem q_abs_mul_sub_mul_le {a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) : |a * b - c * d| ≤ |a - c| + |b - d| := by
  have e : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  rw [e]
  calc |(a - c) * b + c * (b - d)| ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * b + c * |b - d| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
    _ ≤ |a - c| * 1 + 1 * |b - d| := by
        gcongr
        · exact hb.2
        · exact hc.2
    _ = |a - c| + |b - d| := by ring

theorem q_ind01 (D : Set Amb) (v : Amb) : 0 ≤ D.indicator (1 : Amb → ℝ) v ∧
    D.indicator (1 : Amb → ℝ) v ≤ 1 := by
  by_cases hv : v ∈ D <;> simp [hv]

/-- `L¹` approximation of an indicator by a continuous function with values in `[0,1]`. -/
theorem q_exists_approx01 {F : FailSeq} (L : LimitGroup F) {D : Set Amb} (hD : MeasurableSet D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : C(Amb, ℝ), (∀ v, 0 ≤ G v ∧ G v ≤ 1) ∧
      ∫ v, |D.indicator 1 v - G v| ∂(L.μ : Measure Amb) ≤ ε := by
  have hi : Integrable (D.indicator (1 : Amb → ℝ)) (L.μ : Measure Amb) :=
    (integrable_const (1 : ℝ)).indicator hD
  obtain ⟨g, hg, -⟩ := MeasureTheory.Integrable.exists_boundedContinuous_integral_sub_le hi hε
  refine ⟨⟨fun v => max 0 (min 1 (g v)), by fun_prop⟩, fun v => by
    simp only [ContinuousMap.coe_mk]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, le_trans (integral_mono_of_nonneg
      (Eventually.of_forall fun v => abs_nonneg _) ?_ (Eventually.of_forall fun v => ?_)) hg⟩
  · exact (BoundedContinuousFunction.integrable _ g |>.sub hi |>.norm).congr
      (Eventually.of_forall fun v => by simp [Real.norm_eq_abs, abs_sub_comm])
  · simp only [ContinuousMap.coe_mk, Real.norm_eq_abs]
    by_cases hv : v ∈ D
    · simp only [indicator_of_mem hv, Pi.one_apply]
      rcases le_total (g v) 1 with h | h
      · rw [min_eq_right h]
        rcases le_total 0 (g v) with h' | h'
        · rw [max_eq_right h']
        · rw [max_eq_left h']; rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_left h, max_eq_right zero_le_one]; simp
    · simp only [indicator_of_notMem hv, zero_sub, abs_neg]
      rcases le_total (g v) 1 with h | h
      · rw [min_eq_right h]
        rcases le_total 0 (g v) with h' | h'
        · rw [max_eq_right h']
        · rw [max_eq_left h']; simp
      · rw [min_eq_left h, max_eq_right zero_le_one, abs_one, abs_of_nonneg (by linarith)]; exact h

/-- `|1_X − G| = 1_X (1 − 2G) + G` for `G ∈ [0,1]`. -/
theorem q_abs_ind_sub (c G : ℝ) (hc : c = 0 ∨ c = 1) (hG : 0 ≤ G ∧ G ≤ 1) :
    |c - G| = c * (1 - 2 * G) + G := by
  rcases hc with rfl | rfl
  · rw [zero_sub, abs_neg, abs_of_nonneg hG.1]; ring
  · rw [abs_of_nonneg (by linarith [hG.2])]; ring

/-- **Strong approximation from weak convergence to an indicator.** -/
theorem q_tendsto_grid_l1 {F : FailSeq} (L : LimitGroup F) (S : (n : ℕ) → Finset (ZMod (F.p n)))
    {D : Set Amb} (hD : MeasurableSet D)
    (hw : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) (S n) f) Uf
      (𝓝 (∫ x in D, f x ∂(L.μ : Measure Amb))))
    (G : C(Amb, ℝ)) (hG : ∀ v, 0 ≤ G v ∧ G v ≤ 1) :
    Tendsto (fun n => letI := F.fact n; (F.p n : ℝ)⁻¹ * ∑ x : ZMod (F.p n),
        |(if x ∈ S n then (1 : ℝ) else 0) - G (L.φ n x)|) Uf
      (𝓝 (∫ v, |D.indicator 1 v - G v| ∂(L.μ : Measure Amb))) := by
  set G' : C(Amb, ℝ) := ⟨fun v => 1 - 2 * G v, by fun_prop⟩
  have hlim := (hw G').add (L.equidist G)
  have hval : ∫ x in D, G' x ∂(L.μ : Measure Amb) + ∫ x, G x ∂(L.μ : Measure Amb) =
      ∫ v, |D.indicator 1 v - G v| ∂(L.μ : Measure Amb) := by
    have i1 : Integrable (fun v => D.indicator (fun v => G' v) v) (L.μ : Measure Amb) :=
      ((BoundedContinuousFunction.mkOfCompact G').integrable _).indicator hD
    have i2 : Integrable (fun v => G v) (L.μ : Measure Amb) :=
      (BoundedContinuousFunction.mkOfCompact G).integrable _
    rw [← integral_indicator hD, ← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ D
    · simp only [indicator_of_mem hv, Pi.one_apply, G', ContinuousMap.coe_mk]
      rw [q_abs_ind_sub 1 (G v) (Or.inr rfl) (hG v)]; ring
    · simp only [indicator_of_notMem hv, G', ContinuousMap.coe_mk]
      rw [q_abs_ind_sub 0 (G v) (Or.inl rfl) (hG v)]; ring
  rw [← hval]
  refine hlim.congr fun n => ?_
  have := F.fact n
  unfold gridAvg
  rw [← mul_add]
  congr 1
  have e : ∀ x : ZMod (F.p n), |(if x ∈ S n then (1 : ℝ) else 0) - G (L.φ n x)| =
      (if x ∈ S n then G' (L.φ n x) else 0) + G (L.φ n x) := by
    intro x
    split_ifs with hx
    · rw [q_abs_ind_sub 1 _ (Or.inr rfl) (hG _)]; simp [G']
    · rw [q_abs_ind_sub 0 _ (Or.inl rfl) (hG _)]; simp
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]

/-- A limit of grid points lies in the limit group. -/
theorem q_mem_G_of_tendsto {F : FailSeq} (L : LimitGroup F) (t : (n : ℕ) → ZMod (F.p n)) {t₀ : Amb}
    (ht : Tendsto (fun n => L.φ n (t n)) Uf (𝓝 t₀)) : t₀ ∈ L.G := by
  by_contra h
  have hU : IsOpen (L.G : Set Amb)ᶜ := L.closed.isOpen_compl
  obtain ⟨U, hU0, hUo, hxU⟩ : ∃ U, U ∈ 𝓝 t₀ ∧ IsOpen U ∧ closure U ⊆ (L.G : Set Amb)ᶜ := by
    obtain ⟨V, hV, hVc, hVs⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds h)
    exact ⟨interior V, interior_mem_nhds.2 hV, isOpen_interior,
      (closure_minimal interior_subset hVc).trans hVs⟩
  have h1 := L.hausdorff (closure U)ᶜ isClosed_closure.isOpen_compl
    (fun x hx hxU' => hxU hxU' hx)
  have h2 := ht hU0
  have : ∀ᶠ _n in Uf, False := by
    filter_upwards [h1, h2] with n hn hn'
    exact hn ⟨t n, rfl⟩ (subset_closure hn')
  exact Uf_false this

theorem q_gridAvg_add_compl {p : ℕ} [Fact p.Prime] (φ : ZMod p →+ Amb) (S : Finset (ZMod p))
    (f : C(Amb, ℝ)) : gridAvg φ S f + gridAvg φ (Finset.univ \ S) f = gridAvg φ Finset.univ f := by
  unfold gridAvg
  rw [← mul_add, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]

theorem q_gridAvg_one {p : ℕ} [Fact p.Prime] (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) :
    gridAvg φ S (1 : C(Amb, ℝ)) = (S.card : ℝ) / p := by
  unfold gridAvg; simp [div_eq_inv_mul]

namespace LimitGroup

variable {F : FailSeq} (L : LimitGroup F)

theorem q_map_neg : (L.μ : Measure Amb).map (fun v => -v) = L.μ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map continuous_neg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  set g : C(Amb, ℝ) := ⟨fun v => f (-v), f.continuous.comp continuous_neg⟩
  refine tendsto_nhds_unique (L.equidist g) ((L.equidist f.toContinuousMap).congr fun n => ?_)
  have := F.fact n
  unfold gridAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => by simp [g, map_neg])

/-- Reflection through a point of `G`. -/
theorem q_integral_reflect {t : Amb} (ht : t ∈ L.G) {g : Amb → ℝ} (hg : Measurable g) :
    ∫ v, g (t - v) ∂(L.μ : Measure Amb) = ∫ v, g v ∂(L.μ : Measure Amb) := by
  have h1 : ∫ v, g (t - v) ∂(L.μ : Measure Amb) = ∫ v, g (t + v) ∂(L.μ : Measure Amb) := by
    conv_lhs => rw [← L.q_map_neg]
    have := integral_map (μ := (L.μ : Measure Amb)) (φ := fun v : Amb => -v)
      continuous_neg.measurable.aemeasurable (f := fun v => g (t - v))
      (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    rw [this]
    simp [sub_eq_add_neg]
  rw [h1]
  have h2 := L.invariant t ht
  conv_rhs => rw [← h2]
  rw [integral_map (measurable_add_const _).aemeasurable hg.aestronglyMeasurable]
  simp [add_comm]

/-- Translation invariance in the form `μ(g + A) = μ(A)`. -/
theorem q_measure_vadd {g : Amb} (hg : g ∈ L.G) {A : Set Amb} (hA : MeasurableSet A) :
    (L.μ : Measure Amb) ((fun x => g + x) '' A) = (L.μ : Measure Amb) A := by
  have h := L.invariant (-g) (L.G.neg_mem hg)
  have e : (fun x => g + x) '' A = (fun x => x + -g) ⁻¹' A := by
    ext x; simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa [add_comm] using ha
    · intro hx; exact ⟨x + -g, hx, by abel⟩
  rw [e, ← Measure.map_apply (measurable_add_const _) hA, h]

/-- The limit measure charges every neighbourhood of `0`. -/
theorem q_measure_pos {U : Set Amb} (hU : U ∈ 𝓝 (0 : Amb)) : 0 < (L.μ : Measure Amb) U := by
  set W := interior U
  have hW0 : (0 : Amb) ∈ W := mem_interior_iff_mem_nhds.2 hU
  have hGc : IsCompact (L.G : Set Amb) := L.closed.isCompact
  obtain ⟨t, ht⟩ := hGc.elim_finite_subcover (fun g : L.G => (fun x => (g : Amb) + x) '' W)
    (fun g => isOpenMap_add_left (g : Amb) W isOpen_interior)
    (fun g hg => mem_iUnion.2 ⟨⟨g, hg⟩, 0, hW0, add_zero g⟩)
  have hG1 : (L.μ : Measure Amb) (L.G : Set Amb) = 1 := by
    have := L.carried
    rw [measure_compl L.closed.measurableSet (measure_ne_top _ _), measure_univ] at this
    have h2 := prob_le_one (μ := (L.μ : Measure Amb)) (s := (L.G : Set Amb))
    exact le_antisymm h2 (by
      by_contra hlt; push Not at hlt
      have : (1 : ℝ≥0∞) - (L.μ : Measure Amb) (L.G : Set Amb) ≠ 0 := by
        exact (tsub_pos_of_lt hlt).ne'
      exact this ‹_›)
  by_contra h0
  push Not at h0
  have hW : (L.μ : Measure Amb) W = 0 := le_antisymm (le_trans (measure_mono interior_subset) h0) zero_le
  have : (L.μ : Measure Amb) (L.G : Set Amb) ≤ 0 := by
    calc (L.μ : Measure Amb) (L.G : Set Amb)
        ≤ (L.μ : Measure Amb) (⋃ g ∈ t, (fun x => (g : Amb) + x) '' W) := measure_mono ht
      _ ≤ ∑ g ∈ t, (L.μ : Measure Amb) ((fun x => (g : Amb) + x) '' W) := measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun g _ => by
          rw [L.q_measure_vadd g.2 isOpen_interior.measurableSet, hW]
  rw [hG1] at this
  exact absurd this (by norm_num)

/-- Shift invariance for measurable functions. -/
theorem q_integral_sub_shift {g : Amb} (hg : g ∈ L.G) {f : Amb → ℝ} (hf : Measurable f) :
    ∫ v, f (v - g) ∂(L.μ : Measure Amb) = ∫ v, f v ∂(L.μ : Measure Amb) := by
  have h := L.invariant (-g) (L.G.neg_mem hg)
  conv_rhs => rw [← h]
  rw [integral_map (measurable_add_const _).aemeasurable hf.aestronglyMeasurable]
  simp [sub_eq_add_neg]

/-- A grid sequence converging to a point of `G`. -/
theorem q_exists_grid_seq {g : Amb} (hg : g ∈ L.G) :
    ∃ z : (n : ℕ) → ZMod (F.p n), Tendsto (fun n => L.φ n (z n)) Uf (𝓝 g) := by
  classical
  have hgl : g ∈ limSet (fun n => Set.range (L.φ n)) := fun U hU => by
    filter_upwards [L.dense (interior U) isOpen_interior
      ⟨g, mem_interior_iff_mem_nhds.2 hU, hg⟩] with n hn
    exact hn.mono (inter_subset_inter_left _ interior_subset)
  obtain ⟨s, hs, hst⟩ := exists_seq_of_mem_limSet hgl
  let z : (n : ℕ) → ZMod (F.p n) := fun n => if h : s n ∈ Set.range (L.φ n) then h.choose else 0
  have hz : ∀ᶠ n in Uf, L.φ n (z n) = s n := by
    filter_upwards [hs] with n hn
    simp only [z, dif_pos hn]
    exact hn.choose_spec
  exact ⟨z, hst.congr' (hz.mono fun n h => h.symm)⟩

end LimitGroup

/-- Weak convergence of the negated sides. -/
theorem q_weak_neg {F : FailSeq} (L : LimitGroup F) (S : (n : ℕ) → Finset (ZMod (F.p n)))
    {D : Set Amb} (hD : MeasurableSet D)
    (hw : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) (S n) f) Uf
      (𝓝 (∫ x in D, f x ∂(L.μ : Measure Amb)))) :
    ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) ((S n).image fun x => -x) f) Uf
      (𝓝 (∫ x in -D, f x ∂(L.μ : Measure Amb))) := by
  intro f
  set f' : C(Amb, ℝ) := ⟨fun v => f (-v), f.continuous.comp continuous_neg⟩
  have hval : ∫ x in D, f' x ∂(L.μ : Measure Amb) = ∫ x in -D, f x ∂(L.μ : Measure Amb) := by
    rw [← integral_indicator hD, ← integral_indicator hD.neg]
    conv_rhs => rw [← L.q_map_neg]
    rw [integral_map continuous_neg.measurable.aemeasurable
      ((f.continuous.measurable.indicator hD.neg).aestronglyMeasurable)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    by_cases hv : v ∈ D
    · rw [indicator_of_mem hv, indicator_of_mem (by simpa using hv)]; rfl
    · rw [indicator_of_notMem hv, indicator_of_notMem (by simpa using hv)]
  rw [← hval]
  refine (hw f').congr fun n => ?_
  have := F.fact n
  unfold gridAvg
  congr 1
  rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
  simp [f', map_neg]

end BridgePlan
