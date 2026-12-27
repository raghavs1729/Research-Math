import P.Bridge.Limit.Cores
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Block `Limit`: symmetry of `μ`, `L¹` approximation of the sides (3.3, strong form)

* `LimitGroup.map_neg`: `μ` is invariant under `v ↦ −v` (the grid measures are).
* `LimitGroup.integral_reflect`: `∫ g(t − v) dμ(v) = ∫ g dμ` for `t ∈ G`, `g` measurable bounded.
* `exists_approx01`: a continuous `F : Amb → [0,1]` with `∫ |1_D − F| dμ ≤ ε`.
* `tendsto_grid_l1`: for `F ∈ [0,1]`, `E_n |1_{X_i} − F∘φ_n| → ∫ |1_{D_i} − F| dμ`, because
  `|1_X − F| = 1_X (1 − 2F) + F` is linear in `F`. So weak convergence to an indicator is strong
  approximation (source (2) of COMPACTCORE) with no kernel argument.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

namespace LimitGroup

variable {F : FailSeq} (L : LimitGroup F)

theorem map_neg : (L.μ : Measure Amb).map (fun v => -v) = L.μ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map continuous_neg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  set g : C(Amb, ℝ) := ⟨fun v => f (-v), f.continuous.comp continuous_neg⟩
  refine tendsto_nhds_unique (L.equidist g) ((L.equidist f.toContinuousMap).congr fun n => ?_)
  have := F.fact n
  unfold gridAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => by simp [g, map_neg])

/-- Reflection through a point of `G`. -/
theorem integral_reflect {t : Amb} (ht : t ∈ L.G) {g : Amb → ℝ} (hg : Measurable g) :
    ∫ v, g (t - v) ∂(L.μ : Measure Amb) = ∫ v, g v ∂(L.μ : Measure Amb) := by
  have h1 : ∫ v, g (t - v) ∂(L.μ : Measure Amb) = ∫ v, g (t + v) ∂(L.μ : Measure Amb) := by
    conv_lhs => rw [← L.map_neg]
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

end LimitGroup

/-- `L¹` approximation of an indicator by a continuous function with values in `[0,1]`. -/
theorem exists_approx01 {F : FailSeq} (L : LimitGroup F) {D : Set Amb} (hD : MeasurableSet D)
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
theorem abs_ind_sub (c G : ℝ) (hc : c = 0 ∨ c = 1) (hG : 0 ≤ G ∧ G ≤ 1) :
    |c - G| = c * (1 - 2 * G) + G := by
  rcases hc with rfl | rfl
  · rw [zero_sub, abs_neg, abs_of_nonneg hG.1]; ring
  · rw [abs_of_nonneg (by linarith [hG.2])]; ring

/-- **Strong approximation from weak convergence to an indicator.** -/
theorem tendsto_grid_l1 {F : FailSeq} (L : LimitGroup F) (S : (n : ℕ) → Finset (ZMod (F.p n)))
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
      rw [abs_ind_sub 1 (G v) (Or.inr rfl) (hG v)]; ring
    · simp only [indicator_of_notMem hv, G', ContinuousMap.coe_mk]
      rw [abs_ind_sub 0 (G v) (Or.inl rfl) (hG v)]; ring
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
    · rw [abs_ind_sub 1 _ (Or.inr rfl) (hG _)]; simp [G']
    · rw [abs_ind_sub 0 _ (Or.inl rfl) (hG _)]; simp
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]

/-- A limit of grid points lies in the limit group. -/
theorem mem_G_of_tendsto {F : FailSeq} (L : LimitGroup F) (t : (n : ℕ) → ZMod (F.p n)) {t₀ : Amb}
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

end BridgePlan


/-!
# Block `Limit`: pair counts at converging targets (3.3, l.395–399)

`tendsto_pairAvg`: if sides `S_n`, `T_n` converge weakly to `1_{D_S} μ`, `1_{D_T} μ` and
`φ_n(t_n) → t₀`, then `(1/p) #{b ∈ S_n : t_n − b ∈ T_n} → ∫ 1_{D_S}(v) 1_{D_T}(t₀ − v) dμ(v)`.
Replace the two indicators by continuous approximants (`tendsto_grid_l1`), use uniform continuity
for the moving target and equidistribution, and the reflection invariance of `μ`.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

theorem abs_mul_sub_mul_le {a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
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

theorem ind01 (D : Set Amb) (v : Amb) : 0 ≤ D.indicator (1 : Amb → ℝ) v ∧
    D.indicator (1 : Amb → ℝ) v ≤ 1 := by
  by_cases hv : v ∈ D <;> simp [hv]

/-- The limit side of the pair count. -/
theorem integral_pair_approx {F : FailSeq} (L : LimitGroup F) {DS DT : Set Amb}
    (hDS : MeasurableSet DS) (hDT : MeasurableSet DT) (GS GT : C(Amb, ℝ))
    (hGS : ∀ v, 0 ≤ GS v ∧ GS v ≤ 1) (hGT : ∀ v, 0 ≤ GT v ∧ GT v ≤ 1) {t₀ : Amb} (ht : t₀ ∈ L.G) :
    |∫ v, GS v * GT (t₀ - v) ∂(L.μ : Measure Amb) -
      ∫ v, DS.indicator 1 v * DT.indicator 1 (t₀ - v) ∂(L.μ : Measure Amb)| ≤
      ∫ v, |DS.indicator 1 v - GS v| ∂(L.μ : Measure Amb) +
        ∫ v, |DT.indicator 1 v - GT v| ∂(L.μ : Measure Amb) := by
  have mS : Measurable (DS.indicator (1 : Amb → ℝ)) := measurable_one.indicator hDS
  have mT : Measurable (DT.indicator (1 : Amb → ℝ)) := measurable_one.indicator hDT
  have mr : Measurable fun v : Amb => t₀ - v := measurable_const.sub measurable_id
  have i1 : Integrable (fun v => GS v * GT (t₀ - v)) (L.μ : Measure Amb) :=
    integrable_of_le_bound (GS.continuous.measurable.mul (GT.continuous.measurable.comp mr)
      ).aestronglyMeasurable 1 fun v => by
        rw [abs_of_nonneg (mul_nonneg (hGS v).1 (hGT _).1)]
        exact mul_le_one₀ (hGS v).2 (hGT _).1 (hGT _).2
  have i2 : Integrable (fun v => DS.indicator 1 v * DT.indicator 1 (t₀ - v)) (L.μ : Measure Amb) :=
    integrable_of_le_bound (mS.mul (mT.comp mr)).aestronglyMeasurable 1 fun v => by
      rw [abs_of_nonneg (mul_nonneg (ind01 DS v).1 (ind01 DT _).1)]
      exact mul_le_one₀ (ind01 DS v).2 (ind01 DT _).1 (ind01 DT _).2
  have j1 : Integrable (fun v => |DS.indicator 1 v - GS v|) (L.μ : Measure Amb) :=
    integrable_of_le_bound (continuous_abs.measurable.comp (mS.sub GS.continuous.measurable)).aestronglyMeasurable 1
      fun v => by
        rw [abs_abs, abs_le]
        constructor <;> linarith [(ind01 DS v).1, (ind01 DS v).2, (hGS v).1, (hGS v).2]
  have j2 : Integrable (fun v => |DT.indicator 1 (t₀ - v) - GT (t₀ - v)|) (L.μ : Measure Amb) :=
    integrable_of_le_bound (continuous_abs.measurable.comp
      ((mT.comp mr).sub (GT.continuous.measurable.comp mr))).aestronglyMeasurable 1 fun v => by
        rw [abs_abs, abs_le]
        constructor <;> linarith [(ind01 DT (t₀ - v)).1, (ind01 DT (t₀ - v)).2,
          (hGT (t₀ - v)).1, (hGT (t₀ - v)).2]
  rw [← integral_sub i1 i2]
  refine (abs_integral_le_integral_abs).trans ?_
  have hrefl := L.integral_reflect ht (g := fun v => |DT.indicator 1 v - GT v|)
    (continuous_abs.measurable.comp (mT.sub GT.continuous.measurable))
  rw [← hrefl, ← integral_add j1 j2]
  refine integral_mono ((i1.sub i2).abs) (j1.add j2) fun v => ?_
  have := abs_mul_sub_mul_le (hGS v) (hGT (t₀ - v)) (ind01 DS v) (ind01 DT (t₀ - v))
  simp only
  rw [abs_sub_comm (DS.indicator 1 v), abs_sub_comm (DT.indicator 1 (t₀ - v))]
  exact this

/-- **Pair counts converge at converging targets.** -/
theorem tendsto_pairAvg {F : FailSeq} (L : LimitGroup F)
    (S T : (n : ℕ) → Finset (ZMod (F.p n))) {DS DT : Set Amb}
    (hDS : MeasurableSet DS) (hDT : MeasurableSet DT)
    (hwS : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) (S n) f) Uf
      (𝓝 (∫ x in DS, f x ∂(L.μ : Measure Amb))))
    (hwT : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) (T n) f) Uf
      (𝓝 (∫ x in DT, f x ∂(L.μ : Measure Amb))))
    (t : (n : ℕ) → ZMod (F.p n)) {t₀ : Amb} (ht : Tendsto (fun n => L.φ n (t n)) Uf (𝓝 t₀)) :
    Tendsto (fun n => letI := F.fact n; (F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n),
        (if b ∈ S n ∧ t n - b ∈ T n then (1 : ℝ) else 0)) Uf
      (𝓝 (∫ v, DS.indicator 1 v * DT.indicator 1 (t₀ - v) ∂(L.μ : Measure Amb))) := by
  have ht₀ : t₀ ∈ L.G := mem_G_of_tendsto L t ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / 9 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨GS, hGS, eS⟩ := exists_approx01 L hDS hδ0
  obtain ⟨GT, hGT, eT⟩ := exists_approx01 L hDT hδ0
  have lS := (tendsto_order.1 (tendsto_grid_l1 L S hDS hwS GS hGS)).2 _ (lt_add_of_pos_right _ hδ0)
  have lT := (tendsto_order.1 (tendsto_grid_l1 L T hDT hwT GT hGT)).2 _ (lt_add_of_pos_right _ hδ0)
  set H : C(Amb, ℝ) := ⟨fun v => GS v * GT (t₀ - v), by fun_prop⟩
  have lH := (Metric.tendsto_nhds.1 (L.equidist H)) δ hδ0
  obtain ⟨W, hW, hWT⟩ := unif_shift GT hδ0
  have lW : ∀ᶠ n in Uf, L.φ n (t n) - t₀ ∈ W := (by simpa using ht.sub_const t₀ : Tendsto
    (fun n => L.φ n (t n) - t₀) Uf (𝓝 0)) hW
  have hI := integral_pair_approx L hDS hDT GS GT hGS hGT ht₀
  filter_upwards [lS, lT, lH, lW] with n hnS hnT hnH hnW
  have := F.fact n
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
  set φ := L.φ n
  -- the three grid sums
  set P := (F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), (if b ∈ S n ∧ t n - b ∈ T n then (1 : ℝ) else 0)
  set Q := (F.p n : ℝ)⁻¹ * ∑ b : ZMod (F.p n), GS (φ b) * GT (φ (t n) - φ b)
  set A := gridAvg φ Finset.univ H
  have iS : ∀ b : ZMod (F.p n), (if b ∈ S n then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun b => by
    split_ifs <;> simp
  have iT : ∀ b : ZMod (F.p n), (if b ∈ T n then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun b => by
    split_ifs <;> simp
  have hPQ : |P - Q| ≤ (F.p n : ℝ)⁻¹ * ∑ x : ZMod (F.p n),
      |(if x ∈ S n then (1 : ℝ) else 0) - GS (φ x)| + (F.p n : ℝ)⁻¹ * ∑ x : ZMod (F.p n),
      |(if x ∈ T n then (1 : ℝ) else 0) - GT (φ x)| := by
    have e2 : ∑ x : ZMod (F.p n), |(if x ∈ T n then (1 : ℝ) else 0) - GT (φ x)| =
        ∑ b : ZMod (F.p n), |(if t n - b ∈ T n then (1 : ℝ) else 0) - GT (φ (t n) - φ b)| := by
      rw [← (Equiv.subLeft (t n)).sum_comp]
      simp [map_sub]
    rw [e2, ← mul_add, ← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.2 hp)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => ?_)) (inv_pos.2 hp).le
    have e : (if b ∈ S n ∧ t n - b ∈ T n then (1 : ℝ) else 0) =
        (if b ∈ S n then (1 : ℝ) else 0) * (if t n - b ∈ T n then (1 : ℝ) else 0) := by
      by_cases h1 : b ∈ S n <;> by_cases h2 : t n - b ∈ T n <;> simp [h1, h2]
    rw [e]
    exact abs_mul_sub_mul_le (iS b) (iT _) (hGS _) (hGT _)
  have hQA : |Q - A| ≤ δ := by
    simp only [Q, A, gridAvg, H, ContinuousMap.coe_mk]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hp)]
    rw [inv_mul_le_iff₀ hp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => δ) fun b _ => ?_).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hGS _).1]
    have := hWT (t₀ - φ b) (φ (t n) - t₀) hnW
    have e : t₀ - φ b + (φ (t n) - t₀) = φ (t n) - φ b := by abel
    rw [e] at this
    exact (mul_le_of_le_one_left (abs_nonneg _) (hGS _).2).trans this.le
  rw [Real.dist_eq] at hnH ⊢
  have h1 : |P - Q| < 4 * δ := by linarith
  have := abs_sub_le P Q (∫ v, DS.indicator 1 v * DT.indicator 1 (t₀ - v) ∂(L.μ : Measure Amb))
  have := abs_sub_le Q A (∫ v, DS.indicator 1 v * DT.indicator 1 (t₀ - v) ∂(L.μ : Measure Amb))
  have := abs_sub_le A (∫ x, H x ∂(L.μ : Measure Amb))
    (∫ v, DS.indicator 1 v * DT.indicator 1 (t₀ - v) ∂(L.μ : Measure Amb))
  simp only [H, ContinuousMap.coe_mk] at hnH this ⊢
  linarith

end BridgePlan
