import P.Bridge.Limit.RegBase
import P.Bridge.Limit.FirstExit
/-!
# Block `Limit`: grid sets with an indicator limit (3.5–3.7, l.411–460)

`IndLim L S D`: the normalized counting measures of the grid sets `S n` tend weakly to `1_D μ`. Weak
convergence to an indicator is automatically `L¹`-strong (`q_tendsto_grid_l1`), so the class is closed
under intersections, complements, unions, translations by converging grid shifts, and hence under
`spill` (`IndLim.spill`). Densities converge (`IndLim.card`).
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

variable {F : FailSeq} {L : LimitGroup F}

/-- The grid sets `S n` have the limit density `1_D`. -/
structure IndLim (L : LimitGroup F) (S : (n : ℕ) → Finset (ZMod (F.p n))) (D : Set Amb) : Prop where
  meas : MeasurableSet D
  weak : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) (S n) f) Uf
    (𝓝 (∫ x in D, f x ∂(L.μ : Measure Amb)))

theorem LimitCores.indLim (Cr : LimitCores F L) (i : Fin 3) : IndLim L (F.X i) (Cr.D i) :=
  ⟨Cr.measD i, Cr.weak i⟩

/-- The normalized grid `L¹` distance of `1_S` and `G`. -/
noncomputable def gridL1 (L : LimitGroup F) (n : ℕ) (S : Finset (ZMod (F.p n))) (G : C(Amb, ℝ)) : ℝ :=
  letI := F.fact n
  (F.p n : ℝ)⁻¹ * ∑ x : ZMod (F.p n), |(if x ∈ S then (1 : ℝ) else 0) - G (L.φ n x)|

theorem integrable_cont (f : C(Amb, ℝ)) : Integrable (fun v => f v) (L.μ : Measure Amb) :=
  (BoundedContinuousFunction.mkOfCompact f).integrable _

theorem integrable_ind_sub {D : Set Amb} (hD : MeasurableSet D) (G : C(Amb, ℝ)) :
    Integrable (fun v => |D.indicator (1 : Amb → ℝ) v - G v|) (L.μ : Measure Amb) :=
  (((integrable_const (1 : ℝ)).indicator hD).sub (integrable_cont G)).abs

namespace IndLim

variable {S T : (n : ℕ) → Finset (ZMod (F.p n))} {D E : Set Amb}

theorem approx (h : IndLim L S D) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : C(Amb, ℝ), (∀ v, 0 ≤ G v ∧ G v ≤ 1) ∧
      ∫ v, |D.indicator 1 v - G v| ∂(L.μ : Measure Amb) ≤ ε ∧ ∀ᶠ n in Uf, gridL1 L n (S n) G ≤ ε := by
  obtain ⟨G, hG, hI⟩ := q_exists_approx01 L h.meas (half_pos hε)
  refine ⟨G, hG, by linarith, ?_⟩
  have := (tendsto_order.1 (q_tendsto_grid_l1 L S h.meas h.weak G hG)).2 ε (by linarith)
  filter_upwards [this] with n hn
  exact hn.le

/-- Bounded test functions against an `L¹` approximation, on the grid. -/
theorem _root_.BridgePlan.grid_test_le (n : ℕ) (S : Finset (ZMod (F.p n))) (G f : C(Amb, ℝ)) {M : ℝ}
    (hM : ∀ v, |f v| ≤ M) :
    |gridAvg (L.φ n) S f - (letI := F.fact n; gridAvg (L.φ n) Finset.univ (G * f))| ≤
      M * gridL1 L n S G := by
  have := F.fact n
  have hp := F.p_pos n
  unfold gridAvg gridL1
  have e : ∑ x ∈ S, f (L.φ n x) = ∑ x : ZMod (F.p n), (if x ∈ S then (1 : ℝ) else 0) * f (L.φ n x) := by
    simp [Finset.sum_ite_mem]
  rw [e, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hp), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hp).le
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [mul_apply, ← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)

theorem _root_.BridgePlan.int_test_le (hD : MeasurableSet D) (G f : C(Amb, ℝ)) {M : ℝ}
    (hM : ∀ v, |f v| ≤ M) :
    |∫ v in D, f v ∂(L.μ : Measure Amb) - ∫ v, (G * f) v ∂(L.μ : Measure Amb)| ≤
      M * ∫ v, |D.indicator 1 v - G v| ∂(L.μ : Measure Amb) := by
  have i1 : Integrable (fun v => D.indicator (fun v => f v) v) (L.μ : Measure Amb) :=
    (integrable_cont f).indicator hD
  rw [← integral_indicator hD, ← integral_sub i1 (integrable_cont (G * f)), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (i1.sub (integrable_cont (G * f))).abs
    ((integrable_ind_sub hD G).const_mul M) fun v => ?_)
  simp only [mul_apply]
  have e : D.indicator (fun v => f v) v = D.indicator 1 v * f v := by
    by_cases hv : v ∈ D <;> simp [hv]
  rw [e, ← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)

/-- The `L¹` criterion. -/
theorem of_approx (hD : MeasurableSet D) (h : ∀ ε > 0, ∃ G : C(Amb, ℝ),
      ∫ v, |D.indicator 1 v - G v| ∂(L.μ : Measure Amb) ≤ ε ∧ ∀ᶠ n in Uf, gridL1 L n (S n) G ≤ ε) :
    IndLim L S D := by
  refine ⟨hD, fun f => ?_⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ v, |f v| ≤ M :=
    ⟨‖f‖ + 1, by positivity, fun v => by
      have := f.norm_coe_le_norm v; rw [Real.norm_eq_abs] at this; linarith⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G, hG, hGn⟩ := h (ε / (4 * M)) (by positivity)
  have h3 := Metric.tendsto_nhds.1 (L.equidist (G * f)) (ε / 4) (by linarith)
  have h1 := int_test_le (L := L) hD G f hM
  have hc : M * (ε / (4 * M)) = ε / 4 := by field_simp
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hG hM0.le)
  rw [hc] at h1'
  filter_upwards [hGn, h3] with n hn hn3
  have h2 := (grid_test_le (L := L) n (S n) G f hM).trans (mul_le_mul_of_nonneg_left hn hM0.le)
  rw [hc] at h2
  rw [Real.dist_eq] at hn3 ⊢
  rw [abs_le] at h1' h2
  rw [abs_lt] at hn3 ⊢
  constructor <;> linarith [h1'.1, h1'.2, h2.1, h2.2, hn3.1, hn3.2]

theorem congr_ae (h : IndLim L S D) (hE : MeasurableSet E) (hDE : D =ᵐ[(L.μ : Measure Amb)] E) :
    IndLim L S E := ⟨hE, fun f => by rw [← setIntegral_congr_set hDE]; exact h.weak f⟩

theorem inter (hS : IndLim L S D) (hT : IndLim L T E) : IndLim L (fun n => S n ∩ T n) (D ∩ E) := by
  refine of_approx (hS.meas.inter hT.meas) fun ε hε => ?_
  obtain ⟨G, hG, iG, eG⟩ := hS.approx (half_pos hε)
  obtain ⟨H, hH, iH, eH⟩ := hT.approx (half_pos hε)
  refine ⟨G * H, ?_, ?_⟩
  · have := integral_mono (integrable_ind_sub (L := L) (hS.meas.inter hT.meas) (G * H))
      ((integrable_ind_sub (L := L) hS.meas G).add (integrable_ind_sub (L := L) hT.meas H))
      (fun v => by
        have e : (D ∩ E).indicator (1 : Amb → ℝ) v = D.indicator 1 v * E.indicator 1 v := by
          rw [inter_indicator_one]; rfl
        simp only [Pi.add_apply, mul_apply]
        rw [e]
        exact q_abs_mul_sub_mul_le (q_ind01 D v) (q_ind01 E v) (hG v) (hH v))
    rw [integral_add' (integrable_ind_sub hS.meas G) (integrable_ind_sub hT.meas H)] at this
    linarith
  · filter_upwards [eG, eH] with n h1 h2
    have := F.fact n
    have hp := F.p_pos n
    refine le_trans ?_ (show gridL1 L n (S n) G + gridL1 L n (T n) H ≤ ε by linarith)
    unfold gridL1
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_pos.2 hp).le
    have e : (if x ∈ S n ∩ T n then (1 : ℝ) else 0) =
        (if x ∈ S n then (1 : ℝ) else 0) * (if x ∈ T n then (1 : ℝ) else 0) := by
      by_cases h1 : x ∈ S n <;> by_cases h2 : x ∈ T n <;> simp [h1, h2]
    rw [e, mul_apply]
    exact q_abs_mul_sub_mul_le (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) (hG _) (hH _)

theorem compl (hS : IndLim L S D) :
    IndLim L (fun n => letI := F.fact n; Finset.univ \ S n) Dᶜ := by
  refine ⟨hS.meas.compl, fun f => ?_⟩
  have e : ∫ x in Dᶜ, f x ∂(L.μ : Measure Amb) =
      ∫ x, f x ∂(L.μ : Measure Amb) - ∫ x in D, f x ∂(L.μ : Measure Amb) := by
    rw [← integral_add_compl hS.meas (integrable_cont (L := L) f)]; ring
  rw [e]
  refine ((L.equidist f).sub (hS.weak f)).congr fun n => ?_
  have := F.fact n
  rw [← q_gridAvg_add_compl (L.φ n) (S n) f]; ring

theorem union (hS : IndLim L S D) (hT : IndLim L T E) : IndLim L (fun n => S n ∪ T n) (D ∪ E) := by
  have h := (hS.compl.inter hT.compl).compl
  rw [← compl_union, compl_compl] at h
  convert h using 2 with n
  have := F.fact n
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
  tauto

theorem empty : IndLim L (fun _ => ∅) ∅ :=
  ⟨MeasurableSet.empty, fun f => by simp [gridAvg]⟩

/-- Translation by a converging grid shift. -/
theorem shift (hS : IndLim L S D) (z : (n : ℕ) → ZMod (F.p n)) {g : Amb}
    (hz : Tendsto (fun n => L.φ n (z n)) Uf (𝓝 g)) :
    IndLim L (fun n => (S n).image fun x => x + z n) {v | v - g ∈ D} := by
  have hg : g ∈ L.G := q_mem_G_of_tendsto L z hz
  have hm : MeasurableSet {v | v - g ∈ D} := measurable_sub_const g hS.meas
  refine ⟨hm, fun f => ?_⟩
  set f' : C(Amb, ℝ) := ⟨fun v => f (v + g), by fun_prop⟩
  have e : ∫ v in {v | v - g ∈ D}, f v ∂(L.μ : Measure Amb) = ∫ v in D, f' v ∂(L.μ : Measure Amb) := by
    have hmeas : Measurable (D.indicator fun v => f' v) := f'.continuous.measurable.indicator hS.meas
    rw [← integral_indicator hm, ← integral_indicator hS.meas, ← L.q_integral_sub_shift hg hmeas]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hv : v - g ∈ D
    · simp only
      rw [indicator_of_mem (show v ∈ {v | v - g ∈ D} from hv), indicator_of_mem hv]
      simp [f']
    · simp only
      rw [indicator_of_notMem (show v ∉ {v | v - g ∈ D} from hv), indicator_of_notMem hv]
  rw [e]
  have h0 : Tendsto (fun n => gridAvg (L.φ n) ((S n).image fun x => x + z n) f -
      gridAvg (L.φ n) (S n) f') Uf (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨W, hW, hWf⟩ := unif_shift f (half_pos hε)
    have hW' : ∀ᶠ n in Uf, L.φ n (z n) - g ∈ W := (by simpa using hz.sub_const g : Tendsto
      (fun n => L.φ n (z n) - g) Uf (𝓝 0)) hW
    filter_upwards [hW'] with n hn
    have := F.fact n
    have hp := F.p_pos n
    rw [dist_zero_right, Real.norm_eq_abs]
    unfold gridAvg
    rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h), ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (inv_pos.2 hp)]
    have hb : ∑ x ∈ S n, |f (L.φ n (x + z n)) - f' (L.φ n x)| ≤ (F.p n : ℝ) * (ε / 2) := by
      calc _ ≤ ∑ _x ∈ S n, ε / 2 := Finset.sum_le_sum fun x _ => by
            have := hWf (L.φ n x + g) _ hn
            rw [show L.φ n x + g + (L.φ n (z n) - g) = L.φ n (x + z n) by rw [map_add]; abel] at this
            exact this.le
        _ = (S n).card * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (lim_card_le _) (by linarith)
    calc _ ≤ (F.p n : ℝ)⁻¹ * ((F.p n : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hb) (inv_pos.2 hp).le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have := h0.add (hS.weak f')
  simpa using this

/-- Densities converge. -/
theorem card (hS : IndLim L S D) :
    Tendsto (fun n => ((S n).card : ℝ) / F.p n) Uf (𝓝 ((L.μ : Measure Amb).real D)) := by
  have h := hS.weak 1
  simp only [one_apply, integral_const, smul_eq_mul, mul_one] at h
  rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, ← measureReal_def] at h
  refine h.congr fun n => ?_
  have := F.fact n
  exact q_gridAvg_one _ _

/-- Finite unions of translates. -/
theorem biUnion_shift {ι : Type*} (hS : IndLim L S D) (P : Finset ι)
    (z : ι → (n : ℕ) → ZMod (F.p n)) (g : ι → Amb)
    (hz : ∀ i ∈ P, Tendsto (fun n => L.φ n (z i n)) Uf (𝓝 (g i))) :
    IndLim L (fun n => P.biUnion fun i => (S n).image fun x => x + z i n)
      (⋃ i ∈ P, {v | v - g i ∈ D}) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using empty (L := L)
  | insert i P _ ih =>
    have h1 := (hS.shift (z i) (hz i (Finset.mem_insert_self i P))).union
      (ih fun j hj => hz j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.biUnion_insert, Finset.set_biUnion_insert] using h1

/-- Spills have the limit `Dᶜ ∩ ⋃ (D + g_i)`. -/
theorem spill {ι : Type*} (hS : IndLim L S D) (P : Finset ι)
    (z : ι → (n : ℕ) → ZMod (F.p n)) (g : ι → Amb)
    (hz : ∀ i ∈ P, Tendsto (fun n => L.φ n (z i n)) Uf (𝓝 (g i))) :
    IndLim L (fun n => @spill _ (F.fact n) ι (S n) P fun i => z i n)
      (Dᶜ ∩ ⋃ i ∈ P, {v | v - g i ∈ D}) := by
  classical
  have h := hS.compl.inter (hS.biUnion_shift P z g hz)
  convert h using 2 with n
  have := F.fact n
  ext x
  simp only [BridgePlan.spill, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image]
  refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ => ?_
  exact ⟨fun h => ⟨_, h, by ring⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

end IndLim

end BridgePlan


/-!
# Block `Limit`: supports, finite covers by small translates, transfer of defects (3.6–3.7, l.424–460)

`Supp L E` is the support of `1_E μ`. The defect of `E` is `μ(Supp E ∖ E)`.

* `thin`: if the defect of `E` vanishes, unions of small translates of `E` add at most `ε`.
* `cover`: finitely many small translates of `E` cover `Supp E` up to `ε` (no density or continuity
  argument: a union of nearly maximal measure absorbs every small translate; then Fubini).
* `noDefect_transfer`: a finite first-exit inequality `|spill S₂| ≤ 2|spill S₁|` between grid sets with
  limits `E₂`, `E₁` turns "no defect of `E₁`" into "no defect of `E₂`".
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

variable {F : FailSeq} (L : LimitGroup F)

/-- The support of `1_E μ`. -/
noncomputable def Supp (E : Set Amb) : Set Amb := ((L.μ : Measure Amb).restrict E).support

theorem isClosed_Supp (E : Set Amb) : IsClosed (Supp L E) := Measure.isClosed_support

theorem measure_diff_Supp (E : Set Amb) : (L.μ : Measure Amb) (E \ Supp L E) = 0 := by
  have h := Measure.measure_compl_support (μ := (L.μ : Measure Amb).restrict E)
  change (L.μ : Measure Amb).restrict E (Supp L E)ᶜ = 0 at h
  rw [Measure.restrict_apply (isClosed_Supp L E).isOpen_compl.measurableSet] at h
  rwa [sdiff_eq, inter_comm]

theorem mem_Supp {E : Set Amb} {x : Amb} (hx : x ∈ Supp L E) {U : Set Amb} (hU : IsOpen U)
    (hxU : x ∈ U) : 0 < (L.μ : Measure Amb) (U ∩ E) := by
  have := (Measure.mem_support_iff_forall x).1 hx U (hU.mem_nhds hxU)
  rwa [Measure.restrict_apply hU.measurableSet] at this

theorem Supp_subset_G (E : Set Amb) : Supp L E ⊆ L.G := by
  refine Measure.support_subset_of_isClosed L.closed ?_
  have : (L.μ : Measure Amb).restrict E (L.G : Set Amb)ᶜ = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans L.carried.le) zero_le
  exact this

theorem measure_preimage_sub {g : Amb} (hg : g ∈ L.G) {A : Set Amb} (hA : MeasurableSet A) :
    (L.μ : Measure Amb) {v | v - g ∈ A} = (L.μ : Measure Amb) A := by
  have h := L.invariant (-g) (L.G.neg_mem hg)
  conv_rhs => rw [← h, Measure.map_apply (measurable_add_const _) hA]
  simp only [← sub_eq_add_neg]; rfl

theorem measure_preimage_reflect {x : Amb} (hx : x ∈ L.G) {A : Set Amb} (hA : MeasurableSet A) :
    (L.μ : Measure Amb) {g | x - g ∈ A} = (L.μ : Measure Amb) A := by
  have hB : MeasurableSet {v : Amb | -v ∈ A} := measurable_neg hA
  have h1 : (L.μ : Measure Amb) {v : Amb | -v ∈ A} = (L.μ : Measure Amb) A := by
    conv_rhs => rw [← L.q_map_neg, Measure.map_apply measurable_neg hA]
    rfl
  rw [← h1, ← measure_preimage_sub L hx hB]
  simp only [mem_ofPred_eq, neg_sub]

/-- Unions of small translates of a set without defect are thin outside it. -/
theorem thin {ι : Type*} {E : Set Amb} (hE : MeasurableSet E)
    (hdef : (L.μ : Measure Amb) (Supp L E \ E) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (0 : Amb), ∀ (P : Finset ι) (g : ι → Amb), (∀ i ∈ P, g i ∈ L.G ∧ g i ∈ V) →
      (L.μ : Measure Amb).real (Eᶜ ∩ ⋃ i ∈ P, {v | v - g i ∈ E}) ≤ ε := by
  set μ' : Measure Amb := (L.μ : Measure Amb)
  set Y := Supp L E
  have hY : IsClosed Y := isClosed_Supp L E
  obtain ⟨O, hYO, hO, hOμ⟩ := Y.exists_isOpen_lt_add (measure_ne_top μ' Y)
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  obtain ⟨V, hV, hVO⟩ := compact_open_separated_add_right hY.isCompact hO hYO
  refine ⟨V, hV, fun P g hg => ?_⟩
  have hsub : Eᶜ ∩ ⋃ i ∈ P, {v | v - g i ∈ E} ⊆
      (O \ Y) ∪ ((Y \ E) ∪ ⋃ i ∈ P, {v | v - g i ∈ E \ Y}) := by
    rintro v ⟨hvE, hv⟩
    simp only [mem_iUnion, exists_prop] at hv
    obtain ⟨i, hi, hvi⟩ := hv
    by_cases h1 : v - g i ∈ Y
    · by_cases h2 : v ∈ Y
      · exact Or.inr (Or.inl ⟨h2, hvE⟩)
      · refine Or.inl ⟨hVO ⟨v - g i, h1, g i, (hg i hi).2, by simp⟩, h2⟩
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, hi, hvi, h1⟩))
  have hnull : μ' ((Y \ E) ∪ ⋃ i ∈ P, {v | v - g i ∈ E \ Y}) = 0 := by
    refine measure_union_null hdef ((measure_biUnion_null_iff P.countable_toSet).2 fun i hi => ?_)
    rw [measure_preimage_sub L (hg i hi).1 (hE.diff hY.measurableSet)]
    exact measure_diff_Supp L E
  have hOY : μ' (O \ Y) ≤ ENNReal.ofReal ε := by
    rw [measure_sdiff hYO hY.nullMeasurableSet (measure_ne_top _ _)]
    exact tsub_le_iff_left.2 hOμ.le
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  calc μ' _ ≤ μ' (O \ Y) + μ' ((Y \ E) ∪ ⋃ i ∈ P, {v | v - g i ∈ E \ Y}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ε := by rw [hnull, add_zero]; exact hOY

/-- If a measurable `W` absorbs every small translate of `E`, it contains `Supp E` up to a null set. -/
theorem absorb {E W V : Set Amb} (hE : MeasurableSet E) (hW : MeasurableSet W) (hV : V ∈ 𝓝 (0 : Amb))
    (h : ∀ g ∈ L.G, g ∈ V → (L.μ : Measure Amb) ({v | v - g ∈ E} \ W) = 0) :
    (L.μ : Measure Amb) (Supp L E \ W) = 0 := by
  set μ' : Measure Amb := (L.μ : Measure Amb)
  set V' := interior V
  have hV'o : IsOpen V' := isOpen_interior
  have h0 : (0 : Amb) ∈ V' := mem_interior_iff_mem_nhds.2 hV
  have hE' : MeasurableSet (Supp L E \ W) := (isClosed_Supp L E).measurableSet.diff hW
  set A : Set (Amb × Amb) := {q | q.1 ∈ V' ∧ q.2 ∈ Supp L E \ W ∧ q.2 - q.1 ∈ E}
  have hA : MeasurableSet A :=
    (measurable_fst hV'o.measurableSet).inter ((measurable_snd hE').inter
      ((measurable_snd.sub measurable_fst) hE))
  have hAG : ∀ᵐ g ∂μ', g ∈ (L.G : Set Amb) := L.carried
  have hprod : (μ'.prod μ') A = 0 := by
    rw [Measure.measure_prod_null hA]
    filter_upwards [hAG] with g hg
    show μ' (Prod.mk g ⁻¹' A) = 0
    by_cases hgV : g ∈ V'
    · refine measure_mono_null (fun v hv => ?_) (h g hg (interior_subset hgV))
      exact ⟨hv.2.2, hv.2.1.2⟩
    · have : Prod.mk g ⁻¹' A = ∅ := by
        ext v; simp only [mem_preimage, mem_empty_iff_false, iff_false]; exact fun hv => hgV hv.1
      rw [this, measure_empty]
  have hprod' : (μ'.prod μ') (Prod.swap ⁻¹' A) = 0 := by
    rw [← Measure.map_apply measurable_swap hA, Measure.prod_swap]; exact hprod
  have hae := (Measure.measure_prod_null (measurable_swap hA)).1 hprod'
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
  simp only [mem_ofPred_eq]
  have hxG := Supp_subset_G L E hx.1
  have hpre : Prod.mk x ⁻¹' (Prod.swap ⁻¹' A) = {g | x - g ∈ {w | x - w ∈ V'} ∩ E} := by
    ext g
    simp only [mem_preimage, Prod.swap_prod_mk, A, mem_ofPred_eq, mem_inter_iff, sub_sub_cancel]
    exact ⟨fun hg => ⟨hg.1, hg.2.2⟩, fun hg => ⟨hg.1, hx, hg.2⟩⟩
  have hO : IsOpen {w : Amb | x - w ∈ V'} := hV'o.preimage (continuous_const.sub continuous_id)
  rw [hpre, measure_preimage_reflect L hxG (hO.measurableSet.inter hE)]
  exact (mem_Supp L hx.1 hO (by simpa using h0)).ne'

/-- Finitely many small translates of `E` cover `Supp E` up to `ε`. -/
theorem cover {E V : Set Amb} (hE : MeasurableSet E) (hV : V ∈ 𝓝 (0 : Amb)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset Amb, (∀ g ∈ P, g ∈ L.G ∧ g ∈ V) ∧
      (L.μ : Measure Amb).real (Supp L E \ ⋃ g ∈ P, {v | v - g ∈ E}) ≤ ε := by
  classical
  set μ' : Measure Amb := (L.μ : Measure Amb)
  set U : Finset Amb → Set Amb := fun P => ⋃ g ∈ P, {v | v - g ∈ E}
  have hU : ∀ P, MeasurableSet (U P) := fun P =>
    P.measurableSet_biUnion fun g _ => measurable_sub_const g hE
  set A : Set (Finset Amb) := {P | ∀ g ∈ P, g ∈ L.G ∧ g ∈ V}
  have hAne : ((fun P => μ'.real (U P)) '' A).Nonempty := ⟨_, ∅, by simp [A], rfl⟩
  have hAb : BddAbove ((fun P => μ'.real (U P)) '' A) := ⟨1, by
    rintro _ ⟨P, -, rfl⟩; exact measureReal_le_one⟩
  set m := sSup ((fun P => μ'.real (U P)) '' A)
  have hle : ∀ P ∈ A, μ'.real (U P) ≤ m := fun P hP => le_csSup hAb ⟨P, hP, rfl⟩
  have hex : ∀ k : ℕ, ∃ P ∈ A, m - 1 / ((k : ℝ) + 1) < μ'.real (U P) := by
    intro k
    obtain ⟨_, ⟨P, hP, rfl⟩, h⟩ := exists_lt_of_lt_csSup hAne
      (show m - 1 / ((k : ℝ) + 1) < m by have : 0 < 1 / ((k : ℝ) + 1) := by positivity
                                         linarith)
    exact ⟨P, hP, h⟩
  choose P hPA hPm using hex
  set W := ⋃ k, U (P k)
  have hW : MeasurableSet W := MeasurableSet.iUnion fun k => hU _
  have habs : ∀ g ∈ L.G, g ∈ V → μ' ({v | v - g ∈ E} \ W) = 0 := by
    intro g hg hgV
    have hgm : MeasurableSet {v | v - g ∈ E} := measurable_sub_const g hE
    have hk : ∀ k : ℕ, μ'.real ({v | v - g ∈ E} \ W) ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have h1 := hle (insert g (P k)) (by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨hg, hgV⟩
        · exact hPA k x hx)
      have h2 : U (insert g (P k)) = U (P k) ∪ ({v | v - g ∈ E} \ U (P k)) := by
        simp only [U, Finset.set_biUnion_insert]
        rw [union_sdiff_self, union_comm]
      rw [h2, measureReal_union disjoint_sdiff_right (hgm.diff (hU _)) (measure_ne_top _ _)
        (measure_ne_top _ _)] at h1
      have h3 : μ'.real ({v | v - g ∈ E} \ W) ≤ μ'.real ({v | v - g ∈ E} \ U (P k)) :=
        measureReal_mono (sdiff_subset_sdiff_right (subset_iUnion (fun k => U (P k)) k))
      linarith [hPm k]
    have h0 : μ'.real ({v | v - g ∈ E} \ W) ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hk
    exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)
  have hnull := absorb L hE hW hV habs
  -- finitely many stages suffice
  have hacc := (ENNReal.tendsto_toReal (measure_ne_top μ' W)).comp
    (tendsto_measure_iUnion_accumulate (μ := μ') (s := fun k => U (P k)))
  obtain ⟨K, hK⟩ := ((tendsto_order.1 hacc).1 (μ'.real W - ε)
    (by show μ'.real W - ε < μ'.real W; linarith)).exists
  refine ⟨(Finset.range (K + 1)).biUnion P, fun g hg => ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hg
    exact hPA k g hk
  have e : accumulate (fun k => U (P k)) K = U ((Finset.range (K + 1)).biUnion P) := by
    ext v
    simp only [Set.accumulate_def, U, mem_iUnion, Finset.mem_biUnion, Finset.mem_range, exists_prop,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨k, hk, g, hg, hv⟩; exact ⟨g, ⟨k, hk, hg⟩, hv⟩
    · rintro ⟨g, ⟨k, hk, hg⟩, hv⟩; exact ⟨k, hk, g, hg, hv⟩
  simp only [Function.comp_apply, e] at hK
  set U' := U ((Finset.range (K + 1)).biUnion P)
  have hU'W : U' ⊆ W := by
    rw [← e]; exact accumulate_subset_iUnion K
  have h1 : μ'.real (W \ U') ≤ ε := by
    rw [measureReal_sdiff hU'W (hU _)]
    change μ'.real W - ε < μ'.real U' at hK
    linarith
  calc μ'.real (Supp L E \ U') ≤ μ'.real ((Supp L E \ W) ∪ (W \ U')) := by
        refine measureReal_mono fun v hv => ?_
        by_cases h : v ∈ W
        · exact Or.inr ⟨h, hv.2⟩
        · exact Or.inl ⟨hv.1, h⟩
    _ ≤ μ'.real (Supp L E \ W) + μ'.real (W \ U') := measureReal_union_le _ _
    _ ≤ ε := by rw [measureReal_def, hnull]; simpa using h1

variable {L}

/-- **Transfer of defects** through a first-exit inequality. -/
theorem noDefect_transfer {S₁ S₂ X : (n : ℕ) → Finset (ZMod (F.p n))} {E₁ E₂ : Set Amb} {m : ℝ}
    (h₁ : IndLim L S₁ E₁) (h₂ : IndLim L S₂ E₂) (hm : 0 < m)
    (hX : Tendsto (fun n => ((X n).card : ℝ) / F.p n) Uf (𝓝 m))
    (hfin : ∀ n (P : Finset Amb) (z : Amb → ZMod (F.p n)),
      (@spill _ (F.fact n) Amb (S₁ n) P fun g => -z g).card < (X n).card →
      (@spill _ (F.fact n) Amb (S₂ n) P z).card ≤ 2 * (@spill _ (F.fact n) Amb (S₁ n) P fun g => -z g).card)
    (hdef : (L.μ : Measure Amb) (Supp L E₁ \ E₁) = 0) :
    (L.μ : Measure Amb) (Supp L E₂ \ E₂) = 0 := by
  classical
  set μ' : Measure Amb := (L.μ : Measure Amb)
  by_contra hne
  set δ := μ'.real (Supp L E₂ \ E₂)
  have hδ : 0 < δ := ENNReal.toReal_pos hne (measure_ne_top _ _)
  set ε := min (δ / 8) (m / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨V, hV, hthin⟩ := thin (ι := Amb) L h₁.meas hdef hε
  have hV' : V ∩ -V ∈ 𝓝 (0 : Amb) := inter_mem hV (by
    have := (continuous_neg (G := Amb)).tendsto 0
    rw [neg_zero] at this; exact this hV)
  obtain ⟨P, hP, hcov⟩ := cover L h₂.meas hV' (show 0 < δ / 4 by linarith)
  -- grid shifts for the points of `P`
  have hz : ∀ g : Amb, ∃ z : (n : ℕ) → ZMod (F.p n), g ∈ L.G → Tendsto (fun n => L.φ n (z n)) Uf (𝓝 g) := by
    intro g
    by_cases hg : g ∈ L.G
    · obtain ⟨z, hz⟩ := L.q_exists_grid_seq hg; exact ⟨z, fun _ => hz⟩
    · exact ⟨fun _ => 0, fun h => absurd h hg⟩
  choose z hz using hz
  have l₂ := (h₂.spill P z (fun g => g) fun g hg => hz g (hP g hg).1).card
  have l₁ := (h₁.spill P (fun g n => -z g n) (fun g => -g) fun g hg => by
    simpa [map_neg] using (hz g (hP g hg).1).neg).card
  have b₁ := hthin P (fun g => -g) fun g hg => ⟨L.G.neg_mem (hP g hg).1, (hP g hg).2.2⟩
  have b₂ : δ - δ / 4 ≤ μ'.real (E₂ᶜ ∩ ⋃ g ∈ P, {v | v - g ∈ E₂}) := by
    have : δ ≤ μ'.real (E₂ᶜ ∩ ⋃ g ∈ P, {v | v - g ∈ E₂}) +
        μ'.real (Supp L E₂ \ ⋃ g ∈ P, {v | v - g ∈ E₂}) := by
      refine (measureReal_mono fun v hv => ?_).trans (measureReal_union_le _ _)
      by_cases h : v ∈ ⋃ g ∈ P, {v | v - g ∈ E₂}
      · exact Or.inl ⟨hv.2, h⟩
      · exact Or.inr ⟨hv.1, h⟩
    linarith
  have hsmall := (tendsto_order.1 (hX.sub l₁)).1 0 (by
    have : ε ≤ m / 2 := min_le_right _ _
    linarith)
  have hle : μ'.real (E₂ᶜ ∩ ⋃ g ∈ P, {v | v - g ∈ E₂}) ≤
      2 * μ'.real (E₁ᶜ ∩ ⋃ g ∈ P, {v | v - -g ∈ E₁}) := by
    refine le_of_tendsto_of_tendsto l₂ (l₁.const_mul 2) ?_
    filter_upwards [hsmall] with n hn
    have hp := F.p_pos n
    rw [← sub_div, lt_div_iff₀ hp, zero_mul, sub_pos] at hn
    have := hfin n P (fun g => z g n) (by exact_mod_cast hn)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) hp.le
  have : ε ≤ δ / 8 := min_le_left _ _
  linarith

end BridgePlan
