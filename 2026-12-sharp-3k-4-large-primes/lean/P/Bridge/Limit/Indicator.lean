import P.Bridge.Limit.Coords
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Block `Limit`: kernels on the limit group (3.3, second part)

* `exists_kernel`: a symmetric continuous kernel `0 ≤ k ≤ 1`, `k 0 = 1`, vanishing off a given
  neighbourhood of `0` (Urysohn).
* `LimitGroup.measure_pos`: the limit measure charges every neighbourhood of `0` (finitely many
  translates by elements of the compact `G` cover `G`; invariance).
* `LimitGroup.integral_shift`: `∫ k(v − w) dμ(v) = ∫ k dμ` for `w ∈ G`.
* `tendsto_double_integral`: weak convergence of finite measures of mass `≤ 1` along `Uf` gives
  convergence of `∬ k(v − w) dm_n(v) dm_n(w)` (uniform convergence of the inner integrals on the
  compact `Amb`).
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace BridgePlan

/-- A symmetric bump kernel supported in a neighbourhood of `0`. -/
theorem exists_kernel {V : Set Amb} (hV : V ∈ 𝓝 (0 : Amb)) :
    ∃ k : C(Amb, ℝ), (∀ v, 0 ≤ k v ∧ k v ≤ 1) ∧ k 0 = 1 ∧ (∀ v, k (-v) = k v) ∧
      ∀ v, k v ≠ 0 → v ∈ V := by
  have hVn : (fun x : Amb => -x) ⁻¹' V ∈ 𝓝 (0 : Amb) :=
    (continuous_neg.tendsto (0 : Amb)) (by simpa using hV)
  set U := interior (V ∩ (fun x : Amb => -x) ⁻¹' V)
  have hU0 : (0 : Amb) ∈ U := mem_interior_iff_mem_nhds.2 (inter_mem hV hVn)
  obtain ⟨k₀, hk₀U, hk₀0, hk₀I⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl isClosed_singleton
    (disjoint_compl_left_iff_subset.2 (singleton_subset_iff.2 hU0))
  refine ⟨⟨fun v => (k₀ v + k₀ (-v)) / 2, by fun_prop⟩, fun v => ?_, ?_, fun v => ?_, fun v hv => ?_⟩
  · have h1 := hk₀I v; have h2 := hk₀I (-v)
    simp only [ContinuousMap.coe_mk]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · simp only [ContinuousMap.coe_mk, neg_zero]
    have := hk₀0 (mem_singleton (0 : Amb))
    simp only [Pi.one_apply] at this
    rw [this]; norm_num
  · simp only [ContinuousMap.coe_mk, neg_neg]; ring
  · simp only [ContinuousMap.coe_mk] at hv
    by_contra hvV
    have h1 : v ∉ U := fun h => hvV (interior_subset h).1
    have h2 : -v ∉ U := fun h => hvV (by simpa using (interior_subset h).2)
    have e1 := hk₀U h1; have e2 := hk₀U h2
    simp only [Pi.zero_apply] at e1 e2
    rw [e1, e2] at hv; norm_num at hv

namespace LimitGroup

variable {F : FailSeq} (L : LimitGroup F)

/-- Translation invariance in the form `μ(g + A) = μ(A)`. -/
theorem measure_vadd {g : Amb} (hg : g ∈ L.G) {A : Set Amb} (hA : MeasurableSet A) :
    (L.μ : Measure Amb) ((fun x => g + x) '' A) = (L.μ : Measure Amb) A := by
  have h := L.invariant (-g) (L.G.neg_mem hg)
  have e : (fun x => g + x) '' A = (fun x => x + -g) ⁻¹' A := by
    ext x; simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa [add_comm] using ha
    · intro hx; exact ⟨x + -g, hx, by abel⟩
  rw [e, ← Measure.map_apply (measurable_add_const _) hA, h]

/-- The limit measure charges every neighbourhood of `0`. -/
theorem measure_pos {U : Set Amb} (hU : U ∈ 𝓝 (0 : Amb)) : 0 < (L.μ : Measure Amb) U := by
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
          rw [L.measure_vadd g.2 isOpen_interior.measurableSet, hW]
  rw [hG1] at this
  exact absurd this (by norm_num)

/-- Shifting the variable by an element of `G` does not change the integral. -/
theorem integral_shift (k : C(Amb, ℝ)) {w : Amb} (hw : w ∈ L.G) :
    ∫ v, k (v - w) ∂(L.μ : Measure Amb) = ∫ v, k v ∂(L.μ : Measure Amb) := by
  have h := L.invariant (-w) (L.G.neg_mem hw)
  conv_rhs => rw [← h]
  rw [integral_map (measurable_add_const _).aemeasurable k.continuous.aestronglyMeasurable]
  simp [sub_eq_add_neg]

end LimitGroup

/-- Inner integrals of a kernel move little under small shifts. -/
theorem inner_shift_le (k : C(Amb, ℝ)) (ν : Measure Amb) [IsFiniteMeasure ν] (hν : ν univ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) {W : Set Amb} (hW : ∀ v h, h ∈ W → |k (v + h) - k v| < ε)
    {w w' : Amb} (hww : w - w' ∈ W) :
    |∫ v, k (v - w') ∂ν - ∫ v, k (v - w) ∂ν| ≤ ε := by
  have hi : ∀ w, Integrable (fun v => k (v - w)) ν := fun w =>
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun v => k (v - w), k.continuous.comp (continuous_id.sub continuous_const)⟩).integrable _
  rw [← integral_sub (hi w') (hi w)]
  have hb : ∀ v, ‖k (v - w') - k (v - w)‖ ≤ ε := fun v => by
    have := hW (v - w) (w - w') hww
    rw [Real.norm_eq_abs]
    have e : v - w + (w - w') = v - w' := by abel
    rw [e] at this
    exact this.le
  have := norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall hb)
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  have h1 : (ν univ).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hν
    simpa using this
  have h2 : ν.real univ ≤ 1 := h1
  have h3 : 0 ≤ ν.real univ := measureReal_nonneg
  nlinarith

/-- The inner integral of a kernel is continuous. -/
theorem continuous_inner (k : C(Amb, ℝ)) (ν : Measure Amb) [IsFiniteMeasure ν] (hν : ν univ ≤ 1) :
    Continuous fun w => ∫ v, k (v - w) ∂ν := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW, hWk⟩ := unif_shift k (half_pos hε)
  have hn : (fun w => w₀ - w) ⁻¹' W ∈ 𝓝 w₀ :=
    ((continuous_const.sub continuous_id).tendsto w₀) (by simpa using hW)
  filter_upwards [hn] with w hw
  rw [Real.dist_eq]
  have := inner_shift_le k ν hν (half_pos hε) hWk (w := w₀) (w' := w) hw
  linarith

/-- **Double integrals converge** under weak convergence along `Uf` (masses `≤ 1`). -/
theorem tendsto_double_integral (m : ℕ → Measure Amb) [∀ n, IsFiniteMeasure (m n)]
    (hm1 : ∀ n, m n univ ≤ 1) (m₀ : Measure Amb) [IsFiniteMeasure m₀] (hm₀ : m₀ univ ≤ 1)
    (hconv : ∀ f : C(Amb, ℝ), Tendsto (fun n => ∫ v, f v ∂(m n)) Uf (𝓝 (∫ v, f v ∂m₀)))
    (k : C(Amb, ℝ)) :
    Tendsto (fun n => ∫ w, (∫ v, k (v - w) ∂(m n)) ∂(m n)) Uf
      (𝓝 (∫ w, (∫ v, k (v - w) ∂m₀) ∂m₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / 5 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨W, hW, hWk⟩ := unif_shift k hδ0
  set G₀ : C(Amb, ℝ) := ⟨fun w => ∫ v, k (v - w) ∂m₀, continuous_inner k m₀ hm₀⟩
  -- a finite net
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun w' : Amb => (fun w => w' - w) ⁻¹' interior W)
    (fun w' => isOpen_interior.preimage (continuous_const.sub continuous_id))
    (fun w _ => mem_iUnion.2 ⟨w, by simpa using mem_interior_iff_mem_nhds.2 hW⟩)
  have hnet : ∀ᶠ n in Uf, ∀ w' ∈ t,
      |∫ v, k (v - w') ∂(m n) - ∫ v, k (v - w') ∂m₀| < δ := by
    refine t.eventually_all.2 fun w' _ => ?_
    have := hconv ⟨fun v => k (v - w'), k.continuous.comp (continuous_id.sub continuous_const)⟩
    have h2 := (Metric.tendsto_nhds.1 this) δ hδ0
    filter_upwards [h2] with n hn
    simpa [Real.dist_eq] using hn
  have hout := (Metric.tendsto_nhds.1 (hconv G₀)) δ hδ0
  filter_upwards [hnet, hout] with n hn hon
  -- uniform closeness of the inner integrals
  have hunif : ∀ w, |∫ v, k (v - w) ∂(m n) - G₀ w| ≤ 3 * δ := by
    intro w
    obtain ⟨w', hw't, hw'⟩ := mem_iUnion₂.1 (ht (mem_univ w))
    have hww : w' - w ∈ W := interior_subset hw'
    have a1 := inner_shift_le k (m n) (hm1 n) hδ0 hWk (w := w') (w' := w) hww
    have a2 := inner_shift_le k m₀ hm₀ hδ0 hWk (w := w') (w' := w) hww
    have a3 := (hn w' hw't).le
    simp only [G₀, ContinuousMap.coe_mk]
    calc |∫ v, k (v - w) ∂(m n) - ∫ v, k (v - w) ∂m₀|
        ≤ |∫ v, k (v - w) ∂(m n) - ∫ v, k (v - w') ∂(m n)| +
          |∫ v, k (v - w') ∂(m n) - ∫ v, k (v - w') ∂m₀| +
          |∫ v, k (v - w') ∂m₀ - ∫ v, k (v - w) ∂m₀| := by
            have := abs_sub_le (∫ v, k (v - w) ∂(m n)) (∫ v, k (v - w') ∂(m n))
              (∫ v, k (v - w) ∂m₀)
            have := abs_sub_le (∫ v, k (v - w') ∂(m n)) (∫ v, k (v - w') ∂m₀)
              (∫ v, k (v - w) ∂m₀)
            linarith
      _ ≤ 3 * δ := by
          rw [abs_sub_comm] at a2
          linarith
  set Gn : C(Amb, ℝ) := ⟨fun w => ∫ v, k (v - w) ∂(m n), continuous_inner k (m n) (hm1 n)⟩
  have hiG : ∀ (g : C(Amb, ℝ)) (ν : Measure Amb) [IsFiniteMeasure ν], Integrable (fun w => g w) ν :=
    fun g ν _ => (BoundedContinuousFunction.mkOfCompact g).integrable _
  have h1 : |∫ w, Gn w ∂(m n) - ∫ w, G₀ w ∂(m n)| ≤ 3 * δ := by
    rw [← integral_sub (hiG Gn (m n)) (hiG G₀ (m n))]
    have := norm_integral_le_of_norm_le_const (μ := m n) (C := 3 * δ)
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hunif w)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have h2 : (m n).real univ ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (hm1 n)
      exact (by simpa using this : ((m n) univ).toReal ≤ 1)
    have h3 : 0 ≤ (m n).real univ := measureReal_nonneg
    nlinarith
  rw [Real.dist_eq] at hon ⊢
  simp only [Gn, G₀, ContinuousMap.coe_mk] at h1 hon
  have := abs_sub_le (∫ w, (∫ v, k (v - w) ∂(m n)) ∂(m n)) (∫ w, (∫ v, k (v - w) ∂m₀) ∂(m n))
    (∫ w, (∫ v, k (v - w) ∂m₀) ∂m₀)
  linarith

end BridgePlan


/-!
# Block `Limit`: weak limits of sides are indicators (3.3, strong approximation)

`indicator_of_pairs`: a finite measure `m ≤ μ` such that for every `ε > 0` some symmetric kernel
`0 ≤ k ≤ 1` with `κ = ∫ k dμ > 0` satisfies `(m(Amb) − ε) κ ≤ ∬ k(v − w) dm(v) dm(w)` is the
restriction of `μ` to a measurable set. Proof: write `m = f μ` (`0 ≤ f ≤ 1`); by
`f(v) f(w) ≤ (f(v)² + f(w)²)/2`, invariance of `μ` and symmetry of `k`, the double integral is
`≤ κ ∫ f²`; so `∫ f ≤ ∫ f²`, i.e. `f ∈ {0, 1}` a.e. No approximate identity or convolution
continuity is needed (MISSING G7 avoided).
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace BridgePlan

theorem integrable_of_le_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hg (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem indicator_of_pairs {F : FailSeq} (L : LimitGroup F) (m : Measure Amb) [IsFiniteMeasure m]
    (hle : m ≤ (L.μ : Measure Amb))
    (hkey : ∀ ε > 0, ∃ k : C(Amb, ℝ), (∀ v, 0 ≤ k v ∧ k v ≤ 1) ∧ (∀ v, k (-v) = k v) ∧
      0 < ∫ v, k v ∂(L.μ : Measure Amb) ∧
      ((m univ).toReal - ε) * ∫ v, k v ∂(L.μ : Measure Amb) ≤ ∫ w, (∫ v, k (v - w) ∂m) ∂m) :
    ∃ D, MeasurableSet D ∧ m = (L.μ : Measure Amb).restrict D := by
  set μ' : Measure Amb := (L.μ : Measure Amb) with hμ'
  have hac : m ≪ μ' := Measure.absolutelyContinuous_of_le hle
  set F₀ := m.rnDeriv μ'
  have hF₀m : Measurable F₀ := Measure.measurable_rnDeriv _ _
  have hwd : μ'.withDensity F₀ = m := Measure.withDensity_rnDeriv_eq _ _ hac
  have hF₀1 : F₀ ≤ᵐ[μ'] 1 := Measure.rnDeriv_le_one_of_le hle
  have hlt : ∀ᵐ x ∂μ', F₀ x < ∞ := hF₀1.mono fun x hx => lt_of_le_of_lt hx ENNReal.one_lt_top
  set f : Amb → ℝ := fun x => min 1 (F₀ x).toReal with hfdef
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_min zero_le_one ENNReal.toReal_nonneg
  have hf1 : ∀ x, f x ≤ 1 := fun x => min_le_left _ _
  have hfm : Measurable f := measurable_const.min hF₀m.ennreal_toReal
  have hfae : ∀ᵐ x ∂μ', (F₀ x).toReal = f x := by
    filter_upwards [hF₀1] with x hx
    have : (F₀ x).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hx; simpa using this
    simp [hfdef, min_eq_right this]
  -- integrals against `m`
  have hm_int : ∀ g : Amb → ℝ, ∫ x, g x ∂m = ∫ x, f x * g x ∂μ' := by
    intro g
    rw [← hwd, integral_withDensity_eq_integral_toReal_smul hF₀m hlt g]
    refine integral_congr_ae (hfae.mono fun x hx => ?_)
    simp only [smul_eq_mul, hx]
  have hmass : (m univ).toReal = ∫ x, f x ∂μ' := by
    have := hm_int (fun _ => 1)
    simp only [integral_const, smul_eq_mul, mul_one] at this
    rw [measureReal_def] at this
    exact this
  have hμG : ∀ᵐ x ∂μ', x ∈ L.G := ae_iff.2 L.carried
  -- the key comparison `∫ f ≤ ∫ f²`
  have hcomp : ∀ ε > 0, ∫ x, f x ∂μ' - ε ≤ ∫ x, f x ^ 2 ∂μ' := by
    intro ε hε
    obtain ⟨k, hk01, hksym, hκ, hineq⟩ := hkey ε hε
    set κ := ∫ v, k v ∂μ'
    have hkm : Measurable fun q : Amb × Amb => k (q.2 - q.1) :=
      k.continuous.measurable.comp (measurable_snd.sub measurable_fst)
    -- rewrite the double integral with the density
    have hdouble : ∫ w, (∫ v, k (v - w) ∂m) ∂m =
        ∫ w, f w * (∫ v, f v * k (v - w) ∂μ') ∂μ' := by
      rw [hm_int]
      congr 1; ext w; rw [hm_int]
    -- pointwise in `w`: AM-GM
    have hshift : ∀ w ∈ L.G, ∫ v, k (v - w) ∂μ' = κ := fun w hw => L.integral_shift k hw
    have hstep : ∀ w ∈ L.G, f w * (∫ v, f v * k (v - w) ∂μ') ≤
        (∫ v, f v ^ 2 * k (v - w) ∂μ') / 2 + f w ^ 2 * κ / 2 := by
      intro w hw
      have i1 : Integrable (fun v => f v * k (v - w)) μ' :=
        integrable_of_le_bound ((hfm.mul (k.continuous.measurable.comp
          (measurable_id.sub_const w))).aestronglyMeasurable) 1 fun v => by
          rw [abs_mul, abs_of_nonneg (hf0 v), abs_of_nonneg (hk01 _).1]
          nlinarith [hf0 v, hf1 v, (hk01 (v - w)).1, (hk01 (v - w)).2]
      have i2 : Integrable (fun v => (f v ^ 2 + f w ^ 2) / 2 * k (v - w)) μ' :=
        integrable_of_le_bound (((hfm.pow_const 2).add_const _ |>.div_const 2 |>.mul
          (k.continuous.measurable.comp (measurable_id.sub_const w))).aestronglyMeasurable) 1
          fun v => by
          have a : (f v ^ 2 + f w ^ 2) / 2 ≤ 1 := by
            nlinarith [hf0 v, hf1 v, hf0 w, hf1 w]
          have b : 0 ≤ (f v ^ 2 + f w ^ 2) / 2 := by positivity
          rw [abs_of_nonneg (mul_nonneg b (hk01 _).1)]
          calc (f v ^ 2 + f w ^ 2) / 2 * k (v - w) ≤ 1 * 1 :=
                mul_le_mul a (hk01 _).2 (hk01 _).1 zero_le_one
            _ = 1 := one_mul 1
      have i3 : Integrable (fun v => f v ^ 2 * k (v - w)) μ' :=
        integrable_of_le_bound (((hfm.pow_const 2).mul (k.continuous.measurable.comp
          (measurable_id.sub_const w))).aestronglyMeasurable) 1 fun v => by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hk01 _).1]
          nlinarith [pow_le_one₀ (n := 2) (hf0 v) (hf1 v), (hk01 (v - w)).1, (hk01 (v - w)).2,
            sq_nonneg (f v)]
      have i4 : Integrable (fun v => k (v - w)) μ' :=
        integrable_of_le_bound ((k.continuous.measurable.comp
          (measurable_id.sub_const w)).aestronglyMeasurable) 1 fun v => by
          rw [abs_of_nonneg (hk01 _).1]; exact (hk01 _).2
      rw [← integral_const_mul]
      calc ∫ v, f w * (f v * k (v - w)) ∂μ'
          ≤ ∫ v, (f v ^ 2 + f w ^ 2) / 2 * k (v - w) ∂μ' := by
            refine integral_mono (i1.const_mul _) i2 fun v => ?_
            have : f w * f v ≤ (f v ^ 2 + f w ^ 2) / 2 := by nlinarith [sq_nonneg (f v - f w)]
            have hk := (hk01 (v - w)).1
            nlinarith
        _ = (∫ v, f v ^ 2 * k (v - w) ∂μ') / 2 + f w ^ 2 * κ / 2 := by
            have e : ∀ v, (f v ^ 2 + f w ^ 2) / 2 * k (v - w) =
                (f v ^ 2 * k (v - w)) / 2 + (f w ^ 2 / 2) * k (v - w) := fun v => by ring
            simp_rw [e]
            rw [integral_add (i3.div_const 2) (i4.const_mul _), integral_div, integral_const_mul,
              hshift w hw]
            ring
    -- integrate over `w`
    have hkw : ∀ w, Measurable fun v => k (v - w) := fun w =>
      k.continuous.measurable.comp (measurable_id.sub_const w)
    have hInner : Measurable fun w => ∫ v, f v * k (v - w) ∂μ' := by
      have : StronglyMeasurable (Function.uncurry fun w v => f v * k (v - w)) :=
        ((hfm.comp measurable_snd).mul hkm).stronglyMeasurable
      exact this.integral_prod_right.measurable
    have hInner2 : Measurable fun w => ∫ v, f v ^ 2 * k (v - w) ∂μ' := by
      have : StronglyMeasurable (Function.uncurry fun w v => f v ^ 2 * k (v - w)) :=
        (((hfm.pow_const 2).comp measurable_snd).mul hkm).stronglyMeasurable
      exact this.integral_prod_right.measurable
    have habs : ∀ (g : Amb → ℝ), (∀ v, 0 ≤ g v ∧ g v ≤ 1) → |∫ v, g v ∂μ'| ≤ 1 := by
      intro g hg
      have := norm_integral_le_of_norm_le_const (μ := μ') (C := 1)
        (Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg v).1]; exact (hg v).2)
      rw [Real.norm_eq_abs] at this
      simpa using this
    have hb1 : ∀ w v, 0 ≤ f v * k (v - w) ∧ f v * k (v - w) ≤ 1 := fun w v =>
      ⟨mul_nonneg (hf0 v) (hk01 _).1, by nlinarith [hf0 v, hf1 v, (hk01 (v - w)).1, (hk01 (v - w)).2]⟩
    have hb2 : ∀ w v, 0 ≤ f v ^ 2 * k (v - w) ∧ f v ^ 2 * k (v - w) ≤ 1 := fun w v =>
      ⟨mul_nonneg (sq_nonneg _) (hk01 _).1, by
        nlinarith [pow_le_one₀ (n := 2) (hf0 v) (hf1 v), sq_nonneg (f v), (hk01 (v - w)).1,
          (hk01 (v - w)).2]⟩
    have iL : Integrable (fun w => f w * (∫ v, f v * k (v - w) ∂μ')) μ' :=
      integrable_of_le_bound (hfm.mul hInner).aestronglyMeasurable 1 fun w => by
        rw [abs_mul, abs_of_nonneg (hf0 w)]
        have := habs _ (hb1 w)
        nlinarith [hf0 w, hf1 w, abs_nonneg (∫ v, f v * k (v - w) ∂μ')]
    have iR1 : Integrable (fun w => ∫ v, f v ^ 2 * k (v - w) ∂μ') μ' :=
      integrable_of_le_bound hInner2.aestronglyMeasurable 1 fun w => habs _ (hb2 w)
    have iR2 : Integrable (fun w => f w ^ 2) μ' :=
      integrable_of_le_bound (hfm.pow_const 2).aestronglyMeasurable 1 fun w => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hf0 w) (hf1 w)
    -- Fubini and symmetry: `∫_w ∫_v f(v)² k(v-w) = κ ∫ f²`
    have hfub : ∫ w, (∫ v, f v ^ 2 * k (v - w) ∂μ') ∂μ' = κ * ∫ x, f x ^ 2 ∂μ' := by
      have hint : Integrable (Function.uncurry fun w v => f v ^ 2 * k (v - w)) (μ'.prod μ') :=
        integrable_of_le_bound (((hfm.pow_const 2).comp measurable_snd).mul hkm).aestronglyMeasurable
          1 fun q => by
            show |f q.2 ^ 2 * k (q.2 - q.1)| ≤ 1
            rw [abs_of_nonneg (hb2 q.1 q.2).1]; exact (hb2 q.1 q.2).2
      rw [integral_integral_swap hint, ← integral_const_mul]
      refine integral_congr_ae (hμG.mono fun v hv => ?_)
      simp only
      rw [integral_const_mul, mul_comm]
      congr 1
      have e : ∀ w, k (v - w) = k (w - v) := fun w => by rw [← hksym, neg_sub]
      simp_rw [e]
      exact hshift v hv
    have hupper : ∫ w, f w * (∫ v, f v * k (v - w) ∂μ') ∂μ' ≤ κ * ∫ x, f x ^ 2 ∂μ' := by
      calc ∫ w, f w * (∫ v, f v * k (v - w) ∂μ') ∂μ'
          ≤ ∫ w, ((∫ v, f v ^ 2 * k (v - w) ∂μ') / 2 + f w ^ 2 * κ / 2) ∂μ' :=
            integral_mono_ae iL ((iR1.div_const 2).add ((iR2.mul_const κ).div_const 2))
              (hμG.mono fun w hw => hstep w hw)
        _ = κ * ∫ x, f x ^ 2 ∂μ' := by
            rw [integral_add (iR1.div_const 2) ((iR2.mul_const κ).div_const 2), integral_div,
              integral_div, integral_mul_const, hfub]
            ring
    have h1 : (∫ x, f x ∂μ' - ε) * κ ≤ κ * ∫ x, f x ^ 2 ∂μ' := by
      rw [← hmass]; exact hineq.trans (hdouble ▸ hupper)
    nlinarith
  -- conclusion: `f ∈ {0,1}` a.e.
  have hff : ∫ x, f x ∂μ' ≤ ∫ x, f x ^ 2 ∂μ' :=
    le_of_forall_pos_le_add fun ε hε => by linarith [hcomp ε hε]
  have ig : Integrable (fun x => f x - f x ^ 2) μ' :=
    integrable_of_le_bound (hfm.sub (hfm.pow_const 2)).aestronglyMeasurable 1 fun x => by
      have := hf0 x; have := hf1 x
      rw [abs_le]; constructor <;> nlinarith
  have hg0 : 0 ≤ fun x => f x - f x ^ 2 := fun x => by
    have := hf0 x; have := hf1 x; simp only [Pi.zero_apply]; nlinarith
  have hgint : ∫ x, (f x - f x ^ 2) ∂μ' = 0 := by
    have i1 : Integrable f μ' :=
      integrable_of_le_bound hfm.aestronglyMeasurable 1 fun x => by
        rw [abs_of_nonneg (hf0 x)]; exact hf1 x
    have i2 : Integrable (fun x => f x ^ 2) μ' :=
      integrable_of_le_bound (hfm.pow_const 2).aestronglyMeasurable 1 fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hf0 x) (hf1 x)
    rw [integral_sub i1 i2]
    have := integral_nonneg (μ := μ') hg0
    rw [integral_sub i1 i2] at this
    linarith
  have hgae := (integral_eq_zero_iff_of_nonneg hg0 ig).1 hgint
  set D := {x | 1 ≤ F₀ x}
  have hD : MeasurableSet D := measurableSet_le measurable_const hF₀m
  have hind : F₀ =ᵐ[μ'] D.indicator 1 := by
    filter_upwards [hgae, hfae, hF₀1] with x hx hxe hx1
    simp only [Pi.zero_apply, sub_eq_zero] at hx
    have hne : F₀ x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hx1
    have hcase : f x = 0 ∨ f x = 1 := by
      have : f x * (1 - f x) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases hcase with h | h
    · rw [h] at hxe
      have : F₀ x = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 hxe with h' | h'
        · exact h'
        · exact absurd h' hne
      have hxD : x ∉ D := by
        simp only [D, mem_setOf_eq, this, not_le]; exact zero_lt_one
      rw [indicator_of_notMem hxD, this]
    · rw [h] at hxe
      have : F₀ x = 1 := (ENNReal.toReal_eq_one_iff _).1 hxe
      have hxD : x ∈ D := by simp only [D, mem_setOf_eq, this, le_refl]
      rw [indicator_of_mem hxD, this]; rfl
  refine ⟨D, hD, ?_⟩
  rw [← hwd, withDensity_congr_ae hind, withDensity_indicator_one hD]

end BridgePlan
