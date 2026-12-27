import P.Bridge.Limit.Pairs

/-!
# Block `Limit`: periods (3.4, LARGEPRIMES l.403–407)

Step 1 (`period_all`): an a.e. period `g ∈ G` of one `D_i` is an a.e. period of every `D_j`.
Approximate `g` by grid shifts `z_n`; the overlap counts `|X_i ∩ (X_i + z_n)|/p` are pair counts and
converge to `μ(D_i ∩ (D_i + g)) = μ(D_i)`, so side `i` has `o(p)` exits; exchange gives `o(p)` exits on
every side; hence `μ(D_j ∩ (D_j + g)) = μ(D_j)`.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

/-- Weak convergence of the negated sides. -/
theorem weak_neg {F : FailSeq} (L : LimitGroup F) (S : (n : ℕ) → Finset (ZMod (F.p n)))
    {D : Set Amb} (hD : MeasurableSet D)
    (hw : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) (S n) f) Uf
      (𝓝 (∫ x in D, f x ∂(L.μ : Measure Amb)))) :
    ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) ((S n).image fun x => -x) f) Uf
      (𝓝 (∫ x in -D, f x ∂(L.μ : Measure Amb))) := by
  intro f
  set f' : C(Amb, ℝ) := ⟨fun v => f (-v), f.continuous.comp continuous_neg⟩
  have hval : ∫ x in D, f' x ∂(L.μ : Measure Amb) = ∫ x in -D, f x ∂(L.μ : Measure Amb) := by
    rw [← integral_indicator hD, ← integral_indicator hD.neg]
    conv_rhs => rw [← L.map_neg]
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

/-- Overlap counts are pair counts: `|S ∩ (S + z_n)|/p → ∫ 1_D(v) 1_D(v − g) dμ`. -/
theorem tendsto_ovl {F : FailSeq} (L : LimitGroup F) (S : (n : ℕ) → Finset (ZMod (F.p n)))
    {D : Set Amb} (hD : MeasurableSet D)
    (hw : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) (S n) f) Uf
      (𝓝 (∫ x in D, f x ∂(L.μ : Measure Amb))))
    (z : (n : ℕ) → ZMod (F.p n)) {g : Amb} (hz : Tendsto (fun n => L.φ n (z n)) Uf (𝓝 g)) :
    Tendsto (fun n => (F.p n : ℝ)⁻¹ * (@ovl (F.p n) (F.fact n) (S n) (z n) : ℝ)) Uf
      (𝓝 (∫ v, D.indicator 1 v * D.indicator 1 (v - g) ∂(L.μ : Measure Amb))) := by
  have h := tendsto_pairAvg L S (fun n => (S n).image fun x => -x) hD hD.neg hw (weak_neg L S hD hw)
    z hz
  have hint : ∀ v, (-D).indicator (1 : Amb → ℝ) (g - v) = D.indicator 1 (v - g) := fun v => by
    by_cases hv : v - g ∈ D
    · rw [indicator_of_mem hv, indicator_of_mem (by simpa [neg_sub] using hv)]; rfl
    · rw [indicator_of_notMem hv, indicator_of_notMem (by simpa [neg_sub] using hv)]
  simp only [hint] at h
  refine h.congr fun n => ?_
  have := F.fact n
  congr 1
  rw [ovl_eq_filter, Finset.sum_boole, Nat.cast_inj]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hb, c, hc, hce⟩; exact ⟨hb, by rw [show b - z n = c by rw [← neg_sub, ← hce, neg_neg]]; exact hc⟩
  · rintro ⟨hb, hc⟩; exact ⟨hb, b - z n, hc, by abel⟩

namespace LimitGroup

variable {F : FailSeq} (L : LimitGroup F)

/-- Translating an a.e. statement by an element of `G`. -/
theorem ae_add {g : Amb} (hg : g ∈ L.G) {s : Set Amb} (hs : MeasurableSet s)
    (h : ∀ᵐ x ∂(L.μ : Measure Amb), x ∈ s) : ∀ᵐ v ∂(L.μ : Measure Amb), v + g ∈ s := by
  have hinv := L.invariant g hg
  rw [← hinv] at h
  exact (ae_map_iff (measurable_add_const g).aemeasurable hs).1 h

/-- The two forms of an a.e. period. -/
theorem period_sub {g : Amb} (hg : g ∈ L.G) {D : Set Amb} (hD : MeasurableSet D)
    (h : ∀ᵐ x ∂(L.μ : Measure Amb), x ∈ D ↔ x + g ∈ D) :
    ∀ᵐ v ∂(L.μ : Measure Amb), v - g ∈ D ↔ v ∈ D := by
  have hs : MeasurableSet {x | x ∈ D ↔ x + g ∈ D} := by
    have h2 : MeasurableSet ((fun x => x + g) ⁻¹' D) := measurable_add_const g hD
    have : {x | x ∈ D ↔ x + g ∈ D} = (D ∩ (fun x => x + g) ⁻¹' D) ∪ (Dᶜ ∩ ((fun x => x + g) ⁻¹' D)ᶜ) := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]; tauto
    rw [this]; exact (hD.inter h2).union (hD.compl.inter h2.compl)
  have := L.ae_add (L.G.neg_mem hg) hs h
  filter_upwards [this] with v hv
  simpa [sub_eq_add_neg] using hv

theorem period_add {g : Amb} (hg : g ∈ L.G) {D : Set Amb} (hD : MeasurableSet D)
    (h : ∀ᵐ v ∂(L.μ : Measure Amb), v - g ∈ D ↔ v ∈ D) :
    ∀ᵐ x ∂(L.μ : Measure Amb), x ∈ D ↔ x + g ∈ D := by
  have hs : MeasurableSet {v | v - g ∈ D ↔ v ∈ D} := by
    have h2 : MeasurableSet ((fun x => x - g) ⁻¹' D) := measurable_sub_const g hD
    have : {v | v - g ∈ D ↔ v ∈ D} = ((fun x => x - g) ⁻¹' D ∩ D) ∪ (((fun x => x - g) ⁻¹' D)ᶜ ∩ Dᶜ) := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]; tauto
    rw [this]; exact (h2.inter hD).union (h2.compl.inter hD.compl)
  have := L.ae_add hg hs h
  filter_upwards [this] with v hv
  simp only [add_sub_cancel_right] at hv
  exact hv

/-- Shift invariance for measurable functions. -/
theorem integral_sub_shift {g : Amb} (hg : g ∈ L.G) {f : Amb → ℝ} (hf : Measurable f) :
    ∫ v, f (v - g) ∂(L.μ : Measure Amb) = ∫ v, f v ∂(L.μ : Measure Amb) := by
  have h := L.invariant (-g) (L.G.neg_mem hg)
  conv_rhs => rw [← h]
  rw [integral_map (measurable_add_const _).aemeasurable hf.aestronglyMeasurable]
  simp [sub_eq_add_neg]

/-- A grid sequence converging to a point of `G`. -/
theorem exists_grid_seq {g : Amb} (hg : g ∈ L.G) :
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

theorem integral_ind_mul_self {F : FailSeq} (L : LimitGroup F) {D : Set Amb} (hD : MeasurableSet D) :
    ∫ v, D.indicator (1 : Amb → ℝ) v * D.indicator 1 v ∂(L.μ : Measure Amb) =
      (L.μ : Measure Amb).real D := by
  rw [← integral_indicator_one hD]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ D <;> simp [hv]

theorem side_size {F : FailSeq} {L : LimitGroup F} (Cr : LimitCores F L) (k : Fin 3) :
    Tendsto (fun n => ((F.X k n).card : ℝ) / F.p n) Uf (𝓝 ((L.μ : Measure Amb).real (Cr.D k))) := by
  have h := Cr.weak k 1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h
  rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, ← measureReal_def] at h
  refine h.congr fun n => ?_
  have := F.fact n
  exact gridAvg_one _ _

/-- **3.4, step 1**: an a.e. period of one side is an a.e. period of every side. -/
theorem period_all (hRE : RunExchangeHyp) (hLD : LowDensityHyp) {F : FailSeq} {L : LimitGroup F}
    (Cr : LimitCores F L) {i : Fin 3} {g : Amb} (hg : g ∈ L.G)
    (hper : ∀ᵐ x ∂(L.μ : Measure Amb), x ∈ Cr.D i ↔ x + g ∈ Cr.D i) (j : Fin 3) :
    ∀ᵐ x ∂(L.μ : Measure Amb), x ∈ Cr.D j ↔ x + g ∈ Cr.D j := by
  set μ' : Measure Amb := (L.μ : Measure Amb)
  obtain ⟨z, hzt⟩ := L.exists_grid_seq hg
  have hp := F.p_pos
  have hov := fun k => tendsto_ovl L (F.X k) (Cr.measD k) (Cr.weak k) z hzt
  have mI : ∀ k, Measurable ((Cr.D k).indicator (1 : Amb → ℝ)) := fun k =>
    measurable_one.indicator (Cr.measD k)
  -- side `i`: the overlap integral is the full mass
  have hIi : ∫ v, (Cr.D i).indicator 1 v * (Cr.D i).indicator 1 (v - g) ∂μ' = μ'.real (Cr.D i) := by
    rw [← integral_ind_mul_self L (Cr.measD i)]
    refine integral_congr_ae ((L.period_sub hg (Cr.measD i) hper).mono fun v hv => ?_)
    simp only
    by_cases h1 : v ∈ Cr.D i
    · rw [indicator_of_mem h1, indicator_of_mem (hv.2 h1)]; rfl
    · rw [indicator_of_notMem h1, zero_mul, zero_mul]
  have hexit_i : Tendsto (fun n => (@exits (F.p n) (F.fact n) (F.X i n) (z n) : ℝ) / F.p n) Uf (𝓝 0) := by
    have := (side_size Cr i).sub (hov i)
    rw [hIi, sub_self] at this
    refine this.congr fun n => ?_
    have := F.fact n
    have e := exits_add_ovl (F.X i n) (z n)
    have e' : ((exits (F.X i n) (z n) : ℕ) : ℝ) = (F.X i n).card - ovl (F.X i n) (z n) := by
      rw [← e]; push_cast; ring
    rw [e']; field_simp
  -- side `i` has positive mass
  have hmass : (1 : ℝ) / 230 ≤ μ'.real (Cr.D i) := by
    refine ge_of_tendsto (side_size Cr i) (Eventually.of_forall fun n => ?_)
    have := F.fact n
    have hR := F.R_le_X n i
    have hlow : (F.p n : ℤ) < 230 * (F.r n + 3) := by
      by_contra hc
      exact (F.extremal n).bad.2 (hLD _ _ _ _ (F.extremal n).bad.1 (not_lt.1 hc))
    have h1 : (F.p n : ℝ) < 230 * ((F.X i n).card : ℝ) := by
      have : (F.p n : ℤ) < 230 * ((F.X i n).card : ℤ) := by linarith
      exact_mod_cast this
    rw [div_le_div_iff₀ (by norm_num) (hp n)]; linarith
  have hovpos : ∀ᶠ n in Uf, 0 < @ovl (F.p n) (F.fact n) (F.X i n) (z n) := by
    have := (tendsto_order.1 (hov i)).1 0 (by rw [hIi]; linarith)
    filter_upwards [this] with n hn
    have := F.fact n
    have h2 : (0 : ℝ) < ovl (F.X i n) (z n) := by
      by_contra h; push Not at h
      have : (F.p n : ℝ)⁻¹ * ovl (F.X i n) (z n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hp n).le) h
      linarith
    exact_mod_cast h2
  -- every side has `o(p)` exits
  have hexit_j : Tendsto (fun n => (@exits (F.p n) (F.fact n) (F.X j n) (z n) : ℝ) / F.p n) Uf (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (hp n).le)
      ?_ (by simpa using hexit_i.const_mul 2)
    filter_upwards [hovpos] with n hn
    have := F.fact n
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hp n).le
    by_cases hji : j = i
    · subst hji; linarith [Nat.cast_nonneg (α := ℝ) (exits (F.X j n) (z n))]
    by_cases hz0 : z n = 0
    · rw [hz0, exits_zero]; simp
    have h := hRE _ _ _ _ (F.extremal n) (z n) hz0 j i hji hn
    have e1 := exits_add_ovl (F.X j n) (z n)
    have e2 := exits_add_ovl (F.X i n) (z n)
    have h' : (exits (F.X j n) (z n) : ℤ) ≤ 2 * (exits (F.X i n) (z n) : ℤ) - 1 := by
      have a1 : ((F.X j n).card : ℤ) = exits (F.X j n) (z n) + ovl (F.X j n) (z n) := by
        exact_mod_cast e1.symm
      have a2 : ((F.X i n).card : ℤ) = exits (F.X i n) (z n) + ovl (F.X i n) (z n) := by
        exact_mod_cast e2.symm
      simp only [FailSeq.X] at a1 a2 h ⊢
      linarith
    have : (exits (F.X j n) (z n) : ℝ) ≤ 2 * (exits (F.X i n) (z n) : ℝ) - 1 := by exact_mod_cast h'
    linarith
  -- side `j`: the overlap integral is the full mass
  have hIj : ∫ v, (Cr.D j).indicator 1 v * (Cr.D j).indicator 1 (v - g) ∂μ' = μ'.real (Cr.D j) := by
    refine tendsto_nhds_unique (hov j) ?_
    have := (side_size Cr j).sub hexit_j
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have := F.fact n
    have e := exits_add_ovl (F.X j n) (z n)
    have e' : ((exits (F.X j n) (z n) : ℕ) : ℝ) = (F.X j n).card - ovl (F.X j n) (z n) := by
      rw [← e]; push_cast; ring
    rw [e']; field_simp; ring
  -- conclude
  have iA : Integrable (fun v => (Cr.D j).indicator (1 : Amb → ℝ) v) μ' :=
    integrable_of_le_bound (mI j).aestronglyMeasurable 1 fun v => by
      rw [abs_of_nonneg (ind01 _ v).1]; exact (ind01 _ v).2
  have iB : Integrable (fun v => (Cr.D j).indicator (1 : Amb → ℝ) (v - g)) μ' :=
    integrable_of_le_bound ((mI j).comp (measurable_sub_const g)).aestronglyMeasurable 1 fun v => by
      rw [abs_of_nonneg (ind01 _ _).1]; exact (ind01 _ _).2
  have iC : Integrable (fun v => (Cr.D j).indicator (1 : Amb → ℝ) v *
      (Cr.D j).indicator 1 (v - g)) μ' :=
    integrable_of_le_bound ((mI j).mul ((mI j).comp (measurable_sub_const g))).aestronglyMeasurable 1
      fun v => by
        rw [abs_of_nonneg (mul_nonneg (ind01 _ v).1 (ind01 _ _).1)]
        exact mul_le_one₀ (ind01 _ v).2 (ind01 _ _).1 (ind01 _ _).2
  have hA : ∀ᵐ v ∂μ', (Cr.D j).indicator (1 : Amb → ℝ) v -
      (Cr.D j).indicator 1 v * (Cr.D j).indicator 1 (v - g) = 0 := by
    have h0 : ∫ v, ((Cr.D j).indicator (1 : Amb → ℝ) v -
        (Cr.D j).indicator 1 v * (Cr.D j).indicator 1 (v - g)) ∂μ' = 0 := by
      rw [integral_sub iA iC, hIj, integral_indicator_one (Cr.measD j), sub_self]
    refine (integral_eq_zero_iff_of_nonneg (fun v => ?_) (iA.sub iC)).1 h0
    have a := ind01 (Cr.D j) v; have b := ind01 (Cr.D j) (v - g)
    show (0 : ℝ) ≤ (Cr.D j).indicator 1 v - (Cr.D j).indicator 1 v * (Cr.D j).indicator 1 (v - g)
    nlinarith [a.1, a.2, b.1, b.2]
  have hB : ∀ᵐ v ∂μ', (Cr.D j).indicator (1 : Amb → ℝ) (v - g) -
      (Cr.D j).indicator 1 v * (Cr.D j).indicator 1 (v - g) = 0 := by
    have h0 : ∫ v, ((Cr.D j).indicator (1 : Amb → ℝ) (v - g) -
        (Cr.D j).indicator 1 v * (Cr.D j).indicator 1 (v - g)) ∂μ' = 0 := by
      rw [integral_sub iB iC, hIj, L.integral_sub_shift hg (mI j),
        integral_indicator_one (Cr.measD j), sub_self]
    refine (integral_eq_zero_iff_of_nonneg (fun v => ?_) (iB.sub iC)).1 h0
    have a := ind01 (Cr.D j) v; have b := ind01 (Cr.D j) (v - g)
    show (0 : ℝ) ≤ (Cr.D j).indicator 1 (v - g) - (Cr.D j).indicator 1 v * (Cr.D j).indicator 1 (v - g)
    nlinarith [a.1, a.2, b.1, b.2]
  refine L.period_add hg (Cr.measD j) ?_
  filter_upwards [hA, hB] with v ha hb
  constructor
  · intro h
    by_contra hv
    rw [indicator_of_mem h, indicator_of_notMem hv] at hb; simp at hb
  · intro h
    by_contra hv
    rw [indicator_of_mem h, indicator_of_notMem hv] at ha; simp at ha

/-! ### 3.4, step 2: a common period vanishes coordinatewise (for `theLimitGroup`) -/

/-- A nonzero coordinate frequency is a big frequency of its level. -/
theorem seqFreq_mem_bigFreq (F : FailSeq) (n m : ℕ) (h : seqFreq F n m ≠ 0) :
    seqFreq F n m ∈ @bigFreq (F.p n) (F.fact n) (F.X · n) (Nat.unpair m).1 := by
  have := F.fact n
  simp only [seqFreq, coordFreq] at h ⊢
  set l := (bigFreq (F.X · n) (Nat.unpair m).1).toList
  by_cases hr : (Nat.unpair m).2 < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact Finset.mem_toList.1 (List.getElem_mem hr)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hr), Option.getD_none] at h
    exact absurd rfl h

/-- The `m`-th phase as a continuous function. -/
noncomputable def phase (m : ℕ) : Amb → ℂ := fun v => ((AddCircle.toCircle (v m) : Circle) : ℂ)

theorem continuous_phase (m : ℕ) : Continuous (phase m) :=
  continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp (continuous_apply m))

theorem norm_phase (m : ℕ) (v : Amb) : ‖phase m v‖ = 1 := by simp [phase]

/-- The `m`-th Fourier coefficient of a set under `μ`. -/
noncomputable def coefD {F : FailSeq} (L : LimitGroup F) (D : Set Amb) (m : ℕ) : ℂ :=
  ∫ v, Complex.ofReal (D.indicator (1 : Amb → ℝ) v) * phase m v ∂(L.μ : Measure Amb)

theorem integrable_ind_phase {F : FailSeq} (L : LimitGroup F) {D : Set Amb} (hD : MeasurableSet D)
    (m : ℕ) : Integrable (fun v => Complex.ofReal (D.indicator (1 : Amb → ℝ) v) * phase m v)
      (L.μ : Measure Amb) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((Complex.measurable_ofReal.comp (measurable_one.indicator hD)).mul
      (continuous_phase m).measurable).aestronglyMeasurable
  · rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ind01 D v).1]
    exact (ind01 D v).2

/-- Periodicity rotates the coefficient: `c = e(g_m) c`. -/
theorem coefD_period {F : FailSeq} (L : LimitGroup F) {D : Set Amb} (hD : MeasurableSet D)
    {g : Amb} (hg : g ∈ L.G) (hper : ∀ᵐ x ∂(L.μ : Measure Amb), x ∈ D ↔ x + g ∈ D) (m : ℕ) :
    coefD L D m = coefD L D m * phase m g := by
  have hsub := L.period_sub hg hD hper
  have h1 : coefD L D m = ∫ v, Complex.ofReal (D.indicator (1 : Amb → ℝ) (v - g)) * phase m v
      ∂(L.μ : Measure Amb) := by
    refine integral_congr_ae (hsub.mono fun v hv => ?_)
    simp only
    by_cases h : v ∈ D
    · rw [indicator_of_mem h, indicator_of_mem (hv.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hv.1 h'))]
  conv_lhs => rw [h1]
  have hinv := L.invariant g hg
  conv_lhs => rw [← hinv]
  have hm := integral_map (μ := (L.μ : Measure Amb)) (φ := fun x => x + g)
    (measurable_add_const g).aemeasurable
    (f := fun v => Complex.ofReal (D.indicator (1 : Amb → ℝ) (v - g)) * phase m v)
    (((Complex.measurable_ofReal.comp ((measurable_one.indicator hD).comp
      (measurable_sub_const g))).mul (continuous_phase m).measurable).aestronglyMeasurable)
  rw [hm]
  simp only [add_sub_cancel_right, coefD, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [phase, Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
  ring

/-- The grid Fourier coefficients converge to `coefD`. -/
theorem tendsto_coef {F : FailSeq} (L : LimitGroup F) (S : (n : ℕ) → Finset (ZMod (F.p n)))
    {D : Set Amb} (hD : MeasurableSet D)
    (hw : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (L.φ n) (S n) f) Uf
      (𝓝 (∫ x in D, f x ∂(L.μ : Measure Amb)))) (m : ℕ) :
    Tendsto (fun n => ((F.p n : ℂ))⁻¹ * ∑ x ∈ S n, phase m (L.φ n x)) Uf (𝓝 (coefD L D m)) := by
  set fR : C(Amb, ℝ) := ⟨fun v => (phase m v).re, Complex.continuous_re.comp (continuous_phase m)⟩
  set fI : C(Amb, ℝ) := ⟨fun v => (phase m v).im, Complex.continuous_im.comp (continuous_phase m)⟩
  have hR := hw fR
  have hI := hw fI
  have hc : Tendsto (fun n => (gridAvg (L.φ n) (S n) fR : ℂ) + (gridAvg (L.φ n) (S n) fI : ℂ) *
      Complex.I) Uf (𝓝 ((∫ x in D, fR x ∂(L.μ : Measure Amb) : ℝ) +
        (∫ x in D, fI x ∂(L.μ : Measure Amb) : ℝ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hR).add
      (((Complex.continuous_ofReal.tendsto _).comp hI).mul_const _)
  have hlim : ((∫ x in D, fR x ∂(L.μ : Measure Amb) : ℝ) : ℂ) +
      (∫ x in D, fI x ∂(L.μ : Measure Amb) : ℝ) * Complex.I = coefD L D m := by
    have hi := integrable_ind_phase L hD m
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
      have hre := integral_re hi
      simp only [RCLike.re_to_complex] at hre
      rw [coefD, ← hre, ← integral_indicator hD]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      by_cases hv : v ∈ D <;> simp [hv, fR]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, zero_mul]
      have him := integral_im hi
      simp only [RCLike.im_to_complex] at him
      rw [coefD, ← him, ← integral_indicator hD]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      by_cases hv : v ∈ D <;> simp [hv, fI]
  rw [← hlim]
  refine hc.congr fun n => ?_
  have := F.fact n
  unfold gridAvg
  apply Complex.ext <;> simp [fR, fI, Finset.mul_sum, Complex.mul_re, Complex.mul_im]

/-- **3.4**: the field `aperiodic` of `GoodLimit` for `theLimitGroup F`. -/
theorem aperiodic' (hRE : RunExchangeHyp) (hLD : LowDensityHyp) (F : FailSeq)
    (Cr : LimitCores F (theLimitGroup F)) (i : Fin 3) (g : Amb) (hg : g ∈ (theLimitGroup F).G)
    (hper : ∀ᵐ x ∂((theLimitGroup F).μ : Measure Amb), x ∈ Cr.D i ↔ x + g ∈ Cr.D i) : g = 0 := by
  have hall := fun j => period_all hRE hLD Cr hg hper j
  funext m
  show g m = 0
  have hφ : ∀ n (x : ZMod (F.p n)), ((theLimitGroup F).φ n x) m =
      @ZMod.toAddCircle (F.p n) ⟨(F.fact n).out.ne_zero⟩ (seqFreq F n m * x) := fun n x => rfl
  rcases Uf_em (fun n => seqFreq F n m = 0) with hA | hB
  · by_contra hgm
    have hU : IsOpen {v : Amb | v m ≠ 0} := isOpen_ne_fun (continuous_apply m) continuous_const
    have := (theLimitGroup F).dense _ hU ⟨g, hgm, hg⟩
    refine Uf_false ?_
    filter_upwards [this, hA] with n hn hn0
    obtain ⟨_, hv, x, rfl⟩ := hn
    apply hv
    rw [hφ, hn0, zero_mul, map_zero]
  · -- a side with a large coefficient at coordinate `m`
    set l := (Nat.unpair m).1
    have hbig : ∀ᶠ n in Uf, ∃ j : Fin 3, (F.p n : ℝ) / (l + 1) ≤
        ‖∑ x ∈ F.X j n, @chi (F.p n) (F.fact n) (seqFreq F n m) x‖ := by
      filter_upwards [hB] with n hn
      have := seqFreq_mem_bigFreq F n m hn
      simp only [bigFreq, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, ∀ᶠ n in Uf, (F.p n : ℝ) / (l + 1) ≤
        ‖∑ x ∈ F.X j n, @chi (F.p n) (F.fact n) (seqFreq F n m) x‖ := by
      by_contra hno
      push Not at hno
      refine Uf_false ?_
      filter_upwards [hbig, hno 0, hno 1, hno 2] with n hn a0 a1 a2
      obtain ⟨k, hk⟩ := hn
      fin_cases k
      · exact absurd hk (not_le.2 a0)
      · exact absurd hk (not_le.2 a1)
      · exact absurd hk (not_le.2 a2)
    have hcoef := tendsto_coef (theLimitGroup F) (F.X j) (Cr.measD j) (Cr.weak j) m
    have hlow : 1 / ((l : ℝ) + 1) ≤ ‖coefD (theLimitGroup F) (Cr.D j) m‖ := by
      refine ge_of_tendsto ((continuous_norm.tendsto _).comp hcoef) ?_
      filter_upwards [hj] with n hn
      have := F.fact n
      have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
      have e : ∑ x ∈ F.X j n, phase m ((theLimitGroup F).φ n x) =
          ∑ x ∈ F.X j n, @chi (F.p n) (F.fact n) (seqFreq F n m) x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have := chi_freq_eq F (theLimitGroup F) n m 1 x
        simp only [Nat.cast_one, one_mul, one_nsmul] at this
        exact this.symm
      simp only [Function.comp_apply, e, norm_mul, norm_inv, Complex.norm_natCast]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (l : ℝ) + 1)] at hn
      rw [le_inv_mul_iff₀ hp]
      calc (F.p n : ℝ) * (1 / ((l : ℝ) + 1)) = F.p n / (l + 1) := by ring
        _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; exact hn
    have hne : coefD (theLimitGroup F) (Cr.D j) m ≠ 0 := by
      intro h; rw [h, norm_zero] at hlow
      have : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
      linarith
    have hrot := coefD_period (theLimitGroup F) (Cr.measD j) hg (hall j) m
    have h1 : phase m g = 1 := by
      have := mul_left_cancel₀ hne (hrot.symm.trans (mul_one _).symm)
      exact this
    have h2 : AddCircle.toCircle (g m) = AddCircle.toCircle (0 : UnitAddCircle) := by
      rw [AddCircle.toCircle_zero]; exact Circle.ext h1
    exact AddCircle.injective_toCircle one_ne_zero h2

end BridgePlan
