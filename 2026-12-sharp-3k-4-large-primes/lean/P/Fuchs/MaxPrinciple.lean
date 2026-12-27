import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# M4 piece 4: the maximum principle at the punctures (B2.3e; QUARTER Q5)

Source: geometry/unitarytest.md l.160–167 ("The squared norm of `P(F(z))` is single-valued by unitary
monodromy and subharmonic by holomorphy on local branches. It extends subharmonically to the three
singular points because it is bounded above there, with value zero at one. By the maximum principle
on the sphere it is identically zero."); quarter/unitary.md l.160–171 (bounded at one ⇒ constant).

No subharmonic functions are used (mathlib has none at this commit). The multivalued map `P(F)` is
replaced by its single-valued norm `g : ℂ → ℝ`, with:

* `LocallyNormHol E g U`: near every point of `U`, `g = ‖h‖` with `h` holomorphic into `E`
  (the local branches of `P(F)`; `E` carries a norm invariant under the monodromy);
* at a puncture, a holomorphic `H` in the logarithmic coordinate (`z = exp w` at `0` and `∞`,
  `z = 1 + exp w` at `1`) on a half-plane with `g = ‖H‖` there, and `g` bounded near the puncture
  (`LogBoundedAtZero`, `LogBoundedAtInfty`, `LogBoundedAtOne`). For `P(F)` these come from the local
  Frobenius bases (`z^{x_α} U_α(z)` is holomorphic in `w = log z`).

Main statements:
* `norm_le_of_left_halfPlane`: Phragmén–Lindelöf in a left half-plane for bounded maps (from
  mathlib's `PhragmenLindelof.right_half_plane_of_bounded_on_real`);
* `eqOn_of_isMaxOn`: maximum principle for `g` on a connected open set;
* `eq_zero_of_punctures` (unitarytest.md l.160–167): bounded near `0` and `∞`, `g → 0` at `1`
  ⇒ `g = 0` on `ℂ ∖ {0, 1}`;
* `exists_const_of_punctures` (QUARTER Q5, norm part): bounded near `0`, `1`, `∞` ⇒ `g` constant.
-/

open Set Filter Topology Complex Metric

namespace Fuchs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (E) in
/-- `g` is, near every point of `U`, the norm of a holomorphic map into `E`. -/
def LocallyNormHol (g : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ∃ h : ℂ → E, (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ h w) ∧ ∀ᶠ w in 𝓝 z, g w = ‖h w‖

variable (E) in
/-- Near `0`: `g (exp w) = ‖H w‖` on a left half-plane, `H` holomorphic, `g` bounded near `0`. -/
def LogBoundedAtZero (g : ℂ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ H : ℂ → E, DifferentiableOn ℂ H {w | w.re < c} ∧
    (∀ w : ℂ, w.re < c → g (exp w) = ‖H w‖) ∧
    BddAbove (g '' {z | z ≠ 0 ∧ ‖z‖ < Real.exp c})

variable (E) in
/-- Near `∞`: `g (exp w) = ‖H w‖` on a right half-plane, `H` holomorphic, `g` bounded near `∞`. -/
def LogBoundedAtInfty (g : ℂ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ H : ℂ → E, DifferentiableOn ℂ H {w | c < w.re} ∧
    (∀ w : ℂ, c < w.re → g (exp w) = ‖H w‖) ∧
    BddAbove (g '' {z | Real.exp c < ‖z‖})

variable (E) in
/-- Near `1`: `g (1 + exp w) = ‖H w‖` on a left half-plane, `H` holomorphic, `g` bounded near `1`. -/
def LogBoundedAtOne (g : ℂ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ H : ℂ → E, DifferentiableOn ℂ H {w | w.re < c} ∧
    (∀ w : ℂ, w.re < c → g (1 + exp w) = ‖H w‖) ∧
    BddAbove (g '' {z | z ≠ 1 ∧ ‖z - 1‖ < Real.exp c})

/-- Phragmén–Lindelöf in a left half-plane, for bounded holomorphic maps. -/
theorem norm_le_of_left_halfPlane {H : ℂ → E} {c c' C : ℝ} (hcc' : c < c')
    (hd : DifferentiableOn ℂ H {w | w.re < c'})
    (hb : BddAbove ((fun w => ‖H w‖) '' {w | w.re < c'}))
    (hline : ∀ y : ℝ, ‖H (c + y * I)‖ ≤ C) {w : ℂ} (hw : w.re ≤ c) : ‖H w‖ ≤ C := by
  obtain ⟨B, hB⟩ := hb
  have hB' : ∀ w : ℂ, w.re < c' → ‖H w‖ ≤ B := fun w hw => hB ⟨w, hw, rfl⟩
  set f : ℂ → E := fun ζ => H (c - ζ)
  have hf : DifferentiableOn ℂ f {ζ | c - c' < ζ.re} := by
    refine hd.comp ((differentiable_const _).sub differentiable_id).differentiableOn ?_
    intro ζ hζ; simp only [mem_ofPred_eq, sub_re, ofReal_re] at hζ ⊢; linarith
  have hcl : closure {ζ : ℂ | 0 < ζ.re} ⊆ {ζ | c - c' < ζ.re} := by
    refine (closure_minimal (fun ζ hζ => show (0 : ℝ) ≤ ζ.re from le_of_lt hζ) (isClosed_le continuous_const
      continuous_re)).trans fun ζ hζ => ?_
    simp only [mem_ofPred_eq] at hζ ⊢; linarith
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := f) (C := C)
    (z := (c : ℂ) - w) ((hf.mono hcl).diffContOnCl) ⟨0, by norm_num, 0, ?_⟩ ?_ ?_ ?_
  · simpa [f] using key
  · refine Asymptotics.IsBigO.of_bound B (eventually_inf_principal.2
      (Eventually.of_forall fun ζ hζ => ?_))
    simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
    refine hB' _ ?_
    simp only [mem_ofPred_eq] at hζ; simp only [sub_re, ofReal_re]; linarith
  · refine isBoundedUnder_of_eventually_le (a := B) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    refine hB' _ ?_
    simp only [sub_re, ofReal_re]; linarith
  · intro y
    have := hline (-y)
    simpa [f, sub_eq_add_neg] using this
  · simp only [sub_re, ofReal_re]; linarith

theorem LocallyNormHol.continuousAt {g : ℂ → ℝ} {U : Set ℂ} (hg : LocallyNormHol E g U)
    {z : ℂ} (hz : z ∈ U) : ContinuousAt g z := by
  obtain ⟨h, hd, heq⟩ := hg z hz
  exact (hd.self_of_nhds.continuousAt.norm).congr (heq.mono fun _ h => h.symm)

theorem LocallyNormHol.nonneg {g : ℂ → ℝ} {U : Set ℂ} (hg : LocallyNormHol E g U)
    {z : ℂ} (hz : z ∈ U) : 0 ≤ g z := by
  obtain ⟨h, -, heq⟩ := hg z hz
  rw [heq.self_of_nhds]; exact norm_nonneg _

/-- Maximum principle for a function that is locally the norm of a holomorphic map. -/
theorem eqOn_of_isMaxOn {g : ℂ → ℝ} {U : Set ℂ} (hU : IsPreconnected U) (ho : IsOpen U)
    (hg : LocallyNormHol E g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hmax : IsMaxOn g U z₀) :
    ∀ z ∈ U, g z = g z₀ := by
  set V := U ∩ {z | IsMaxOn g U z}
  have hV : ∀ x ∈ V, g x = g z₀ := fun x hx => le_antisymm (hmax hx.1) (hx.2 hz₀)
  suffices U ⊆ V from fun x hx => hV x (this hx)
  have hVo : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨h, hd, heq⟩ := hg z hz.1
    have hloc : IsLocalMax (norm ∘ h) z := by
      filter_upwards [heq, ho.mem_nhds hz.1] with y hy hyU
      simp only [Function.comp_apply, ← hy, ← heq.self_of_nhds]
      exact hz.2 hyU
    filter_upwards [norm_eventually_eq_of_isLocalMax hd hloc, heq, ho.mem_nhds hz.1]
      with y hy hgy hyU
    refine ⟨hyU, fun u hu => ?_⟩
    simp only [mem_ofPred_eq]
    rw [hgy, hy, ← heq.self_of_nhds]
    exact hz.2 hu
  set W := U ∩ {z | g z ≠ g z₀}
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [ho.mem_nhds hz.1, (hg.continuousAt hz.1).eventually_ne hz.2] with y h1 h2
    exact ⟨h1, h2⟩
  have hdVW : Disjoint V W := disjoint_left.mpr fun x hxV hxW => hxW.2 (hV x hxV)
  have hUVW : U ⊆ V ∪ W := fun x hx =>
    (eq_or_ne (g x) (g z₀)).imp (fun h => ⟨hx, fun y hy => (hmax hy).out.trans_eq h.symm⟩)
      (And.intro hx)
  exact hU.subset_left_of_subset_union hVo hWo hdVW hUVW ⟨z₀, hz₀, hz₀, hmax⟩

theorem norm_exp_add_mul_I (c y : ℝ) : ‖exp (c + y * I)‖ = Real.exp c := by
  rw [norm_exp]; simp

/-- Domination by a circle near `0`. -/
theorem LogBoundedAtZero.le_of_circle {g : ℂ → ℝ} (h0 : LogBoundedAtZero E g) :
    ∃ c₀ : ℝ, ∀ c ≤ c₀, ∀ M : ℝ, (∀ p : ℂ, ‖p‖ = Real.exp c → g p ≤ M) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp c → g z ≤ M := by
  obtain ⟨c', H, hd, heq, hb⟩ := h0
  refine ⟨c' - 1, fun c hc M hM z hz hzc => ?_⟩
  have hb' : BddAbove ((fun w => ‖H w‖) '' {w | w.re < c'}) := by
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    show ‖H w‖ ≤ B
    rw [← heq w hw]
    exact hB ⟨exp w, ⟨exp_ne_zero w, by rw [norm_exp]; exact Real.exp_lt_exp.mpr hw⟩, rfl⟩
  have := norm_le_of_left_halfPlane (H := H) (c := c) (c' := c') (C := M) (by linarith) hd hb'
    (fun y => by
      rw [← heq _ (by simp; linarith)]
      exact hM _ (norm_exp_add_mul_I c y)) (w := log z) (by
      rw [log_re]
      exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr hzc)
  rwa [← heq _ (by rw [log_re]; linarith [(Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr hzc]),
    exp_log hz] at this

/-- Domination by a circle near `∞`. -/
theorem LogBoundedAtInfty.le_of_circle {g : ℂ → ℝ} (hinf : LogBoundedAtInfty E g) :
    ∃ c₀ : ℝ, ∀ c ≥ c₀, ∀ M : ℝ, (∀ p : ℂ, ‖p‖ = Real.exp c → g p ≤ M) →
      ∀ z : ℂ, Real.exp c ≤ ‖z‖ → g z ≤ M := by
  obtain ⟨c', H, hd, heq, hb⟩ := hinf
  refine ⟨c' + 1, fun c hc M hM z hzc => ?_⟩
  have hz : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos c).trans_le hzc)
  set H' : ℂ → E := fun w => H (-w)
  have hd' : DifferentiableOn ℂ H' {w | w.re < -c'} := by
    refine hd.comp differentiable_neg.differentiableOn fun w hw => ?_
    simp only [mem_ofPred_eq, neg_re] at hw ⊢; linarith
  have heq' : ∀ w : ℂ, w.re < -c' → g (exp (-w)) = ‖H' w‖ := fun w hw =>
    heq (-w) (by simp only [neg_re]; linarith)
  have hb' : BddAbove ((fun w => ‖H' w‖) '' {w | w.re < -c'}) := by
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    show ‖H' w‖ ≤ B
    rw [← heq' w hw]
    have hw' : w.re < -c' := hw
    exact hB ⟨exp (-w), show Real.exp c' < ‖exp (-w)‖ by
      rw [norm_exp, neg_re]; exact Real.exp_lt_exp.mpr (by linarith), rfl⟩
  have hlog : c ≤ (log z).re := by
    rw [log_re]; exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr hz)).mpr hzc
  have := norm_le_of_left_halfPlane (H := H') (c := -c) (c' := -c') (C := M) (by linarith) hd' hb'
    (fun y => by
      rw [← heq' _ (by simp; linarith)]
      refine hM _ ?_
      rw [norm_exp]; simp) (w := -log z) (by simp only [neg_re]; linarith)
  rwa [← heq' _ (by simp only [neg_re]; linarith), neg_neg, exp_log hz] at this

/-- Domination by a circle near `1`. -/
theorem LogBoundedAtOne.le_of_circle {g : ℂ → ℝ} (h1 : LogBoundedAtOne E g) :
    ∃ c₀ : ℝ, ∀ c ≤ c₀, ∀ M : ℝ, (∀ p : ℂ, ‖p - 1‖ = Real.exp c → g p ≤ M) →
      ∀ z : ℂ, z ≠ 1 → ‖z - 1‖ ≤ Real.exp c → g z ≤ M := by
  obtain ⟨c', H, hd, heq, hb⟩ := h1
  have h0 : LogBoundedAtZero E (fun z => g (1 + z)) := by
    refine ⟨c', H, hd, heq, ?_⟩
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, ?_⟩
    rintro _ ⟨z, ⟨hz, hzc⟩, rfl⟩
    exact hB ⟨1 + z, ⟨by simpa using hz, by simpa using hzc⟩, rfl⟩
  obtain ⟨c₀, hc₀⟩ := h0.le_of_circle
  refine ⟨c₀, fun c hc M hM z hz hzc => ?_⟩
  have := hc₀ c hc M (fun p hp => hM (1 + p) (by simpa using hp)) (z - 1) (sub_ne_zero.mpr hz) hzc
  simpa using this

/-- The connected open set `ℂ ∖ {0, 1}`. -/
theorem isPreconnected_compl_zero_one : IsPreconnected ({0, 1}ᶜ : Set ℂ) :=
  (((countable_singleton (1 : ℂ)).insert (0 : ℂ)).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

theorem isOpen_compl_zero_one : IsOpen ({0, 1}ᶜ : Set ℂ) :=
  (Set.toFinite _).isClosed.isOpen_compl

/-- The compact set `{r ≤ ‖z‖ ≤ R, ρ ≤ ‖z − 1‖}`. -/
theorem isCompact_annulus (r R ρ : ℝ) :
    IsCompact {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R ∧ ρ ≤ ‖z - 1‖} := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · refine ((isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)))
  · exact (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz => by
      simpa using hz.2.1

theorem norm_le_norm_sub_one_add_one (p : ℂ) : ‖p‖ ≤ ‖p - 1‖ + 1 := by
  simpa using norm_add_le (p - 1) 1

theorem one_le_norm_add_norm_sub_one (p : ℂ) : 1 ≤ ‖p‖ + ‖p - 1‖ := by
  simpa using norm_sub_le p (p - 1)

/-- If `g` on `U` is dominated by its values on a compact nonempty `K ⊆ U`, the maximum on `U` is
attained. -/
theorem exists_isMaxOn_of_dominated {g : ℂ → ℝ} {U K : Set ℂ} (hg : LocallyNormHol E g U)
    (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U)
    (hout : ∀ M : ℝ, (∀ p ∈ K, g p ≤ M) → ∀ z ∈ U, g z ≤ M) :
    ∃ z₀ ∈ K, IsMaxOn g U z₀ := by
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne
    (fun z hz => (hg.continuousAt (hKU hz)).continuousWithinAt)
  exact ⟨z₀, hz₀, fun z hz => hout (g z₀) (fun p hp => hmax hp) z hz⟩

/-- unitarytest.md l.160–167: bounded near `0` and `∞` and tending to `0` at `1` forces `g = 0`. -/
theorem eq_zero_of_punctures {g : ℂ → ℝ} (hg : LocallyNormHol E g {0, 1}ᶜ)
    (h0 : LogBoundedAtZero E g) (hinf : LogBoundedAtInfty E g)
    (h1 : Tendsto g (𝓝[≠] 1) (𝓝 0)) : ∀ z, z ≠ 0 → z ≠ 1 → g z = 0 := by
  intro z₁ hz₁0 hz₁1
  have hU₁ : z₁ ∈ ({0, 1}ᶜ : Set ℂ) := by simp [hz₁0, hz₁1]
  by_contra hne
  have hpos : 0 < g z₁ := lt_of_le_of_ne (hg.nonneg hU₁) (Ne.symm hne)
  -- a disc around `1` where `g < g z₁`
  obtain ⟨ρ, hρ, hρg⟩ : ∃ ρ > 0, ∀ z : ℂ, z ≠ 1 → ‖z - 1‖ < ρ → g z < g z₁ := by
    have := h1.eventually (gt_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨ρ, hρ, h⟩ := this
    exact ⟨ρ, hρ, fun z hz hzρ => h (by rwa [dist_eq_norm]) hz⟩
  have hz₁ρ : ρ ≤ ‖z₁ - 1‖ := le_of_not_gt fun h => lt_irrefl _ (hρg z₁ hz₁1 h)
  obtain ⟨a₀, ha₀⟩ := h0.le_of_circle
  obtain ⟨aI, haI⟩ := hinf.le_of_circle
  have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁0
  set c₀ := min a₀ (min (Real.log (1 / 2)) (Real.log ‖z₁‖))
  set cI := max aI (max (Real.log 2) (Real.log ‖z₁‖))
  set r := Real.exp c₀
  set R := Real.exp cI
  have hr_half : r ≤ 1 / 2 := by
    have : c₀ ≤ Real.log (1 / 2) := (min_le_right _ _).trans (min_le_left _ _)
    calc r ≤ Real.exp (Real.log (1 / 2)) := Real.exp_le_exp.mpr this
      _ = 1 / 2 := Real.exp_log (by norm_num)
  have hr₁ : r ≤ ‖z₁‖ := by
    have : c₀ ≤ Real.log ‖z₁‖ := (min_le_right _ _).trans (min_le_right _ _)
    calc r ≤ Real.exp (Real.log ‖z₁‖) := Real.exp_le_exp.mpr this
      _ = ‖z₁‖ := Real.exp_log hn₁
  have hR_two : 2 ≤ R := by
    have : Real.log 2 ≤ cI := (le_max_left _ _).trans (le_max_right _ _)
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ R := Real.exp_le_exp.mpr this
  have hR₁ : ‖z₁‖ ≤ R := by
    have : Real.log ‖z₁‖ ≤ cI := (le_max_right _ _).trans (le_max_right _ _)
    calc ‖z₁‖ = Real.exp (Real.log ‖z₁‖) := (Real.exp_log hn₁).symm
      _ ≤ R := Real.exp_le_exp.mpr this
  have hr_pos : 0 < r := Real.exp_pos _
  set K := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R ∧ ρ ≤ ‖z - 1‖}
  have hz₁K : z₁ ∈ K := ⟨hr₁, hR₁, hz₁ρ⟩
  have hKU : K ⊆ {0, 1}ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; have := hz.1; simp only [norm_zero] at this; linarith
    · subst h; have := hz.2.2; simp only [sub_self, norm_zero] at this; linarith
  -- a point of the circle is either in `K` or close to `1`
  have hcirc : ∀ M : ℝ, (∀ p ∈ K, g p ≤ M) → ∀ p : ℂ, p ≠ 1 → r ≤ ‖p‖ → ‖p‖ ≤ R → g p ≤ M := by
    intro M hM p hp1 hrp hpR
    by_cases hpρ : ρ ≤ ‖p - 1‖
    · exact hM p ⟨hrp, hpR, hpρ⟩
    · exact (hρg p hp1 (lt_of_not_ge hpρ)).le.trans (hM z₁ hz₁K)
  obtain ⟨z₀, hz₀K, hmax⟩ := exists_isMaxOn_of_dominated hg (isCompact_annulus r R ρ)
    ⟨z₁, hz₁K⟩ hKU (by
      intro M hM z hz
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
      by_cases hzr : ‖z‖ ≤ r
      · refine ha₀ c₀ (min_le_left _ _) M (fun p hp => ?_) z hz.1 hzr
        refine hcirc M hM p (fun h => ?_) hp.ge (hp.le.trans (by linarith))
        subst h; simp at hp; linarith
      by_cases hzR : R ≤ ‖z‖
      · refine haI cI (le_max_left _ _) M (fun p hp => ?_) z hzR
        refine hcirc M hM p (fun h => ?_) (by linarith [hp.ge]) hp.le
        subst h; simp at hp; linarith
      by_cases hzρ : ρ ≤ ‖z - 1‖
      · exact hM z ⟨(lt_of_not_ge hzr).le, (lt_of_not_ge hzR).le, hzρ⟩
      · exact (hρg z hz.2 (lt_of_not_ge hzρ)).le.trans (hM z₁ hz₁K))
  have hconst := eqOn_of_isMaxOn isPreconnected_compl_zero_one isOpen_compl_zero_one hg
    (hKU hz₀K) hmax
  -- the point `1 + ρ/2`
  set q : ℂ := 1 + ((ρ / 2 : ℝ) : ℂ)
  have hq1 : q ≠ 1 := by simp [q, hρ.ne']
  have hqn : ‖q - 1‖ = ρ / 2 := by simp [q, abs_of_pos hρ]
  have hq0 : q ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [q] at this
    linarith
  have hqU : q ∈ ({0, 1}ᶜ : Set ℂ) := by simp [hq0, hq1]
  have h1q := hρg q hq1 (by rw [hqn]; linarith)
  have h2q := hconst q hqU
  have h3 : g z₁ ≤ g z₀ := hmax (hKU hz₁K)
  linarith

/-- QUARTER Q5 (norm part): bounded near the three punctures forces `g` to be constant. -/
theorem exists_const_of_punctures {g : ℂ → ℝ} (hg : LocallyNormHol E g {0, 1}ᶜ)
    (h0 : LogBoundedAtZero E g) (hinf : LogBoundedAtInfty E g) (h1 : LogBoundedAtOne E g) :
    ∃ C : ℝ, ∀ z, z ≠ 0 → z ≠ 1 → g z = C := by
  obtain ⟨a₀, ha₀⟩ := h0.le_of_circle
  obtain ⟨aI, haI⟩ := hinf.le_of_circle
  obtain ⟨a₁, ha₁⟩ := h1.le_of_circle
  set c₀ := min a₀ (Real.log (1 / 2))
  set c₁ := min a₁ (Real.log (1 / 2))
  set cI := max aI (Real.log 2)
  set r := Real.exp c₀
  set r₁ := Real.exp c₁
  set R := Real.exp cI
  have hhalf : ∀ c ≤ Real.log (1 / 2), Real.exp c ≤ 1 / 2 := fun c hc =>
    (Real.exp_le_exp.mpr hc).trans_eq (Real.exp_log (by norm_num))
  have hr : r ≤ 1 / 2 := hhalf _ (min_le_right _ _)
  have hr₁ : r₁ ≤ 1 / 2 := hhalf _ (min_le_right _ _)
  have hR : 2 ≤ R := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm.trans_le
    (Real.exp_le_exp.mpr (le_max_right _ _))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr₁_pos : 0 < r₁ := Real.exp_pos _
  set K := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R ∧ r₁ ≤ ‖z - 1‖}
  have hKU : K ⊆ {0, 1}ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; have := hz.1; simp only [norm_zero] at this; linarith
    · subst h; have := hz.2.2; simp only [sub_self, norm_zero] at this; linarith
  have hm1K : (-1 : ℂ) ∈ K := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> linarith
  obtain ⟨z₀, hz₀K, hmax⟩ := exists_isMaxOn_of_dominated hg (isCompact_annulus r R r₁)
    ⟨-1, hm1K⟩ hKU (by
      intro M hM z hz
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
      by_cases hzr : ‖z‖ ≤ r
      · refine ha₀ c₀ (min_le_left _ _) M (fun p hp => hM p ⟨hp.ge, by linarith, ?_⟩) z hz.1 hzr
        linarith [one_le_norm_add_norm_sub_one p]
      by_cases hzR : R ≤ ‖z‖
      · refine haI cI (le_max_left _ _) M (fun p hp => hM p ⟨by linarith, hp.le, ?_⟩) z hzR
        linarith [norm_le_norm_sub_one_add_one p]
      by_cases hz1 : ‖z - 1‖ ≤ r₁
      · refine ha₁ c₁ (min_le_left _ _) M (fun p hp => hM p ⟨?_, ?_, hp.ge⟩) z hz.2 hz1
        · linarith [one_le_norm_add_norm_sub_one p]
        · linarith [norm_le_norm_sub_one_add_one p]
      · exact hM z ⟨(lt_of_not_ge hzr).le, (lt_of_not_ge hzR).le, (lt_of_not_ge hz1).le⟩)
  refine ⟨g z₀, fun z hz0 hz1 => ?_⟩
  exact eqOn_of_isMaxOn isPreconnected_compl_zero_one isOpen_compl_zero_one hg (hKU hz₀K) hmax z
    (by simp [hz0, hz1])

end Fuchs
