import P.Bridge.Windows.All2

/-!
# Phases, bands and holes on the limit group (set-up for w5 Lemma orderholes, 4.4)

For the limit group `G` (Haar probability `μ`) and a character `χ : Amb → 𝕋` mapping `G` onto `𝕋`:

* `lift : 𝕋 → [0,1)`, the phase `θ x = lift (χ x)`; phases add (`theta_add`) and subtract
  (`theta_sub`) without wrap-around when the result stays in `[0,1)`;
* `measure_theta`: `μ (θ⁻¹ E) = volume (E ∩ [0,1))`;
* `measure_neg`, `measure_reflect`: `μ` is invariant under `x ↦ -x` and `x ↦ w - x` (`w ∈ G`);
* `gint`: the interior relative to `G`; `mem_closure_gint`, `measure_pos_of_gint_closure`;
* `missing_null`: if `w ∈ G` is not in `gint A + gint B`, then `μ {x | x ∈ A ∧ w - x ∈ B} = 0`
  (sets with null frontier);
* `missing_test`: the inclusion–exclusion identity behind w5 (oh0).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

/-! ### The phase lift -/

/-- The lift `𝕋 → [0,1)`. -/
noncomputable def lift (y : 𝕋) : ℝ := (AddCircle.equivIco 1 0 y : ℝ)

lemma lift_mem (y : 𝕋) : lift y ∈ Ico (0 : ℝ) 1 := by
  have := (AddCircle.equivIco 1 (0 : ℝ) y).2; simpa [lift] using this

lemma lift_nonneg (y : 𝕋) : 0 ≤ lift y := (lift_mem y).1
lemma lift_lt_one (y : 𝕋) : lift y < 1 := (lift_mem y).2

lemma coe_lift (y : 𝕋) : ((lift y : ℝ) : 𝕋) = y := by
  unfold lift; exact AddCircle.coe_equivIco

lemma lift_coe {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : lift (t : 𝕋) = t := by
  unfold lift
  rw [AddCircle.equivIco_coe_eq (show t ∈ Ico (0 : ℝ) (0 + 1) by simp [h0, h1])]

lemma measurable_lift : Measurable lift :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable

lemma coe_eq_iff_lift {y : 𝕋} {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : y = (t : 𝕋) ↔ lift y = t := by
  constructor
  · rintro rfl; exact lift_coe h0 h1
  · intro h; rw [← h, coe_lift]

/-- Preimages of subsets of `(0,1)` under `lift` are images. -/
lemma lift_preimage {E : Set ℝ} (hE : E ⊆ Ioo 0 1) :
    lift ⁻¹' E = ((↑) : ℝ → 𝕋) '' E := by
  ext y; constructor
  · intro hy; exact ⟨lift y, hy, coe_lift y⟩
  · rintro ⟨t, ht, rfl⟩
    show lift (t : 𝕋) ∈ E
    rw [lift_coe (hE ht).1.le (hE ht).2]; exact ht

lemma isOpen_lift_preimage {E : Set ℝ} (hE : E ⊆ Ioo 0 1) (ho : IsOpen E) :
    IsOpen (lift ⁻¹' E) := by
  rw [lift_preimage hE]; exact QuotientAddGroup.isOpenMap_coe _ ho

/-- `volume (lift⁻¹ E) = volume (E ∩ [0,1))`. -/
lemma volume_lift_preimage {E : Set ℝ} (hE : MeasurableSet E) :
    volume (lift ⁻¹' E) = volume (E ∩ Ico 0 1) := by
  have hm : MeasurableSet (lift ⁻¹' E) := measurable_lift hE
  have h1 := (UnitAddCircle.measurePreserving_mk 0).measure_preimage hm.nullMeasurableSet
  rw [← h1, zero_add, Measure.restrict_apply (hm.preimage AddCircle.measurable_mk')]
  -- both sides agree with `volume (E ∩ Ioo 0 1)`
  have hA : volume ((QuotientAddGroup.mk : ℝ → 𝕋) ⁻¹' (lift ⁻¹' E) ∩ Ioc 0 1) =
      volume (E ∩ Ioo 0 1) := by
    apply le_antisymm
    · calc _ ≤ volume (E ∩ Ioo 0 1 ∪ {1}) := by
            apply measure_mono
            rintro x ⟨hx, hx0, hx1⟩
            rcases hx1.lt_or_eq with h | h
            · left; refine ⟨?_, hx0, h⟩
              have : lift (x : 𝕋) = x := lift_coe hx0.le h
              simpa [this] using hx
            · right; exact h
        _ ≤ volume (E ∩ Ioo 0 1) + volume ({1} : Set ℝ) := measure_union_le _ _
        _ = volume (E ∩ Ioo 0 1) := by simp
    · apply measure_mono
      rintro x ⟨hx, hx0, hx1⟩
      refine ⟨?_, hx0, hx1.le⟩
      show lift (x : 𝕋) ∈ E
      rw [lift_coe hx0.le hx1]; exact hx
  rw [hA]
  apply le_antisymm (measure_mono (inter_subset_inter_right _ Ioo_subset_Ico_self))
  calc volume (E ∩ Ico 0 1) ≤ volume (E ∩ Ioo 0 1 ∪ {0}) := by
        apply measure_mono
        rintro x ⟨hx, hx0, hx1⟩
        rcases hx0.lt_or_eq with h | h
        · left; exact ⟨hx, h, hx1⟩
        · right; exact h.symm
    _ ≤ volume (E ∩ Ioo 0 1) + volume ({0} : Set ℝ) := measure_union_le _ _
    _ = volume (E ∩ Ioo 0 1) := by simp

/-! ### Phases of points of `Amb` -/

variable (χ : ContinuousAddMonoidHom Amb 𝕋)

/-- The phase `θ x ∈ [0,1)` of `x` for the character `χ`. -/
noncomputable def theta (x : Amb) : ℝ := lift (χ x)

lemma measurable_theta : Measurable (theta χ) :=
  measurable_lift.comp χ.continuous.measurable

lemma theta_nonneg (x : Amb) : 0 ≤ theta χ x := lift_nonneg _
lemma theta_lt_one (x : Amb) : theta χ x < 1 := lift_lt_one _

lemma chi_eq_theta (x : Amb) : χ x = ((theta χ x : ℝ) : 𝕋) := (coe_lift _).symm

lemma theta_add {x y : Amb} (h : theta χ x + theta χ y < 1) :
    theta χ (x + y) = theta χ x + theta χ y := by
  unfold theta
  rw [map_add, ← coe_lift (χ x), ← coe_lift (χ y), ← AddCircle.coe_add,
    lift_coe (add_nonneg (lift_nonneg _) (lift_nonneg _)) h, coe_lift, coe_lift]

lemma theta_sub {x y : Amb} (h : theta χ y ≤ theta χ x) :
    theta χ (x - y) = theta χ x - theta χ y := by
  unfold theta at *
  rw [map_sub, ← coe_lift (χ x), ← coe_lift (χ y), ← AddCircle.coe_sub,
    lift_coe (by linarith) (by linarith [lift_lt_one (χ x), lift_nonneg (χ y)]), coe_lift,
    coe_lift]

lemma theta_eq_of_chi {x : Amb} {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (h : χ x = (t : 𝕋)) :
    theta χ x = t := by
  unfold theta; rw [h, lift_coe h0 h1]

lemma isOpen_theta_preimage {E : Set ℝ} (hE : E ⊆ Ioo 0 1) (ho : IsOpen E) :
    IsOpen (theta χ ⁻¹' E) :=
  (isOpen_lift_preimage hE ho).preimage χ.continuous

/-! ### Measures on the limit group -/

variable {F : FailSeq} (hG : GoodLimit F)

local notation "𝝁" => (hG.L.μ : Measure Amb)

lemma measure_G_compl : 𝝁 (hG.L.G : Set Amb)ᶜ = 0 := hG.L.carried

lemma measure_inter_G (S : Set Amb) : 𝝁 (S ∩ hG.L.G) = 𝝁 S :=
  measure_inter_conull (measure_G_compl hG)

variable {χ}

/-- **Measure of a band.** -/
theorem measure_theta (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {E : Set ℝ}
    (hE : MeasurableSet E) : 𝝁 (theta χ ⁻¹' E) = volume (E ∩ Ico 0 1) := by
  rw [show theta χ ⁻¹' E = χ ⁻¹' (lift ⁻¹' E) from rfl,
    measure_band hG χ hsurj (measurable_lift hE), volume_lift_preimage hE]

lemma measureReal_theta (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {E : Set ℝ}
    (hE : MeasurableSet E) : Measure.real 𝝁 (theta χ ⁻¹' E) = volume.real (E ∩ Ico 0 1) := by
  rw [measureReal_def, measureReal_def, measure_theta hG hsurj hE]

lemma measureReal_theta_Icc (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b < 1) : Measure.real 𝝁 (theta χ ⁻¹' Icc a b) = max (b - a) 0 := by
  rw [measureReal_theta hG hsurj measurableSet_Icc,
    show Icc a b ∩ Ico 0 1 = Icc a b from inter_eq_left.2 (fun x hx => ⟨ha.trans hx.1, hx.2.trans_lt hb⟩),
    Real.volume_real_Icc]

lemma measureReal_theta_Ioo (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) : Measure.real 𝝁 (theta χ ⁻¹' Ioo a b) = max (b - a) 0 := by
  rw [measureReal_theta hG hsurj measurableSet_Ioo,
    show Ioo a b ∩ Ico 0 1 = Ioo a b from inter_eq_left.2 (fun x hx => ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩),
    Real.volume_real_Ioo]

lemma measure_theta_singleton (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (t : ℝ) :
    𝝁 (theta χ ⁻¹' {t}) = 0 := by
  rw [measure_theta hG hsurj (measurableSet_singleton t)]
  exact measure_mono_null inter_subset_left (Real.volume_singleton)

/-- Translation invariance (`g ∈ G`). -/
lemma measure_preimage_add (hS : MeasurableSet S) {g : Amb} (hg : g ∈ hG.L.G) :
    𝝁 ((fun x => x + g) ⁻¹' S) = 𝝁 S :=
  measure_preimage_add_G hG hg hS

lemma measure_neg_G : 𝝁 (-(hG.L.G : Set Amb))ᶜ = 0 := by
  have : (-(hG.L.G : Set Amb)) = hG.L.G := by
    ext x; simp [Set.mem_neg]
  rw [this]; exact measure_G_compl hG

/-- **`𝝁` is invariant under negation** (uniqueness of invariant probabilities, by Fubini). -/
theorem measure_neg {S : Set Amb} (hS : MeasurableSet S) : 𝝁 (-S) = 𝝁 S := by
  set ν : Measure Amb := 𝝁.map Neg.neg with hν
  have hνS : ∀ E, MeasurableSet E → ν E = 𝝁 (-E) := fun E hE => by
    rw [hν, Measure.map_apply measurable_neg hE]; rfl
  have hνG : ν (hG.L.G : Set Amb)ᶜ = 0 := by
    rw [hνS _ (hG.L.closed.measurableSet.compl), show -((hG.L.G : Set Amb)ᶜ) = (-(hG.L.G : Set Amb))ᶜ from by ext; simp]
    exact measure_neg_G hG
  have hνinv : ∀ g ∈ hG.L.G, ∀ E, MeasurableSet E → ν ((fun x => g + x) ⁻¹' E) = ν E := by
    intro g hg E hE
    rw [hνS _ (hE.preimage (measurable_const_add g)), hνS _ hE]
    have : -((fun x => g + x) ⁻¹' E) = (fun x => x + -g) ⁻¹' (-E) := by
      ext x; simp [Set.mem_neg, neg_add_eq_sub, sub_eq_add_neg, add_comm]
    rw [this, measure_preimage_add hG hE.neg (hG.L.G.neg_mem hg)]
  have hμinv : ∀ y ∈ hG.L.G, 𝝁 ((fun x => x + y) ⁻¹' S) = 𝝁 S := fun y hy =>
    measure_preimage_add hG hS hy
  have hmeas : Measurable (Function.uncurry fun x y : Amb => S.indicator (1 : Amb → ENNReal) (x + y)) :=
    (measurable_one.indicator hS).comp measurable_add
  have hswap := lintegral_lintegral_swap (μ := (hG.L.μ : Measure Amb)) (ν := ν) hmeas.aemeasurable
  have hL : ∀ x ∈ hG.L.G, ∫⁻ y, S.indicator (1 : Amb → ENNReal) (x + y) ∂ν = ν S := by
    intro x hx
    rw [show (fun y => S.indicator (1 : Amb → ENNReal) (x + y)) =
        ((fun y => x + y) ⁻¹' S).indicator 1 from funext fun y => rfl,
      lintegral_indicator_one (hS.preimage (measurable_const_add x)), hνinv x hx S hS]
  have hR : ∀ y ∈ hG.L.G, ∫⁻ x, S.indicator (1 : Amb → ENNReal) (x + y) ∂𝝁 = 𝝁 S := by
    intro y hy
    rw [show (fun x => S.indicator (1 : Amb → ENNReal) (x + y)) =
        ((fun x => x + y) ⁻¹' S).indicator 1 from funext fun x => rfl,
      lintegral_indicator_one (hS.preimage (measurable_add_const y)), hμinv y hy]
  have e1 : ∫⁻ x, ∫⁻ y, S.indicator (1 : Amb → ENNReal) (x + y) ∂ν ∂𝝁 = ν S := by
    rw [lintegral_congr_ae (g := fun _ => ν S)]
    · simp
    · filter_upwards [compl_mem_ae_iff.2 (measure_G_compl hG)] with x hx
      exact hL x (by simpa using hx)
  have e2 : ∫⁻ y, ∫⁻ x, S.indicator (1 : Amb → ENNReal) (x + y) ∂𝝁 ∂ν = 𝝁 S := by
    rw [lintegral_congr_ae (g := fun _ => 𝝁 S)]
    · have : ν univ = 1 := by rw [hν, Measure.map_apply measurable_neg MeasurableSet.univ]; simp
      simp [this]
    · filter_upwards [compl_mem_ae_iff.2 hνG] with y hy
      exact hR y (by simpa using hy)
  rw [← hνS S hS, ← e1, hswap, e2]

/-- **Reflection invariance**: `𝝁 {x | w - x ∈ S} = 𝝁 S` for `w ∈ G`. -/
theorem measure_reflect {S : Set Amb} (hS : MeasurableSet S) {w : Amb} (hw : w ∈ hG.L.G) :
    𝝁 ((fun x => w - x) ⁻¹' S) = 𝝁 S := by
  have : (fun x => w - x) ⁻¹' S = (fun x => x + -w) ⁻¹' (-S) := by
    ext x; simp [Set.mem_neg, sub_eq_add_neg, add_comm]
  rw [this, measure_preimage_add hG hS.neg (hG.L.G.neg_mem hw), measure_neg hG hS]

lemma measure_reflect_null {S : Set Amb} (hS : 𝝁 S = 0) {w : Amb} (hw : w ∈ hG.L.G) :
    𝝁 ((fun x => w - x) ⁻¹' S) = 0 := by
  refine measure_mono_null (preimage_mono (subset_toMeasurable 𝝁 S)) ?_
  rw [measure_reflect hG (measurableSet_toMeasurable _ _) hw, measure_toMeasurable, hS]

/-! ### Interiors relative to `G` -/

/-- The interior of `A` relative to `G`, as a subset of `Amb`. -/
def gint (G A : Set Amb) : Set Amb := {x | x ∈ G ∧ ∃ U : Set Amb, IsOpen U ∧ x ∈ U ∧ U ∩ G ⊆ A}

lemma gint_subset {G A : Set Amb} : gint G A ⊆ A := fun x ⟨hxG, U, _, hxU, hU⟩ => hU ⟨hxU, hxG⟩

lemma gint_subset_G {G A : Set Amb} : gint G A ⊆ G := fun x hx => hx.1

lemma gint_mono {G A B : Set Amb} (h : A ⊆ B) : gint G A ⊆ gint G B :=
  fun x ⟨hxG, U, hU, hxU, hUA⟩ => ⟨hxG, U, hU, hxU, hUA.trans h⟩

/-- `gint G A = G ∩ W` with `W` open. -/
lemma gint_eq (G A : Set Amb) : ∃ W : Set Amb, IsOpen W ∧ gint G A = G ∩ W := by
  refine ⟨⋃₀ {U | IsOpen U ∧ U ∩ G ⊆ A}, isOpen_sUnion fun U hU => hU.1, ?_⟩
  ext x; constructor
  · rintro ⟨hxG, U, hU, hxU, hUA⟩; exact ⟨hxG, U, ⟨hU, hUA⟩, hxU⟩
  · rintro ⟨hxG, U, ⟨hU, hUA⟩, hxU⟩; exact ⟨hxG, U, hU, hxU, hUA⟩

lemma measurableSet_gint {G A : Set Amb} (hG : IsClosed G) : MeasurableSet (gint G A) := by
  obtain ⟨W, hW, h⟩ := gint_eq G A
  rw [h]; exact hG.measurableSet.inter hW.measurableSet

/-- An open set meets `G` inside `A` gives interior points. -/
lemma mem_gint_of_open {G A U : Set Amb} (hU : IsOpen U) (hUA : U ∩ G ⊆ A) {x : Amb}
    (hx : x ∈ U ∩ G) : x ∈ gint G A := ⟨hx.2, U, hU, hx.1, hUA⟩

lemma gint_eq_val_interior (G : AddSubgroup Amb) (A : Set Amb) :
    gint G A = Subtype.val '' interior (rel G A) := by
  ext x; constructor
  · rintro ⟨hxG, U, hU, hxU, hUA⟩
    refine ⟨⟨x, hxG⟩, ?_, rfl⟩
    rw [mem_interior]
    exact ⟨Subtype.val ⁻¹' U, fun y hy => hUA ⟨hy, y.2⟩, hU.preimage continuous_subtypeVal, hxU⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_interior] at hy
    obtain ⟨V, hVsub, hVo, hyV⟩ := hy
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hVo
    exact ⟨y.2, U, hU, hyV, fun z ⟨hzU, hzG⟩ => hVsub (show (⟨z, hzG⟩ : G) ∈ Subtype.val ⁻¹' U from hzU)⟩

/-- Regular closed in `G` gives `A ⊆ closure (gint G A)`. -/
lemma subset_closure_gint {G : AddSubgroup Amb} {A : Set Amb} (hreg : IsRegularClosed (rel G A))
    (hAG : A ⊆ G) : A ⊆ closure (gint G A) := by
  intro x hx
  have hx' : (⟨x, hAG hx⟩ : G) ∈ closure (interior (rel G A)) := by rw [hreg]; exact hx
  rw [gint_eq_val_interior]
  have := (continuous_subtypeVal.closure_preimage_subset _) ((closure_mono (subset_preimage_image Subtype.val _)) hx')
  exact this

/-- **Missing points** (w5 Lemma orderholes): if `w ∈ G` is not in `gint A + gint B`, then no point of
`A` is `w` minus an interior point of `B`. -/
lemma missing_core {G : AddSubgroup Amb} {A B : Set Amb} (hAcl : A ⊆ closure (gint G A))
    {w : Amb} (hw : w ∈ G) (hO : w ∉ gint G A + gint G B) {b : Amb} (hb : b ∈ gint G B) :
    w - b ∉ A := by
  intro hwb
  obtain ⟨hbG, U, hU, hbU, hUB⟩ := hb
  have hV : IsOpen ((fun a => w - a) ⁻¹' U) := hU.preimage (continuous_const.sub continuous_id)
  obtain ⟨a, haV, ha⟩ := mem_closure_iff.1 (hAcl hwb) _ hV (by simpa using hbU)
  have hwa : w - a ∈ gint G B := ⟨G.sub_mem hw (gint_subset_G ha), U, hU, haV, hUB⟩
  exact hO ⟨a, ha, w - a, hwa, by abel⟩

/-- The set of pairs that would make `w` a sum is null. -/
lemma missing_null {A B : Set Amb} (hAcl : A ⊆ closure (gint hG.L.G A))
    (hBnull : 𝝁 (B \ gint hG.L.G B) = 0)
    {w : Amb} (hw : w ∈ hG.L.G) (hO : w ∉ gint hG.L.G A + gint hG.L.G B) :
    𝝁 {x | x ∈ A ∧ w - x ∈ B} = 0 := by
  refine measure_mono_null ?_ (measure_reflect_null hG hBnull hw)
  rintro x ⟨hxA, hxB⟩
  refine ⟨hxB, fun hint => ?_⟩
  exact missing_core hAcl hw hO hint (by simpa using hxA)

/-- **The test identity** (inclusion–exclusion form of w5 (oh0)). -/
lemma missing_test {A B J : Set Amb} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hJ : MeasurableSet J) (hAcl : A ⊆ closure (gint hG.L.G A))
    (hBnull : 𝝁 (B \ gint hG.L.G B) = 0)
    {w : Amb} (hw : w ∈ hG.L.G) (hO : w ∉ gint hG.L.G A + gint hG.L.G B) :
    Measure.real 𝝁 J + Measure.real 𝝁 (J ∩ Aᶜ ∩ (fun x => w - x) ⁻¹' Bᶜ) =
      Measure.real 𝝁 (J ∩ Aᶜ) + Measure.real 𝝁 (J ∩ (fun x => w - x) ⁻¹' Bᶜ) := by
  have hR : MeasurableSet ((fun x => w - x) ⁻¹' Bᶜ) :=
    hB.compl.preimage (measurable_const.sub measurable_id)
  have hunion : Measure.real 𝝁 (J ∩ Aᶜ ∪ J ∩ (fun x => w - x) ⁻¹' Bᶜ) = Measure.real 𝝁 J := by
    apply le_antisymm (measureReal_mono (union_subset inter_subset_left inter_subset_left))
    have hnull := missing_null hG hAcl hBnull hw hO
    calc Measure.real 𝝁 J ≤ Measure.real 𝝁 ((J ∩ Aᶜ ∪ J ∩ (fun x => w - x) ⁻¹' Bᶜ) ∪
          {x | x ∈ A ∧ w - x ∈ B}) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro x hx
          by_cases h1 : x ∈ A
          · by_cases h2 : w - x ∈ B
            · right; exact ⟨h1, h2⟩
            · left; right; exact ⟨hx, h2⟩
          · left; left; exact ⟨hx, h1⟩
      _ ≤ Measure.real 𝝁 (J ∩ Aᶜ ∪ J ∩ (fun x => w - x) ⁻¹' Bᶜ) +
          Measure.real 𝝁 {x | x ∈ A ∧ w - x ∈ B} := measureReal_union_le _ _
      _ = _ := by rw [measureReal_def _ {x | x ∈ A ∧ w - x ∈ B}, hnull]; simp
  have := measureReal_union_add_inter (μ := 𝝁) (s := J ∩ Aᶜ)
    (t := J ∩ (fun x => w - x) ⁻¹' Bᶜ) (hJ.inter hR)
  rw [hunion] at this
  rw [← this]
  congr 2
  ext x; simp only [mem_inter_iff]; tauto

/-! ### Hole masses over intervals of phases -/

/-- The mass of `T` over the phases in `E`. -/
noncomputable def hm (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (T : Set Amb)
    (E : Set ℝ) : ℝ := Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' E ∩ T)

lemma hm_nonneg (T : Set Amb) (E : Set ℝ) : 0 ≤ hm hG χ T E := measureReal_nonneg

lemma hm_mono {T T' : Set Amb} {E E' : Set ℝ} (hT : T ⊆ T') (hE : E ⊆ E') :
    hm hG χ T E ≤ hm hG χ T' E' :=
  measureReal_mono (inter_subset_inter (preimage_mono hE) hT) (measure_ne_top _ _)

lemma hm_union {T : Set Amb} (hT : MeasurableSet T) {E E' : Set ℝ} (hE' : MeasurableSet E')
    (hd : Disjoint E E') : hm hG χ T (E ∪ E') = hm hG χ T E + hm hG χ T E' := by
  unfold hm
  rw [preimage_union, union_inter_distrib_right]
  exact measureReal_union ((hd.preimage (theta χ)).mono inter_subset_left inter_subset_left)
    (((measurable_theta χ) hE').inter hT)

lemma hm_union_T {T T' : Set Amb} (hT' : MeasurableSet T') (hd : Disjoint T T') {E : Set ℝ}
    (hE : MeasurableSet E) : hm hG χ (T ∪ T') E = hm hG χ T E + hm hG χ T' E := by
  unfold hm
  rw [inter_union_distrib_left]
  exact measureReal_union (Disjoint.inter_left' _ (Disjoint.inter_right' _ hd))
    ((measurable_theta χ hE).inter hT')

variable (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
include hsurj

lemma hm_singleton (T : Set Amb) (t : ℝ) : hm hG χ T {t} = 0 := by
  unfold hm
  rw [measureReal_def, measure_mono_null inter_subset_left (measure_theta_singleton hG hsurj t)]
  simp

lemma hm_Ioc_eq_Icc (T : Set Amb) (hT : MeasurableSet T) {a b : ℝ} (hab : a ≤ b) :
    hm hG χ T (Ioc a b) = hm hG χ T (Icc a b) := by
  rw [← Icc_union_Ioc_eq_Icc le_rfl hab, Icc_self, hm_union hG hT measurableSet_Ioc (by simp),
    hm_singleton hG hsurj, zero_add]

lemma hm_Ico_eq_Icc (T : Set Amb) (hT : MeasurableSet T) {a b : ℝ} (hab : a ≤ b) :
    hm hG χ T (Ico a b) = hm hG χ T (Icc a b) := by
  rw [← Ico_union_Icc_eq_Icc hab le_rfl, Icc_self, hm_union hG hT (measurableSet_singleton b)
    (by simp), hm_singleton hG hsurj, add_zero]

lemma hm_Ioo_eq_Icc (T : Set Amb) (hT : MeasurableSet T) {a b : ℝ} (hab : a < b) :
    hm hG χ T (Ioo a b) = hm hG χ T (Icc a b) := by
  rw [← hm_Ico_eq_Icc hG hsurj T hT hab.le, ← Ioo_union_left hab, union_comm,
    hm_union hG hT measurableSet_Ioo (by simp), hm_singleton hG hsurj, zero_add]

lemma hm_Icc_split (T : Set Amb) (hT : MeasurableSet T) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    hm hG χ T (Icc a c) = hm hG χ T (Icc a b) + hm hG χ T (Icc b c) := by
  have hd : Disjoint (Icc a b) (Ioc b c) := by
    rw [Set.disjoint_left]; rintro x ⟨-, hx⟩ ⟨hx', -⟩; linarith
  rw [← Icc_union_Ioc_eq_Icc hab hbc, hm_union hG hT measurableSet_Ioc hd,
    hm_Ioc_eq_Icc hG hsurj T hT hbc]

lemma hm_le_len (T : Set Amb) {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) :
    hm hG χ T (Icc a b) ≤ max (b - a) 0 := by
  rw [← measureReal_theta_Icc hG hsurj ha hb]
  exact measureReal_mono inter_subset_left (measure_ne_top _ _)

lemma hm_le_len' (T : Set Amb) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    hm hG χ T (Icc a b) ≤ b - a := by
  have := hm_le_len hG hsurj T ha hb; rw [max_eq_left (by linarith)] at this; exact this

omit hsurj in
/-- Total hole mass: `hm Aᶜ [0,L] = L - μ A` for `A` over `[0,L]`. -/
lemma hm_compl_total (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {A : Set Amb}
    (hA : MeasurableSet A) {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hAband : ∀ x ∈ A, theta χ x ∈ Icc 0 L) :
    hm hG χ Aᶜ (Icc 0 L) = L - Measure.real (hG.L.μ : Measure Amb) A := by
  unfold hm
  have h1 : theta χ ⁻¹' Icc 0 L ∩ Aᶜ = theta χ ⁻¹' Icc 0 L \ A := rfl
  have h2 : A ⊆ theta χ ⁻¹' Icc 0 L := fun x hx => hAband x hx
  rw [h1, measureReal_sdiff h2 hA, measureReal_theta_Icc hG hsurj le_rfl hL1, sub_zero,
    max_eq_left hL0]

omit hsurj in
lemma reflect_band {w : Amb} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ theta χ w) (S : Set Amb) :
    theta χ ⁻¹' Icc a b ∩ (fun x => w - x) ⁻¹' S =
      (fun x => w - x) ⁻¹' (theta χ ⁻¹' Icc (theta χ w - b) (theta χ w - a) ∩ S) := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [theta_sub χ (h2.trans hb)]
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hle : theta χ (w - x) ≤ theta χ w := by linarith
    have := theta_sub χ hle
    rw [show w - (w - x) = x by abel] at this
    exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- **The test at a missing point** (w5 (oh0) with its defect): for `w ∈ G` not in
`gint A + gint B` and `0 ≤ a ≤ b ≤ θ w`, the holes of `A` over `[a,b]` and of `B` over
`[θw - b, θw - a]` total `b - a` plus the null-free overlap `ω ≥ 0`. -/
theorem test_band {A B : Set Amb} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAcl : A ⊆ closure (gint hG.L.G A)) (hBnull : (hG.L.μ : Measure Amb) (B \ gint hG.L.G B) = 0)
    {w : Amb} (hw : w ∈ hG.L.G) (hO : w ∉ gint hG.L.G A + gint hG.L.G B) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ theta χ w) :
    hm hG χ Aᶜ (Icc a b) + hm hG χ Bᶜ (Icc (theta χ w - b) (theta χ w - a)) =
      (b - a) + Measure.real (hG.L.μ : Measure Amb)
        (theta χ ⁻¹' Icc a b ∩ Aᶜ ∩ (fun x => w - x) ⁻¹' Bᶜ) := by
  have hJ : MeasurableSet (theta χ ⁻¹' Icc a b) := measurable_theta χ measurableSet_Icc
  have key := missing_test hG hA hB hJ hAcl hBnull hw hO
  have hrefl : Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' Icc a b ∩ (fun x => w - x) ⁻¹' Bᶜ) =
      hm hG χ Bᶜ (Icc (theta χ w - b) (theta χ w - a)) := by
    rw [reflect_band ha hb, hm, measureReal_def, measureReal_def,
      measure_reflect hG ((measurable_theta χ measurableSet_Icc).inter hB.compl) hw]
  have hlen := measureReal_theta_Icc hG hsurj ha (hb.trans_lt (theta_lt_one χ w))
  rw [max_eq_left (by linarith)] at hlen
  unfold hm at hrefl ⊢
  linarith

end BridgePlan.Windows
