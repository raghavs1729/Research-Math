import P.Bridge.Reduce.L3Edit
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Block `Reduce`, layer `L4Heights`

The parts `Torus.SubHaar`, `Torus.Heights`, `Torus.Partial`, `Torus.Periods`, `Torus.Cuts`, `Torus.HeightMeas`, `Torus.HalfHeights`, one `section` each.
Each section treats one step of the reduction.
-/

/-! ## Part `Torus.SubHaar` -/

section

/-!
# Block `Reduce`, 5.5: Haar probability of a closed subgroup and the disintegration formula

* `mH H`: the Haar probability of a compact subgroup `H ≤ Amb`, as a measure on `Amb`; carried by
  `H`, invariant under translations by `H`.
* `lintegral_disint`: for `H ≤ G` (the limit group), `∫⁻ f dμ = ∫⁻ x, ∫⁻ h, f (x + h) dm_H dμ`
  (Tonelli and the `G`-invariance of `μ`; paper w5 (`eq:disint`)). This is the only form of the
  disintegration of Haar measure used in 5.5.
-/

open MeasureTheory Topology Set

namespace BridgePlan.Torus

variable (H : AddSubgroup Amb) [CompactSpace H]

/-- The Haar probability of a compact subgroup, on the subgroup. -/
noncomputable def haarH : Measure H :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)

instance : (haarH H).IsAddLeftInvariant := by unfold haarH; infer_instance

lemma haarH_univ : haarH H univ = 1 := by
  have := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at this

/-- The Haar probability of a compact subgroup, on `Amb`. -/
noncomputable def mH : Measure Amb := (haarH H).map Subtype.val

lemma mH_univ : mH H univ = 1 := by
  rw [mH, Measure.map_apply continuous_subtypeVal.measurable MeasurableSet.univ, preimage_univ,
    haarH_univ]

instance : IsProbabilityMeasure (mH H) := ⟨mH_univ H⟩

lemma mH_compl (hH : IsClosed (H : Set Amb)) : mH H (H : Set Amb)ᶜ = 0 := by
  rw [mH, Measure.map_apply continuous_subtypeVal.measurable hH.isOpen_compl.measurableSet]
  convert measure_empty (μ := haarH H)
  ext x; simp

lemma ae_mem_mH (hH : IsClosed (H : Set Amb)) : ∀ᵐ h ∂(mH H), h ∈ H := by
  exact measure_eq_zero_iff_ae_notMem.1 (mH_compl H hH) |>.mono fun h hh => by simpa using hh

/-- Translation invariance of `m_H` by elements of `H`. -/
lemma lintegral_mH_add {f : Amb → ENNReal} (hf : Measurable f) {h₀ : Amb} (hh₀ : h₀ ∈ H) :
    ∫⁻ h, f (h + h₀) ∂(mH H) = ∫⁻ h, f h ∂(mH H) := by
  rw [mH, lintegral_map (f := fun h => f (h + h₀)) (hf.comp (measurable_add_const h₀))
    continuous_subtypeVal.measurable, lintegral_map hf continuous_subtypeVal.measurable]
  have := lintegral_add_right_eq_self (μ := haarH H) (fun h : H => f h) ⟨h₀, hh₀⟩
  simpa using this

variable {F : FailSeq}

/-- **The disintegration formula** `∫ f dμ = ∫∫ f(x + h) dm_H(h) dμ(x)`. -/
theorem lintegral_disint (L : LimitGroup F) (hH : IsClosed (H : Set Amb)) (hHG : H ≤ L.G)
    {f : Amb → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x ∂(L.μ : Measure Amb) = ∫⁻ x, ∫⁻ h, f (x + h) ∂(mH H) ∂(L.μ : Measure Amb) := by
  have hm : Measurable (Function.uncurry fun x h : Amb => f (x + h)) :=
    hf.comp measurable_add
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have : ∀ᵐ h ∂(mH H), ∫⁻ x, f (x + h) ∂(L.μ : Measure Amb) = ∫⁻ x, f x ∂(L.μ : Measure Amb) := by
    filter_upwards [ae_mem_mH H hH] with h hh
    have hinv := L.invariant h (hHG hh)
    conv_rhs => rw [← hinv]
    rw [lintegral_map hf (measurable_add_const h)]
  rw [lintegral_congr_ae this, lintegral_const, mH_univ, mul_one]

end BridgePlan.Torus

end

/-! ## Part `Torus.Heights` -/

section

/-!
# Block `Reduce`, 5.5: heights of cosets and the pair bound (paper w5, Lemma `lem:pairbound`)

For a compact subgroup `H ≤ G`, the height of the coset `x + H` in the open core `O_i` is
`θ_i(x) = m_H {h : x + h ∈ O_i}`.

* `height_add`: heights are constant on cosets.
* `mH_neg_translate`: `m_H {h : -h - h₀ ∈ S} = m_H S` for `h₀ ∈ H`.
* `pair_bound`: on a zero-sum triple whose third coset meets its core, the other two heights add up
  to at most `1`.
-/

open MeasureTheory Topology Set

namespace BridgePlan.Torus

variable (H : AddSubgroup Amb) [CompactSpace H]

instance : (haarH H).IsAddHaarMeasure := by unfold haarH; infer_instance
instance : (haarH H).Regular := by unfold haarH; infer_instance

lemma mH_neg (S : Set Amb) (hS : MeasurableSet S) : mH H {h | -h ∈ S} = mH H S := by
  rw [mH, Measure.map_apply continuous_subtypeVal.measurable hS,
    Measure.map_apply continuous_subtypeVal.measurable
      (show MeasurableSet {h : Amb | -h ∈ S} from measurable_neg hS)]
  have : (Subtype.val ⁻¹' {h : Amb | -h ∈ S} : Set H) = Neg.neg ⁻¹' (Subtype.val ⁻¹' S) := by
    ext x; simp
  rw [this, Measure.measure_preimage_neg]

lemma mH_translate (S : Set Amb) (hS : MeasurableSet S) {h₀ : Amb} (hh₀ : h₀ ∈ H) :
    mH H {h | h + h₀ ∈ S} = mH H S := by
  have := lintegral_mH_add H (f := S.indicator 1) (measurable_one.indicator hS) hh₀
  simp only [lintegral_indicator_one hS] at this
  rw [← this, ← lintegral_indicator_one
    (show MeasurableSet {h : Amb | h + h₀ ∈ S} from measurable_add_const h₀ hS)]
  congr 1

lemma mH_neg_translate (S : Set Amb) (hS : MeasurableSet S) {h₀ : Amb} (hh₀ : h₀ ∈ H) :
    mH H {h | -h - h₀ ∈ S} = mH H S := by
  have e : {h : Amb | -h - h₀ ∈ S} = {h | -h ∈ {g | g - h₀ ∈ S}} := rfl
  rw [e, mH_neg H {g | g - h₀ ∈ S} (measurable_sub_const h₀ hS)]
  have e2 : {g : Amb | g - h₀ ∈ S} = {g | g + (-h₀) ∈ S} := by ext g; simp [sub_eq_add_neg]
  rw [e2, mH_translate H S hS (H.neg_mem hh₀)]

variable {F : FailSeq} (hG : GoodLimit F)

/-- The height of the coset `x + H` in the open core `O_i`. -/
noncomputable def height (i : Fin 3) (x : Amb) : ENNReal := mH H {h | x + h ∈ hG.Cr.openCore i}

lemma measurableSet_shift (i : Fin 3) (x : Amb) : MeasurableSet {h : Amb | x + h ∈ hG.Cr.openCore i} :=
  measurable_const_add x (measurableSet_openCore hG i)

lemma height_le_one (i : Fin 3) (x : Amb) : height H hG i x ≤ 1 := prob_le_one

lemma height_add (i : Fin 3) (x : Amb) {h₀ : Amb} (hh₀ : h₀ ∈ H) :
    height H hG i (x + h₀) = height H hG i x := by
  unfold height
  have e : {h : Amb | x + h₀ + h ∈ hG.Cr.openCore i} = {h | h + h₀ ∈ {h | x + h ∈ hG.Cr.openCore i}} := by
    ext h; simp only [mem_ofPred_eq]; rw [add_assoc, add_comm h₀ h]
  rw [e, mH_translate H _ (measurableSet_shift hG i x) hh₀]

lemma exists_of_height_pos (hH : IsClosed (H : Set Amb)) {i : Fin 3} {x : Amb}
    (hpos : 0 < height H hG i x) : ∃ h ∈ H, x + h ∈ hG.Cr.openCore i := by
  by_contra hno
  push Not at hno
  have : mH H {h | x + h ∈ hG.Cr.openCore i} ≤ mH H (H : Set Amb)ᶜ :=
    measure_mono fun h hh hhH => hno h hhH hh
  rw [mH_compl H hH] at this
  exact hpos.ne' (le_antisymm this zero_le)

/-- **Pair bound.** -/
theorem pair_bound (hH : IsClosed (H : Set Amb)) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) {xa xb xc : Amb} (hsum : xa + xb + xc = 0) (hc : 0 < height H hG c xc) :
    height H hG a xa + height H hG b xb ≤ 1 := by
  obtain ⟨hc', hc'H, hxc⟩ := exists_of_height_pos H hG hH hc
  set U := {h : Amb | xa + h ∈ hG.Cr.openCore a}
  set W := {h : Amb | xb + h ∈ hG.Cr.openCore b}
  set V := {h : Amb | -h - hc' ∈ W}
  have hU : MeasurableSet U := measurableSet_shift hG a xa
  have hW : MeasurableSet W := measurableSet_shift hG b xb
  have hV : MeasurableSet V := (measurable_neg.sub_const hc') hW
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro h hhU hhV
    apply openCore_avoid hG hab hbc hac hhU hhV hxc
    calc _ = xa + xb + xc := by abel
      _ = 0 := hsum
  have hVW : mH H V = mH H W := mH_neg_translate H W hW hc'H
  calc height H hG a xa + height H hG b xb = mH H U + mH H V := by rw [hVW]; rfl
    _ = mH H (U ∪ V) := (measure_union hdisj hV).symm
    _ ≤ 1 := prob_le_one

end BridgePlan.Torus

end

/-! ## Part `Torus.Partial` -/

section

/-!
# Block `Reduce`, 5.5: the subgroups `H_n` and small partial sets (paper w5, Prop. `prop:2H`, first step)

`Hn hG n = {x ∈ G : x_k = 0 for k ≤ n}`. `partialSet hG n i` is the union of the cosets of `H_n`
whose height in `O_i` lies strictly between `0` and `1`.

* `thick C n = {y : ∃ c ∈ C, y_k = c_k for k ≤ n}`: closed for compact `C`, antitone, with
  intersection `C` for closed `C`.
* `partial_small`: for every `ε > 0`, eventually in `n`, every partial set has measure `< ε`.
-/

open MeasureTheory Topology Set Filter

namespace BridgePlan.Torus

/-- Points agreeing with a point of `C` in the coordinates `≤ n`. -/
def thick (C : Set Amb) (n : ℕ) : Set Amb := {y | ∃ c ∈ C, ∀ k ≤ n, y k = c k}

lemma subset_thick (C : Set Amb) (n : ℕ) : C ⊆ thick C n := fun c hc => ⟨c, hc, fun _ _ => rfl⟩

lemma thick_anti (C : Set Amb) {n m : ℕ} (h : n ≤ m) : thick C m ⊆ thick C n :=
  fun _ ⟨c, hc, hk⟩ => ⟨c, hc, fun k hk' => hk k (hk'.trans h)⟩

lemma isClosed_thick {C : Set Amb} (hC : IsCompact C) (n : ℕ) : IsClosed (thick C n) := by
  set pr : Amb → (Iic n → UnitAddCircle) := fun y k => y k
  have hpr : Continuous pr := continuous_pi fun k => continuous_apply _
  have : thick C n = pr ⁻¹' (pr '' C) := by
    ext y; constructor
    · rintro ⟨c, hc, hk⟩; exact ⟨c, hc, funext fun k => (hk k k.2).symm⟩
    · rintro ⟨c, hc, he⟩; exact ⟨c, hc, fun k hk => (congrFun he ⟨k, hk⟩).symm⟩
  rw [this]
  exact ((hC.image hpr).isClosed).preimage hpr

lemma iInter_thick {C : Set Amb} (hC : IsClosed C) : ⋂ n, thick C n = C := by
  apply Subset.antisymm _ (subset_iInter fun n => subset_thick C n)
  intro x hx
  by_contra hxC
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hC.isOpen_compl x hxC
  obtain ⟨c, hc, hk⟩ := mem_iInter.1 hx (I.sup id)
  exact hsub (fun k hk' => by rw [← hk k (Finset.le_sup (f := id) hk')]; exact (hu k hk').2) hc

variable {F : FailSeq} (hG : GoodLimit F)

/-- `H_n = {x ∈ G : x_k = 0 for k ≤ n}`. -/
def Hn (n : ℕ) : AddSubgroup Amb where
  carrier := {x | x ∈ hG.L.G ∧ ∀ k ≤ n, x k = 0}
  add_mem' := fun ha hb => ⟨hG.L.G.add_mem ha.1 hb.1, fun k hk => by
    simp [Pi.add_apply, ha.2 k hk, hb.2 k hk]⟩
  zero_mem' := ⟨hG.L.G.zero_mem, fun _ _ => rfl⟩
  neg_mem' := fun ha => ⟨hG.L.G.neg_mem ha.1, fun k hk => by simp [ha.2 k hk]⟩

lemma Hn_le (n : ℕ) : Hn hG n ≤ hG.L.G := fun _ hx => hx.1

lemma isClosed_Hn (n : ℕ) : IsClosed (Hn hG n : Set Amb) := by
  have : (Hn hG n : Set Amb) = (hG.L.G : Set Amb) ∩ ⋂ k ∈ Iic n, {x | x k = 0} := by
    ext x; simp [Hn]
  rw [this]
  exact hG.L.closed.inter (isClosed_biInter fun k _ => isClosed_eq (continuous_apply k) continuous_const)

instance (n : ℕ) : CompactSpace (Hn hG n) :=
  isCompact_iff_compactSpace.1 (isClosed_Hn hG n).isCompact

/-- The union of the partial cosets of `H_n` in `O_i`. -/
def partialSet (n : ℕ) (i : Fin 3) : Set Amb :=
  {x | 0 < height (Hn hG n) hG i x ∧ height (Hn hG n) hG i x < 1}

lemma partial_subset (n : ℕ) (i : Fin 3) {W : Set Amb} (hW : hG.Cr.openCore i = (hG.L.G : Set Amb) ∩ W) :
    partialSet hG n i ∩ hG.L.G ⊆ thick (hG.Cr.core i) n ∩ thick Wᶜ n := by
  rintro x ⟨⟨hpos, hlt⟩, hxG⟩
  obtain ⟨h, hh, hxh⟩ := exists_of_height_pos (Hn hG n) hG (isClosed_Hn hG n) hpos
  have hnot : ∃ h ∈ Hn hG n, x + h ∉ hG.Cr.openCore i := by
    by_contra hno
    push Not at hno
    apply hlt.ne
    apply le_antisymm (height_le_one _ hG i x)
    have h1 : mH (Hn hG n) (Hn hG n : Set Amb) = 1 := by
      have := mH_compl (Hn hG n) (isClosed_Hn hG n)
      exact (prob_compl_eq_zero_iff (isClosed_Hn hG n).measurableSet).1 this
    rw [← h1]
    exact measure_mono fun g hg => hno g hg
  obtain ⟨h', hh', hxh'⟩ := hnot
  refine ⟨⟨x + h, openCore_sub_core hG i hxh, fun k hk => by simp [hh.2 k hk]⟩,
    ⟨x + h', fun hW' => hxh' ?_, fun k hk => by simp [hh'.2 k hk]⟩⟩
  rw [hW]; exact ⟨hG.L.G.add_mem hxG (Hn_le hG n hh'), hW'⟩

/-- **Small partial sets.** -/
theorem partial_small {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, (hG.L.μ : Measure Amb) (partialSet hG n i) < ε := by
  rw [eventually_all]
  intro i
  obtain ⟨W, hWo, hW⟩ := openCore_eq_inter hG i
  set T : ℕ → Set Amb := fun n => thick (hG.Cr.core i) n ∩ thick Wᶜ n
  have hTc : ∀ n, IsClosed (T n) := fun n =>
    (isClosed_thick (isCompact_core hG i) n).inter (isClosed_thick hWo.isClosed_compl.isCompact n)
  have hTanti : Antitone T := fun n m h => inter_subset_inter (thick_anti _ h) (thick_anti _ h)
  have hTinter : ⋂ n, T n = hG.Cr.core i ∩ Wᶜ := by
    rw [← iInter_thick (isClosed_core hG i), ← iInter_thick hWo.isClosed_compl, ← iInter_inter_distrib]
  have hnull : (hG.L.μ : Measure Amb) (hG.Cr.core i ∩ Wᶜ) = 0 := by
    apply measure_mono_null _ ((measure_core_diff hG i).symm ▸ (measure_union_null (measure_core_diff hG i)
      hG.L.carried) : (hG.L.μ : Measure Amb) ((hG.Cr.core i \ hG.Cr.openCore i) ∪ (hG.L.G : Set Amb)ᶜ) = 0)
    rintro x ⟨hxc, hxW⟩
    by_cases hxG : x ∈ (hG.L.G : Set Amb)
    · left; refine ⟨hxc, fun hxo => hxW ?_⟩; rw [hW] at hxo; exact hxo.2
    · right; exact hxG
  have hlim := tendsto_measure_iInter_atTop (μ := (hG.L.μ : Measure Amb))
    (fun n => (hTc n).measurableSet.nullMeasurableSet) hTanti ⟨0, measure_ne_top _ _⟩
  rw [hTinter, hnull] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  calc (hG.L.μ : Measure Amb) (partialSet hG n i)
      ≤ (hG.L.μ : Measure Amb) (T n ∪ (hG.L.G : Set Amb)ᶜ) := measure_mono fun x hx => by
        by_cases hxG : x ∈ (hG.L.G : Set Amb)
        · exact Or.inl (partial_subset hG n i hW ⟨hx, hxG⟩)
        · exact Or.inr hxG
    _ ≤ (hG.L.μ : Measure Amb) (T n) + (hG.L.μ : Measure Amb) (hG.L.G : Set Amb)ᶜ := measure_union_le _ _
    _ < ε := by rw [hG.L.carried, add_zero]; exact hn

end BridgePlan.Torus

end

/-! ## Part `Torus.Periods` -/

section

/-!
# Block `Reduce`, 5.5: partial sets are not null (paper w5, Prop. `prop:2H`, second step)

`parts H i`: the union of the cosets of `H` whose height in `O_i` is strictly between `0` and `1`.

* `null_symmDiff_of_parts_null`: if `μ(parts H i) = 0`, every `h₀ ∈ H` is a period in measure of `O_i`.
* `eq_zero_of_period`: a period in measure of `O_i` in `G` is `0` (from `GoodLimit.aperiodic`).
* `parts_pos`: if `H ≠ 0`, every partial set has positive measure.
-/

open MeasureTheory Topology Set Filter

namespace BridgePlan.Torus

variable {F : FailSeq} (hG : GoodLimit F) (H : AddSubgroup Amb) [CompactSpace H]

local notation "μH" => (hG.L.μ : Measure Amb)

/-- The partial cosets of `H` in `O_i`. -/
def parts (i : Fin 3) : Set Amb := {x | 0 < height H hG i x ∧ height H hG i x < 1}

lemma partialSet_eq (n : ℕ) (i : Fin 3) : partialSet hG n i = parts hG (Hn hG n) i := rfl

/-- The points `y` with `y + h₀ ∈ O_i` exactly when `y ∉ O_i`. -/
noncomputable def flip (i : Fin 3) (h₀ : Amb) : Set Amb := symmDiff {y | y + h₀ ∈ hG.Cr.openCore i} (hG.Cr.openCore i)

lemma measurableSet_flip (i : Fin 3) (h₀ : Amb) : MeasurableSet (flip hG i h₀) :=
  (measurable_add_const h₀ (measurableSet_openCore hG i)).symmDiff (measurableSet_openCore hG i)

lemma null_symmDiff_of_parts_null (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) (i : Fin 3)
    (hnull : μH (parts hG H i) = 0) {h₀ : Amb} (hh₀ : h₀ ∈ H) : μH (flip hG i h₀) = 0 := by
  have hS := measurableSet_flip hG i h₀
  have hdis := lintegral_disint H hG.L hH hHG (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS] at hdis
  rw [hdis]
  suffices hae : ∀ᵐ x ∂μH, ∫⁻ h, (flip hG i h₀).indicator 1 (x + h) ∂(mH H) = 0 by
    rw [lintegral_congr_ae hae, lintegral_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
  set Ox := {h : Amb | x + h ∈ hG.Cr.openCore i}
  have hOx : MeasurableSet Ox := measurableSet_shift hG i x
  have hshift : mH H {h | h + h₀ ∈ Ox} = mH H Ox := mH_translate H Ox hOx hh₀
  have hin : ∫⁻ h, (flip hG i h₀).indicator 1 (x + h) ∂(mH H) = mH H {h | x + h ∈ flip hG i h₀} := by
    rw [← lintegral_indicator_one (show MeasurableSet {h : Amb | x + h ∈ flip hG i h₀} from
      measurable_const_add x hS)]
    congr 1
  rw [hin]
  have hsub : {h | x + h ∈ flip hG i h₀} ⊆
      symmDiff {h | h + h₀ ∈ Ox} Ox := by
    intro h hh
    simp only [flip, Set.mem_symmDiff, mem_ofPred_eq] at hh ⊢
    rwa [show x + h + h₀ = x + (h + h₀) by abel] at hh
  apply measure_mono_null hsub
  have hθ : height H hG i x = 0 ∨ height H hG i x = 1 := by
    simp only [parts, mem_ofPred_eq, not_and_or, not_lt] at hx
    rcases hx with h | h
    · exact Or.inl (le_antisymm h zero_le)
    · exact Or.inr (le_antisymm (height_le_one H hG i x) h)
  have hm1 : MeasurableSet {h : Amb | h + h₀ ∈ Ox} := measurable_add_const h₀ hOx
  rcases hθ with h0 | h1
  · -- both sets are null
    have hO0 : mH H Ox = 0 := h0
    have hT0 : mH H {h | h + h₀ ∈ Ox} = 0 := by rw [hshift, hO0]
    exact measure_mono_null symmDiff_subset_union (measure_union_null hT0 hO0)
  · -- both sets are conull
    have hO1 : mH H Ox = 1 := h1
    have hT1 : mH H {h | h + h₀ ∈ Ox} = 1 := by rw [hshift, hO1]
    have hc1 : mH H Oxᶜ = 0 := (prob_compl_eq_zero_iff hOx).2 hO1
    have hc2 : mH H {h | h + h₀ ∈ Ox}ᶜ = 0 := (prob_compl_eq_zero_iff hm1).2 hT1
    apply measure_mono_null _ (measure_union_null hc2 hc1)
    intro h hh
    rcases hh with ⟨_, hb⟩ | ⟨_, hb⟩
    · exact Or.inr hb
    · exact Or.inl hb

omit [CompactSpace H] in
/-- A period in measure of `O_i` in `G` is zero. -/
lemma eq_zero_of_period (i : Fin 3) {h₀ : Amb} (hh₀ : h₀ ∈ hG.L.G) (hnull : μH (flip hG i h₀) = 0) :
    h₀ = 0 := by
  apply hG.aperiodic i h₀ hh₀
  have h2 : ∀ᵐ x ∂μH, x ∉ hG.Cr.core i \ hG.Cr.openCore i :=
    measure_eq_zero_iff_ae_notMem.1 (measure_core_diff hG i)
  have hDO : ∀ᵐ x ∂μH, (x ∈ hG.Cr.D i ↔ x ∈ hG.Cr.openCore i) := by
    filter_upwards [hG.aeD i, h2] with x hx1 hx2
    have e : x ∈ hG.Cr.D i ↔ x ∈ hG.Cr.core i := hx1
    rw [e]
    exact ⟨fun hc => by by_contra ho; exact hx2 ⟨hc, ho⟩, fun ho => openCore_sub_core hG i ho⟩
  have hmp : MeasurePreserving (fun x => x + h₀) μH μH :=
    ⟨measurable_add_const h₀, hG.L.invariant h₀ hh₀⟩
  have hDO' := hmp.quasiMeasurePreserving.ae (p := fun y => (y ∈ hG.Cr.D i ↔ y ∈ hG.Cr.openCore i)) hDO
  have hfl : ∀ᵐ x ∂μH, x ∉ flip hG i h₀ := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hDO, hDO', hfl] with x h1 h3 h4
  simp only [flip, Set.mem_symmDiff, mem_ofPred_eq, not_or, not_and, not_not] at h4
  rw [h1, h3]
  exact ⟨fun h => h4.2 h, fun h => h4.1 h⟩

/-- **Partial sets are not null** when `H ≠ 0`. -/
theorem parts_pos (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) {h₀ : Amb} (hh₀ : h₀ ∈ H)
    (hne : h₀ ≠ 0) (i : Fin 3) : 0 < μH (parts hG H i) := by
  by_contra hle
  push Not at hle
  exact hne (eq_zero_of_period hG i (hHG hh₀)
    (null_symmDiff_of_parts_null hG H hH hHG i (le_antisymm hle zero_le) hh₀))

end BridgePlan.Torus

end

/-! ## Part `Torus.Cuts` -/

section

/-!
# Block `Reduce`, 5.5: the complementary-cuts lemma (paper w5, Prop. `prop:2H`, third step)

An abstract form of the argument with the monotone functions `u, v`. Let `ν₁, ν₂` be finite measures
on `(0, 1)` (the distributions of the heights on two partial sets), `m_l = ∫ s dν_l`,
`a_l = ∫ (1 − s) dν_l ≤ A`, `A > 0`, and
`u(t) = ν₁(t, ∞) − m₁`, `v(t) = ν₂(1 − t, ∞) − m₂`. If for every `t ∈ (0,1)` the gains `(A, u(t), v(t))`
are not `Bad`, then both measures are concentrated at `1/2`, and `a₁ = a₂ = A`.
-/

open MeasureTheory Set Filter Topology

namespace BridgePlan.Torus

open FA

lemma le_max_of_not_bad {A u v : ℝ} (hA : 0 < A) (h : ¬ Bad A u v) : A + 2 * (u + v) ≤ max u v := by
  by_contra hc
  push Not at hc
  apply h
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv] at hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rw [max_eq_left hvu] at hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
lemma measurable_meas_Ioi : Measurable fun t : ℝ => ν (Ioi t) :=
  Antitone.measurable fun _ _ h => measure_mono (Ioi_subset_Ioi h)

omit [IsFiniteMeasure ν] in
/-- Layer cake on `(0, 1)`. -/
lemma lintegral_meas_Ioi (hν : ν (Ioo 0 1)ᶜ = 0) :
    ∫⁻ t in Ioo 0 1, ν (Ioi t) = ∫⁻ s, ENNReal.ofReal s ∂ν := by
  have hae : ∀ᵐ s ∂ν, s ∈ Ioo (0 : ℝ) 1 := measure_eq_zero_iff_ae_notMem.1 hν |>.mono fun s hs => by
    simpa using hs
  rw [lintegral_eq_lintegral_meas_lt ν (hae.mono fun s hs => hs.1.le) measurable_id.aemeasurable]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro h; by_cases h1 : t < 1; exacts [Or.inl ⟨h, h1⟩, Or.inr (not_lt.1 h1)]
    · rintro (h | h); exacts [h.1, by linarith]
  rw [hsplit, lintegral_union measurableSet_Ici (Set.disjoint_left.2 fun t ht ht' => by
    simp only [mem_Ioo, mem_Ici] at ht ht'; linarith [ht.2])]
  have h0 : ∫⁻ t in Ici 1, ν {a | t < a} = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ici (g := fun _ => 0) (fun t ht => ?_), lintegral_zero]
    refine measure_mono_null (fun a ha => ?_) hν
    simp only [mem_Ici] at ht; simp only [mem_ofPred_eq] at ha
    rw [mem_compl_iff]; intro h
    linarith [h.2]
  rw [h0, add_zero]
  rfl

lemma integral_meas_Ioi (hν : ν (Ioo 0 1)ᶜ = 0) :
    ∫ t in Ioo 0 1, (ν (Ioi t)).toReal = ∫ s, s ∂ν := by
  have hae : ∀ᵐ s ∂ν, s ∈ Ioo (0 : ℝ) 1 := measure_eq_zero_iff_ae_notMem.1 hν |>.mono fun s hs => by
    simpa using hs
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => ENNReal.toReal_nonneg)
      ((measurable_meas_Ioi ν).ennreal_toReal.aestronglyMeasurable),
    integral_eq_lintegral_of_nonneg_ae (hae.mono fun s hs => hs.1.le) measurable_id.aestronglyMeasurable]
  congr 1
  rw [← lintegral_meas_Ioi ν hν]
  apply lintegral_congr fun t => ENNReal.ofReal_toReal (measure_ne_top _ _)

/-! ### Concentration at `1/2` from the values of `ν(t, ∞)` -/

omit [IsFiniteMeasure ν] in
lemma null_Iio_half (hν : ν (Ioo 0 1)ᶜ = 0) (h : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), ν (Iic s) = 0) :
    ν (Iio (1 / 2)) = 0 := by
  apply measure_mono_null (t := (Ioo 0 1)ᶜ ∪ ⋃ n : ℕ, Iic (1 / 2 - 1 / ((n : ℝ) + 3)))
  · intro x hx
    simp only [mem_Iio] at hx
    by_cases hx0 : 0 < x
    · right
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 1 / 2 - x by linarith)
      refine mem_iUnion.2 ⟨n, ?_⟩
      simp only [mem_Iic]
      have : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · left; rw [mem_compl_iff]; intro h; exact hx0 h.1
  · refine measure_union_null hν (measure_iUnion_null fun n => h _ ⟨?_, ?_⟩)
    · have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
      linarith
    · have : 0 < 1 / ((n : ℝ) + 3) := by positivity
      linarith

/-- The concentration step. -/
lemma concentrated (hν : ν (Ioo 0 1)ᶜ = 0) {A : ℝ}
    (hM : (ν univ).toReal - ∫ s, s ∂ν ≤ A)
    (hlo : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), (ν (Ioi s)).toReal = A + ∫ s, s ∂ν)
    (hhi : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, (ν (Ioi s)).toReal = ∫ s, s ∂ν - A) :
    ν {1 / 2}ᶜ = 0 ∧ (ν univ).toReal - ∫ s, s ∂ν = A := by
  set m := ∫ s, s ∂ν
  set M := (ν univ).toReal
  have hle : ∀ s, (ν (Ioi s)).toReal ≤ M := fun s =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  -- the lower half
  have hq := hlo (1 / 4) ⟨by norm_num, by norm_num⟩
  have hMA : M - m = A := by linarith [hle (1 / 4)]
  have hIic : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), ν (Iic s) = 0 := by
    intro s hs
    have h1 : (ν (Ioi s)).toReal = M := by rw [hlo s hs]; linarith
    have h2 : ν (Ioi s) = ν univ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi s)), h1, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have h3 := measure_compl (μ := ν) measurableSet_Ioi (measure_ne_top _ _) (s := Ioi s)
    rw [h2, tsub_self, compl_Ioi] at h3
    exact h3
  have hlow := null_Iio_half ν hν hIic
  -- the upper half
  set c := m - A
  have hc0 : 0 ≤ c := by
    have := hhi (3 / 4) ⟨by norm_num, by norm_num⟩
    rw [← this]; exact ENNReal.toReal_nonneg
  have hconst : ∀ n : ℕ, ν (Ioi (1 - 1 / ((n : ℝ) + 3))) = ENNReal.ofReal c := by
    intro n
    have h1 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [n.cast_nonneg (α := ℝ)])
    have h2 : 0 < 1 / ((n : ℝ) + 3) := by positivity
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), hhi _ ⟨by linarith, by linarith⟩]
  have hanti : Antitone fun n : ℕ => Ioi (1 - 1 / ((n : ℝ) + 3)) := by
    intro n k hnk
    apply Ioi_subset_Ioi
    have : 1 / ((k : ℝ) + 3) ≤ 1 / ((n : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 3)
    linarith
  have hinter : ⋂ n : ℕ, Ioi (1 - 1 / ((n : ℝ) + 3)) = Ici 1 := by
    ext x; simp only [mem_iInter, mem_Ioi, mem_Ici]
    constructor
    · intro h
      by_contra hx; push Not at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 1 - x by linarith)
      have := h n
      have : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · intro hx n; have : 0 < 1 / ((n : ℝ) + 3) := by positivity
      linarith
  have hIci : ν (Ici 1) = 0 := measure_mono_null (fun x hx => by
    rw [mem_compl_iff]; intro h; simp only [mem_Ici] at hx; linarith [h.2]) hν
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun n => measurableSet_Ioi.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, hIci] at hlim
  simp only [Function.comp_def, hconst] at hlim
  have hc : ENNReal.ofReal c = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hIoi : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, ν (Ioi s) = 0 := by
    intro s hs
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), hhi s hs]; exact hc
  have hhigh : ν (Ioi (1 / 2)) = 0 := by
    apply measure_mono_null (t := Ici 1 ∪ ⋃ n : ℕ, Ioi (1 / 2 + 1 / ((n : ℝ) + 3)))
    · intro x hx
      simp only [mem_Ioi] at hx
      by_cases hx1 : 1 ≤ x
      · exact Or.inl hx1
      · right
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < x - 1 / 2 by linarith)
        refine mem_iUnion.2 ⟨n, ?_⟩
        simp only [mem_Ioi]
        have : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
    · refine measure_union_null hIci (measure_iUnion_null fun n => hIoi _ ⟨?_, ?_⟩)
      · have : 0 < 1 / ((n : ℝ) + 3) := by positivity
        linarith
      · have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num)
          (by linarith [n.cast_nonneg (α := ℝ)])
        linarith
  refine ⟨measure_mono_null (fun x hx => ?_) (measure_union_null hlow hhigh), hMA⟩
  rcases lt_or_gt_of_ne (show x ≠ 1 / 2 from hx) with h | h
  · exact Or.inl h
  · exact Or.inr h

/-! ### Integration on `(0, 1)` -/

lemma integrableOn_Ioo_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ t, |f t| ≤ C) :
    IntegrableOn f (Ioo 0 1) :=
  (integrableOn_const (C := C) (by simp)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hb t)

lemma setIntegral_Ioo_reflect (f : ℝ → ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, f (1 - t) = ∫ t in Ioo (0 : ℝ) 1, f t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun t => f t) (1 : ℝ)]
  norm_num

lemma exists_of_ae_Ioo {P : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), P t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ t ∈ Ioo a b, P t := by
  by_contra hno
  push Not at hno
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h
  have : volume (Ioo a b) = 0 := measure_mono_null (fun t ht => by
    simp only [mem_ofPred_eq, not_imp]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hno t ht⟩) h
  rw [Real.volume_Ioo] at this
  exact absurd this (by simpa using hab)

/-- **The complementary-cuts lemma.** -/
theorem cut_lemma (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h₁ : ν₁ (Ioo 0 1)ᶜ = 0) (h₂ : ν₂ (Ioo 0 1)ᶜ = 0) {A : ℝ} (hA : 0 < A)
    (ha₁ : (ν₁ univ).toReal - ∫ s, s ∂ν₁ ≤ A) (ha₂ : (ν₂ univ).toReal - ∫ s, s ∂ν₂ ≤ A)
    (hcut : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ Bad A ((ν₁ (Ioi t)).toReal - ∫ s, s ∂ν₁)
        ((ν₂ (Ioi (1 - t))).toReal - ∫ s, s ∂ν₂)) :
    (ν₁ {1 / 2}ᶜ = 0 ∧ (ν₁ univ).toReal - ∫ s, s ∂ν₁ = A) ∧
    (ν₂ {1 / 2}ᶜ = 0 ∧ (ν₂ univ).toReal - ∫ s, s ∂ν₂ = A) := by
  set m₁ := ∫ s, s ∂ν₁
  set m₂ := ∫ s, s ∂ν₂
  set M₁ := (ν₁ univ).toReal
  set M₂ := (ν₂ univ).toReal
  set u : ℝ → ℝ := fun t => (ν₁ (Ioi t)).toReal - m₁ with hu_def
  set v : ℝ → ℝ := fun t => (ν₂ (Ioi (1 - t))).toReal - m₂ with hv_def
  have hum : Measurable u := (measurable_meas_Ioi ν₁).ennreal_toReal.sub_const _
  have hvm : Measurable v :=
    ((measurable_meas_Ioi ν₂).comp (measurable_const_sub 1)).ennreal_toReal.sub_const _
  have hle₁ : ∀ t, (ν₁ (Ioi t)).toReal ≤ M₁ := fun t =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  have hle₂ : ∀ t, (ν₂ (Ioi t)).toReal ≤ M₂ := fun t =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  have hule : ∀ t, u t ≤ A := fun t => by simp only [u]; linarith [hle₁ t]
  have hvle : ∀ t, v t ≤ A := fun t => by simp only [v]; linarith [hle₂ (1 - t)]
  have hub : ∀ t, |u t| ≤ M₁ + |m₁| := fun t => by
    have h0 : 0 ≤ (ν₁ (Ioi t)).toReal := ENNReal.toReal_nonneg
    simp only [u]; rw [abs_le]; constructor <;> linarith [hle₁ t, abs_nonneg m₁, neg_abs_le m₁, le_abs_self m₁]
  have hvb : ∀ t, |v t| ≤ M₂ + |m₂| := fun t => by
    have h0 : 0 ≤ (ν₂ (Ioi (1 - t))).toReal := ENNReal.toReal_nonneg
    simp only [v]; rw [abs_le]; constructor <;> linarith [hle₂ (1 - t), abs_nonneg m₂, neg_abs_le m₂, le_abs_self m₂]
  have hui := integrableOn_Ioo_of_bdd hum hub
  have hvi := integrableOn_Ioo_of_bdd hvm hvb
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, A + 2 * (u t + v t) ≤ max (u t) (v t) := fun t ht =>
    le_max_of_not_bad hA (hcut t ht)
  have hvol : volume.real (Ioo (0 : ℝ) 1) = 1 := by simp [Measure.real]
  -- the integrals of `u` and `v` vanish
  have hiu : ∫ t in Ioo 0 1, u t = 0 := by
    simp only [u]
    rw [integral_sub (integrableOn_Ioo_of_bdd (measurable_meas_Ioi ν₁).ennreal_toReal
      (C := M₁) fun t => by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hle₁ t)
      (integrableOn_const (by simp)), integral_meas_Ioi ν₁ h₁, setIntegral_const, hvol]
    simp [m₁]
  have hiv : ∫ t in Ioo 0 1, v t = 0 := by
    simp only [v]
    rw [integral_sub (by
        have := integrableOn_Ioo_of_bdd ((measurable_meas_Ioi ν₂).comp
          (measurable_const_sub 1)).ennreal_toReal (C := M₂)
          (fun t => by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hle₂ (1 - t))
        exact this)
      (integrableOn_const (by simp)),
      setIntegral_Ioo_reflect (fun t => (ν₂ (Ioi t)).toReal), integral_meas_Ioi ν₂ h₂,
      setIntegral_const, hvol]
    simp [m₂]
  -- `max (u, v) = A` and `u + v = 0` almost everywhere
  have hmaxi : IntegrableOn (fun t => A - max (u t) (v t)) (Ioo 0 1) :=
    (integrableOn_const (by simp)).sub (hui.sup hvi)
  have hmax0 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), A - max (u t) (v t) = 0 := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t => A - max (u t) (v t) :=
      Eventually.of_forall fun t => by simp only [Pi.zero_apply]; linarith [max_le (hule t) (hvle t)]
    have hle : ∫ t in Ioo 0 1, (A - max (u t) (v t)) ≤ 0 := by
      calc ∫ t in Ioo 0 1, (A - max (u t) (v t)) ≤ ∫ t in Ioo 0 1, (-2 * (u t + v t)) :=
            setIntegral_mono_on hmaxi ((hui.add hvi).const_mul (-2)) measurableSet_Ioo
              fun t ht => by linarith [hpt t ht]
        _ = 0 := by rw [integral_const_mul, integral_add hui hvi, hiu, hiv]; ring
    have h0 : ∫ t in Ioo 0 1, (A - max (u t) (v t)) = 0 :=
      le_antisymm hle (setIntegral_nonneg measurableSet_Ioo fun t _ => by
        linarith [max_le (hule t) (hvle t)])
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hmaxi).1 h0
  have hsum0 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), u t + v t = 0 := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t => -(u t + v t) := by
      filter_upwards [hmax0, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      simp only [Pi.zero_apply]; linarith [hpt t hmem]
    have h0 : ∫ t in Ioo 0 1, -(u t + v t) = 0 := by
      rw [integral_neg, integral_add hui hvi, hiu, hiv]; simp
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hui.add hvi).neg).1 h0] with t ht
    simp only [Pi.zero_apply] at ht; linarith
  have hdich : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (u t = A ∨ u t = -A) ∧ v t = -u t := by
    filter_upwards [hmax0, hsum0] with t h1 h2
    refine ⟨?_, by linarith⟩
    rcases le_total (u t) (v t) with h | h
    · rw [max_eq_right h] at h1; right; linarith
    · rw [max_eq_left h] at h1; left; linarith
  -- monotonicity
  have hu_anti : ∀ {t s}, t ≤ s → u s ≤ u t := fun {t s} hts => by
    simp only [u]
    linarith [ENNReal.toReal_mono (measure_ne_top ν₁ _) (measure_mono (Ioi_subset_Ioi hts) : ν₁ (Ioi s) ≤ ν₁ (Ioi t))]
  have hv_mono : ∀ {t s}, t ≤ s → v t ≤ v s := fun {t s} hts => by
    simp only [v]
    linarith [ENNReal.toReal_mono (measure_ne_top ν₂ _)
      (measure_mono (Ioi_subset_Ioi (by linarith : 1 - s ≤ 1 - t)) : ν₂ (Ioi (1 - t)) ≤ ν₂ (Ioi (1 - s)))]
  -- splitting the integral of `u`
  have hsplit : ∀ t ∈ Ioo (0 : ℝ) 1, ∫ s in Ioo 0 1, u s = (∫ s in Ioc 0 t, u s) + ∫ s in Ioo t 1, u s := by
    intro t ht
    rw [← setIntegral_union (Set.disjoint_left.2 fun s (h1 : s ∈ Ioc 0 t) (h2 : s ∈ Ioo t 1) => by
        linarith [h1.2, h2.1])
      measurableSet_Ioo (hui.mono_set (show Ioc 0 t ⊆ Ioo 0 1 from fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩))
      (hui.mono_set (show Ioo t 1 ⊆ Ioo 0 1 from fun s hs => ⟨by linarith [hs.1, ht.1], hs.2⟩))]
    congr 2
    ext s; simp only [mem_Ioo, mem_union, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hs : s ≤ t; exacts [Or.inl ⟨h1, hs⟩, Or.inr ⟨not_le.1 hs, h2⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [⟨h1, by linarith [ht.2]⟩, ⟨by linarith [ht.1], h2⟩]
  have hsub_ae : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → ∀ {P : ℝ → Prop},
      (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), P t) → ∀ᵐ t ∂(volume.restrict (Ioo a b)), P t :=
    fun {a b} ha hb {P} h => ae_restrict_of_ae_restrict_of_subset
      (show Ioo a b ⊆ Ioo 0 1 from fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) h
  have hvolI : ∀ {a b : ℝ}, a ≤ b → volume.real (Ioc a b) = b - a := fun {a b} h => by
    simp [Measure.real, Real.volume_Ioc, h]
  have hvolO : ∀ {a b : ℝ}, a ≤ b → volume.real (Ioo a b) = b - a := fun {a b} h => by
    simp [Measure.real, Real.volume_Ioo, h]
  have hu_lo : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), u t = A := by
    intro t ht
    by_contra hne
    have hlt : u t < A := lt_of_le_of_ne (hule t) hne
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have h1 : ∫ s in Ioc 0 t, u s ≤ A * t := by
      calc ∫ s in Ioc 0 t, u s ≤ ∫ s in Ioc 0 t, A :=
            setIntegral_mono_on (hui.mono_set (show Ioc 0 t ⊆ Ioo 0 1 from
              fun s hs => ⟨hs.1, by linarith [hs.2, ht1.2]⟩))
              (integrableOn_const (by simp)) measurableSet_Ioc fun s _ => hule s
        _ = A * t := by rw [setIntegral_const, hvolI ht.1.le]; simp; ring
    have h2 : ∫ s in Ioo t 1, u s ≤ -A * (1 - t) := by
      calc ∫ s in Ioo t 1, u s ≤ ∫ s in Ioo t 1, -A :=
            setIntegral_mono_on_ae (hui.mono_set (show Ioo t 1 ⊆ Ioo 0 1 from
              fun s hs => ⟨by linarith [hs.1, ht1.1], hs.2⟩))
              (integrableOn_const (by simp)) measurableSet_Ioo (by
                filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
                  (hsub_ae ht1.1.le le_rfl hdich)] with s hd hs
                rcases (hd hs).1 with h | h
                · exact absurd h (ne_of_lt (lt_of_le_of_lt (hu_anti hs.1.le) hlt))
                · exact h.le)
        _ = -A * (1 - t) := by rw [setIntegral_const, hvolO ht1.2.le]; simp; ring
    have := hsplit t ht1
    rw [hiu] at this
    nlinarith [ht.2]
  have hu_hi : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, u t = -A := by
    intro t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    by_contra hne
    have hdich' := hsub_ae le_rfl ht1.2.le (P := fun s => (u s = A ∨ u s = -A) ∧ v s = -u s) hdich
    -- `u > -A` at `t`, hence on `(0, t)` the value `A`
    have hgt : -A < u t := by
      obtain ⟨s, hs, hd⟩ := exists_of_ae_Ioo hdich (show (0 : ℝ) ≤ t by linarith [ht1.1]) ht.2 le_rfl
      have := hu_anti hs.1.le
      rcases hd.1 with h | h
      · rcases lt_or_eq_of_le (show -A ≤ u t by linarith) with h' | h'
        · exact h'
        · exact absurd h'.symm hne
      · rcases lt_or_eq_of_le (show -A ≤ u t by linarith) with h' | h'
        · exact h'
        · exact absurd h'.symm hne
    have h1 : A * t ≤ ∫ s in Ioc 0 t, u s := by
      calc A * t = ∫ s in Ioc 0 t, A := by rw [setIntegral_const, hvolI ht1.1.le]; simp; ring
        _ ≤ ∫ s in Ioc 0 t, u s := by
          apply setIntegral_mono_on_ae (integrableOn_const (by simp))
            (hui.mono_set (show Ioc 0 t ⊆ Ioo 0 1 from fun s hs => ⟨hs.1, by linarith [hs.2, ht1.2]⟩))
            measurableSet_Ioc
          have hd2 := ae_restrict_of_ae_restrict_of_subset (s := Ioc (0 : ℝ) t) (t := Ioo 0 1)
            (show Ioc 0 t ⊆ Ioo 0 1 from fun s hs => ⟨hs.1, by linarith [hs.2, ht1.2]⟩) hdich
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hd2] with s hd hs
          rcases (hd hs).1 with h | h
          · exact h.ge
          · exact absurd h (ne_of_gt (lt_of_lt_of_le hgt (hu_anti hs.2)))
    have h2 : -A * (1 - t) ≤ ∫ s in Ioo t 1, u s := by
      calc -A * (1 - t) = ∫ s in Ioo t 1, -A := by rw [setIntegral_const, hvolO ht1.2.le]; simp; ring
        _ ≤ ∫ s in Ioo t 1, u s := by
          apply setIntegral_mono_on_ae (integrableOn_const (by simp))
            (hui.mono_set (show Ioo t 1 ⊆ Ioo 0 1 from fun s hs => ⟨by linarith [hs.1, ht1.1], hs.2⟩))
            measurableSet_Ioo
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hsub_ae ht1.1.le le_rfl hdich)]
            with s hd hs
          rcases (hd hs).1 with h | h
          · rw [h]; linarith
          · exact h.ge
    have := hsplit t ht1
    rw [hiu] at this
    nlinarith [ht.1]
  -- `v` on the two halves
  have hv_hi : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, v t = A := by
    intro t ht
    obtain ⟨s, hs, hd⟩ := exists_of_ae_Ioo hdich (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.1 ht.2.le
    have hus := hu_hi s ⟨hs.1, by linarith [hs.2, ht.2]⟩
    have := hv_mono hs.2.le
    linarith [hvle t, hd.2]
  have hv_lo : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), v t = -A := by
    intro t ht
    obtain ⟨s, hs, hd⟩ := exists_of_ae_Ioo hdich ht.1.le ht.2 (by norm_num)
    obtain ⟨s', hs', hd'⟩ := exists_of_ae_Ioo hdich le_rfl ht.1 (by linarith [ht.2])
    have h1 := hu_lo s ⟨by linarith [hs.1, ht.1], hs.2⟩
    have h2 := hu_lo s' ⟨hs'.1, by linarith [hs'.2, ht.2]⟩
    have := hv_mono hs.1.le
    have := hv_mono hs'.2.le
    linarith [hd.2, hd'.2]
  refine ⟨concentrated ν₁ h₁ ha₁ (fun s hs => by have := hu_lo s hs; simp only [u] at this; linarith)
      (fun s hs => by have := hu_hi s hs; simp only [u] at this; linarith),
    concentrated ν₂ h₂ ha₂ (fun s hs => ?_) (fun s hs => ?_)⟩
  · have := hv_hi (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [v, sub_sub_cancel] at this; linarith
  · have := hv_lo (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [v, sub_sub_cancel] at this; linarith

end BridgePlan.Torus

end

/-! ## Part `Torus.HeightMeas` -/

section

/-!
# Block `Reduce`, 5.5: measure facts about heights

* `measurable_height`; `height_pos_of_mem` (a point of `O_i` has positive height);
* `measure_inter_openCore`: for an `H`-invariant measurable `E`, `μ(E ∩ O_i) = ∫_E θ_i dμ`;
* `measure_one_diff`: `μ({θ_i = 1} \ O_i) = 0`;
* `symmDiff_subset_parts`: an `H`-invariant edit between `{θ_i = 1}` and `{θ_i > 0}` differs from the
  core by at most the partial set, up to null sets.
-/

open MeasureTheory Topology Set Filter

namespace BridgePlan.Torus

variable {F : FailSeq} (hG : GoodLimit F) (H : AddSubgroup Amb) [CompactSpace H]

local notation "μH" => (hG.L.μ : Measure Amb)

lemma height_eq_lintegral (i : Fin 3) (x : Amb) :
    height H hG i x = ∫⁻ h, (hG.Cr.openCore i).indicator 1 (x + h) ∂(mH H) := by
  rw [height, ← lintegral_indicator_one (measurableSet_shift hG i x)]
  rfl

lemma measurable_height (i : Fin 3) : Measurable (height H hG i) := by
  have : height H hG i = fun x => ∫⁻ h, (hG.Cr.openCore i).indicator 1 (x + h) ∂(mH H) :=
    funext (height_eq_lintegral hG H i)
  rw [this]
  exact ((measurable_one.indicator (measurableSet_openCore hG i)).comp measurable_add).lintegral_prod_right'

instance : (haarH H).IsOpenPosMeasure := by unfold haarH; infer_instance

lemma height_pos_of_mem (hHG : H ≤ hG.L.G) {i : Fin 3} {x : Amb} (hx : x ∈ hG.Cr.openCore i) :
    0 < height H hG i x := by
  obtain ⟨W, hWo, hW⟩ := openCore_eq_inter hG i
  have hxG : x ∈ hG.L.G := (openCore_subset_G hG i hx)
  set V : Set H := {h | x + (h : Amb) ∈ W}
  have hVo : IsOpen V := hWo.preimage ((continuous_const_add x).comp continuous_subtypeVal)
  have hVne : V.Nonempty := ⟨0, by simp only [V, mem_ofPred_eq, ZeroMemClass.coe_zero, add_zero]; rw [hW] at hx; exact hx.2⟩
  have hpos : 0 < haarH H V := hVo.measure_pos _ hVne
  unfold height
  rw [mH, Measure.map_apply continuous_subtypeVal.measurable (measurableSet_shift hG i x)]
  refine hpos.trans_le (measure_mono fun h hh => ?_)
  show x + (h : Amb) ∈ hG.Cr.openCore i
  rw [hW]; exact ⟨hG.L.G.add_mem hxG (hHG h.2), hh⟩

/-- `μ(E ∩ O_i) = ∫_E θ_i dμ` for an `H`-invariant measurable `E`. -/
lemma measure_inter_openCore (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) (i : Fin 3)
    {E : Set Amb} (hE : MeasurableSet E) (hinv : ∀ x, ∀ h ∈ H, x + h ∈ E ↔ x ∈ E) :
    μH (E ∩ hG.Cr.openCore i) = ∫⁻ x in E, height H hG i x ∂μH := by
  have hm := hE.inter (measurableSet_openCore hG i)
  have := lintegral_disint H hG.L hH hHG (measurable_one.indicator hm)
  rw [lintegral_indicator_one hm] at this
  rw [this, ← lintegral_indicator hE]
  apply lintegral_congr fun x => ?_
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx, height_eq_lintegral]
    apply lintegral_congr_ae
    filter_upwards [ae_mem_mH H hH] with h hh
    by_cases hxo : x + h ∈ hG.Cr.openCore i
    · rw [indicator_of_mem (s := E ∩ hG.Cr.openCore i)
        (show x + h ∈ E ∩ hG.Cr.openCore i from ⟨(hinv x h hh).2 hx, hxo⟩), indicator_of_mem hxo]
    · rw [indicator_of_notMem (s := E ∩ hG.Cr.openCore i)
        (fun (hm' : x + h ∈ E ∩ hG.Cr.openCore i) => hxo hm'.2), indicator_of_notMem hxo]
  · rw [indicator_of_notMem hx]
    calc _ = ∫⁻ _h, (0 : ENNReal) ∂(mH H) := lintegral_congr_ae (by
          filter_upwards [ae_mem_mH H hH] with h hh
          exact indicator_of_notMem (s := E ∩ hG.Cr.openCore i)
            (fun (hm' : x + h ∈ E ∩ hG.Cr.openCore i) => hx ((hinv x h hh).1 hm'.1)) _)
      _ = 0 := lintegral_zero

lemma height_inv (i : Fin 3) (S : Set ENNReal) : ∀ x, ∀ h ∈ H,
    x + h ∈ {y | height H hG i y ∈ S} ↔ x ∈ {y | height H hG i y ∈ S} := fun x h hh => by
  simp only [mem_ofPred_eq, height_add H hG i x hh]

lemma measure_one_diff (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) (i : Fin 3) :
    μH ({x | height H hG i x = 1} \ hG.Cr.openCore i) = 0 := by
  set E := {x | height H hG i x = 1}
  have hE : MeasurableSet E := measurable_height hG H i (measurableSet_singleton 1)
  have h1 := measure_inter_openCore hG H hH hHG i hE (height_inv hG H i {1})
  have h2 : ∫⁻ x in E, height H hG i x ∂μH = μH E := by
    rw [setLIntegral_congr_fun hE (g := fun _ => 1) (fun x hx => hx), setLIntegral_const, one_mul]
  rw [h2] at h1
  have := measure_sdiff_add_inter E (measurableSet_openCore hG i) (μ := μH)
  rw [h1] at this
  have h3 : (μH (E \ hG.Cr.openCore i)).toReal + (μH E).toReal = (μH E).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), this]
  have h4 : (μH (E \ hG.Cr.openCore i)).toReal = 0 := by linarith
  exact ((ENNReal.toReal_eq_zero_iff _).1 h4).resolve_right (measure_ne_top _ _)

lemma measurableSet_parts (i : Fin 3) : MeasurableSet (parts hG H i) :=
  (measurableSet_lt measurable_const (measurable_height hG H i)).inter
    (measurableSet_lt (measurable_height hG H i) measurable_const)

lemma height_cases {i : Fin 3} {x : Amb} (hx : x ∉ parts hG H i) :
    height H hG i x = 0 ∨ height H hG i x = 1 := by
  simp only [parts, mem_ofPred_eq, not_and_or, not_lt] at hx
  rcases hx with h | h
  · exact Or.inl (le_antisymm h zero_le)
  · exact Or.inr (le_antisymm (height_le_one H hG i x) h)

/-- An `H`-invariant edit between `{θ = 1}` and `{θ > 0}` is within `μ(parts)` of the core. -/
lemma toReal_symmDiff_le_parts (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) (i : Fin 3)
    {E : Set Amb} (h1 : {x | height H hG i x = 1} ⊆ E) (h0 : E ⊆ {x | 0 < height H hG i x}) :
    (μH (symmDiff E (hG.Cr.core i))).toReal ≤ (μH (parts hG H i)).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  calc μH (symmDiff E (hG.Cr.core i))
      ≤ μH (parts hG H i ∪ (({x | height H hG i x = 1} \ hG.Cr.openCore i) ∪
          (hG.Cr.core i \ hG.Cr.openCore i))) := measure_mono ?_
    _ ≤ μH (parts hG H i) + μH (({x | height H hG i x = 1} \ hG.Cr.openCore i) ∪
          (hG.Cr.core i \ hG.Cr.openCore i)) := measure_union_le _ _
    _ = μH (parts hG H i) := by
      rw [measure_union_null (measure_one_diff hG H hH hHG i) (measure_core_diff hG i), add_zero]
  rintro x (⟨hxE, hxc⟩ | ⟨hxc, hxE⟩)
  · have hxO : x ∉ hG.Cr.openCore i := fun h => hxc (openCore_sub_core hG i h)
    have hpos : 0 < height H hG i x := h0 hxE
    by_cases hx1 : height H hG i x = 1
    · exact Or.inr (Or.inl ⟨hx1, hxO⟩)
    · exact Or.inl ⟨hpos, lt_of_le_of_ne (height_le_one H hG i x) hx1⟩
  · by_cases hxO : x ∈ hG.Cr.openCore i
    · have hpos := height_pos_of_mem hG H hHG hxO
      have hx1 : height H hG i x ≠ 1 := fun h => hxE (h1 h)
      exact Or.inl ⟨hpos, lt_of_le_of_ne (height_le_one H hG i x) hx1⟩
    · exact Or.inr (Or.inr ⟨hxc, hxO⟩)

/-- The distribution of the heights on the partial set. -/
noncomputable def heightDist (i : Fin 3) : Measure ℝ :=
  ((hG.L.μ : Measure Amb).restrict (parts hG H i)).map fun x => (height H hG i x).toReal

instance (i : Fin 3) : IsFiniteMeasure (heightDist hG H i) := by
  unfold heightDist; infer_instance

lemma measurable_height_toReal (i : Fin 3) : Measurable fun x => (height H hG i x).toReal :=
  (measurable_height hG H i).ennreal_toReal

lemma heightDist_apply (i : Fin 3) {S : Set ℝ} (hS : MeasurableSet S) :
    heightDist hG H i S = μH ({x | (height H hG i x).toReal ∈ S} ∩ parts hG H i) := by
  rw [heightDist, Measure.map_apply (measurable_height_toReal hG H i) hS, Measure.restrict_apply
    (measurable_height_toReal hG H i hS)]
  rfl

lemma heightDist_support (i : Fin 3) : heightDist hG H i (Ioo 0 1)ᶜ = 0 := by
  rw [heightDist_apply hG H i measurableSet_Ioo.compl]
  apply measure_mono_null _ measure_empty
  rintro x ⟨hx, hp, hlt⟩
  apply hx
  have hne : height H hG i x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (height_le_one H hG i x)
  refine ⟨ENNReal.toReal_pos hp.ne' hne, ?_⟩
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).2 hlt

lemma integral_heightDist (i : Fin 3) :
    ∫ s, s ∂(heightDist hG H i) = (∫⁻ x in parts hG H i, height H hG i x ∂μH).toReal := by
  rw [heightDist, integral_map (f := fun s : ℝ => s) (measurable_height_toReal hG H i).aemeasurable
    aestronglyMeasurable_id, integral_toReal (measurable_height hG H i).aemeasurable]
  exact Eventually.of_forall fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (height_le_one H hG i x)
    |>.lt_top

/-- **The gain of a threshold edit.** For `0 ≤ t < 1`,
`μ{θ > t} − μ(X_i) = ν(t, ∞) − ∫ s dν`. -/
lemma gain_threshold (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) (i : Fin 3) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (μH {x | t < (height H hG i x).toReal}).toReal - (μH (hG.Cr.core i)).toReal =
      (heightDist hG H i (Ioi t)).toReal - ∫ s, s ∂(heightDist hG H i) := by
  set P := parts hG H i
  set T1 := {x | height H hG i x = 1}
  have hP := measurableSet_parts hG H i
  have hT1 : MeasurableSet T1 := measurable_height hG H i (measurableSet_singleton 1)
  have hE : MeasurableSet {x | t < (height H hG i x).toReal} :=
    measurableSet_lt measurable_const (measurable_height_toReal hG H i)
  -- the edit splits into its partial part and `T1`
  have hsplitE : μH {x | t < (height H hG i x).toReal} =
      μH ({x | t < (height H hG i x).toReal} ∩ P) + μH T1 := by
    rw [← measure_inter_add_sdiff _ hP]
    congr 1
    congr 1
    ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, T1]
    constructor
    · rintro ⟨hxt, hxP⟩
      rcases height_cases hG H hxP with h | h
      · rw [h] at hxt; simp at hxt; linarith
      · exact h
    · intro h
      refine ⟨by rw [h]; simpa using ht1, fun hxP => ?_⟩
      exact (lt_irrefl _ (h ▸ hxP.2))
  -- the core splits likewise
  have hcore : μH (hG.Cr.core i) = (∫⁻ x in P, height H hG i x ∂μH) + μH T1 := by
    rw [← measure_openCore hG i]
    have h1 := measure_inter_openCore hG H hH hHG i MeasurableSet.univ (fun _ _ _ => by simp)
    rw [univ_inter, Measure.restrict_univ] at h1
    rw [h1, ← lintegral_add_compl _ hP]
    congr 1
    rw [setLIntegral_congr_fun hP.compl (g := T1.indicator 1) (fun x hx => ?_),
      lintegral_indicator_one hT1, Measure.restrict_apply hT1]
    · congr 1
      ext x; simp only [mem_inter_iff, mem_compl_iff, T1, mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hxP => lt_irrefl _ (h ▸ hxP.2)⟩⟩
    · rcases height_cases hG H hx with h | h
      · rw [h, indicator_of_notMem]; simp [T1, h]
      · rw [h, indicator_of_mem (show x ∈ T1 from h)]; rfl
  rw [hsplitE, hcore, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (by
      exact ne_top_of_le_ne_top (measure_ne_top μH P) (by
        calc ∫⁻ x in P, height H hG i x ∂μH ≤ ∫⁻ _x in P, 1 ∂μH :=
              lintegral_mono fun x => height_le_one H hG i x
          _ = μH P := by rw [setLIntegral_const, one_mul])) (measure_ne_top _ _),
    heightDist_apply hG H i measurableSet_Ioi, integral_heightDist]
  simp only [mem_Ioi]
  ring

end BridgePlan.Torus

end

/-! ## Part `Torus.HalfHeights` -/

section

/-!
# Block `Reduce`, 5.5: heights on partial sets are `1/2` (paper w5, Prop. `prop:2H`, complementary cuts)

`half_heights`: if `H ≠ 0` and the partial sets are within the radius of local optimality, the height
distribution on every partial set is the point mass at `1/2`. Proof: the cut edits
`E_k = {θ_k > 0}`, `E_i = {θ_i > t}`, `E_j = {θ_j > 1 − t}` avoid zero (`pair_bound`), are close to
the cores (`toReal_symmDiff_le_parts`), and have gains `(a_k, u(t), v(t))` (`gain_threshold`);
local optimality excludes `Bad`, and `cut_lemma` applies.
-/

open MeasureTheory Topology Set Filter
open scoped Pointwise

namespace BridgePlan.Torus

open FA

variable {F : FailSeq} (hG : GoodLimit F) (H : AddSubgroup Amb) [CompactSpace H]

local notation "μH" => (hG.L.μ : Measure Amb)

/-- The total missing height `a_i = ∫_{P_i} (1 − θ_i) dμ`. -/
noncomputable def aGap (i : Fin 3) : ℝ :=
  (heightDist hG H i univ).toReal - ∫ s, s ∂(heightDist hG H i)

lemma heightDist_Ioi_zero (i : Fin 3) : heightDist hG H i (Ioi 0) = heightDist hG H i univ := by
  apply le_antisymm (measure_mono (subset_univ _))
  calc heightDist hG H i univ ≤ heightDist hG H i (Ioi 0 ∪ (Ioo 0 1)ᶜ) :=
        measure_mono fun s _ => by
          by_cases hs : s ∈ Ioo (0 : ℝ) 1
          · exact Or.inl hs.1
          · exact Or.inr hs
    _ ≤ heightDist hG H i (Ioi 0) + heightDist hG H i (Ioo 0 1)ᶜ := measure_union_le _ _
    _ = heightDist hG H i (Ioi 0) := by rw [heightDist_support, add_zero]

lemma aGap_pos (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) {h₀ : Amb} (hh₀ : h₀ ∈ H)
    (hne : h₀ ≠ 0) (i : Fin 3) : 0 < aGap hG H i := by
  set P := parts hG H i
  have hP := measurableSet_parts hG H i
  have hPpos : 0 < μH P := parts_pos hG H hH hHG hh₀ hne i
  have huniv : heightDist hG H i univ = μH P := by
    rw [heightDist_apply hG H i MeasurableSet.univ]; simp [P]
  have hsplit : μH P = (∫⁻ x in P, height H hG i x ∂μH) + ∫⁻ x in P, (1 - height H hG i x) ∂μH := by
    rw [← lintegral_add_left (measurable_height hG H i)]
    rw [setLIntegral_congr_fun hP (g := fun _ => 1) (fun x _ => add_tsub_cancel_of_le
      (height_le_one H hG i x)), setLIntegral_const, one_mul]
  have hpos : 0 < ∫⁻ x in P, (1 - height H hG i x) ∂μH := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [lintegral_eq_zero_iff (f := fun x => 1 - height H hG i x)
        (measurable_const.sub (measurable_height hG H i)),
      EventuallyEq, ae_restrict_iff' hP] at h0
    apply hPpos.ne'
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [h0] with x hx hxP
    have := hx hxP
    simp only [Pi.zero_apply, tsub_eq_zero_iff_le] at this
    exact absurd hxP.2 (not_lt.2 this)
  have hfin1 : ∫⁻ x in P, height H hG i x ∂μH ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μH P)
    (by rw [hsplit]; exact le_self_add)
  have hfin2 : ∫⁻ x in P, (1 - height H hG i x) ∂μH ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μH P)
    (by rw [hsplit]; exact le_add_self)
  unfold aGap
  rw [huniv, integral_heightDist, hsplit, ENNReal.toReal_add hfin1 hfin2]
  have := ENNReal.toReal_pos hpos.ne' hfin2
  linarith

/-- Three subsets of `Amb` with no zero-sum triple. -/
def AvoidAmb (A B C : Set Amb) : Prop := ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, x + y + z ≠ 0

lemma avoidAmb_iff (S : Fin 3 → Set Amb) :
    (0 : Amb) ∉ S 0 + S 1 + S 2 ↔ AvoidAmb (S 0) (S 1) (S 2) := by
  constructor
  · intro h x hx y hy z hz hs
    exact h ⟨x + y, ⟨x, hx, y, hy, rfl⟩, z, hz, hs⟩
  · rintro h ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, hs⟩
    exact h x hx y hy z hz hs

lemma AvoidAmb.perm12 {A B C : Set Amb} (h : AvoidAmb A B C) : AvoidAmb B A C :=
  fun x hx y hy z hz hs => h y hy x hx z hz (by rw [← hs]; abel)

lemma AvoidAmb.perm23 {A B C : Set Amb} (h : AvoidAmb A B C) : AvoidAmb A C B :=
  fun x hx y hy z hz hs => h x hx z hz y hy (by rw [← hs]; abel)

lemma avoidAmb_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (S : Fin 3 → Set Amb) :
    AvoidAmb (S i) (S j) (S k) ↔ AvoidAmb (S 0) (S 1) (S 2) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
    constructor <;> intro h <;>
    first | exact h.perm12 | exact h.perm23 | exact h.perm12.perm23 | exact h.perm23.perm12 | exact h.perm12.perm23.perm12

omit [CompactSpace H] in
/-- The all-margins exclusion, for any ordering `(k, i, j)` of the sides. -/
lemma not_bad_of_localOptimal {ρ : ℝ} (hLO : LocalOptimal hG ρ) {k i j : Fin 3} (hki : k ≠ i)
    (hkj : k ≠ j) (hij : i ≠ j) (E : Fin 3 → Set Amb) (hm : ∀ l, MeasurableSet (E l))
    (hav : AvoidAmb (E k) (E i) (E j))
    (hd : ∀ l, (μH (symmDiff (E l) (hG.Cr.core l))).toReal < ρ) :
    ¬ Bad ((μH (E k)).toReal - (μH (hG.Cr.core k)).toReal)
      ((μH (E i)).toReal - (μH (hG.Cr.core i)).toReal)
      ((μH (E j)).toReal - (μH (hG.Cr.core j)).toReal) := by
  intro hbad
  apply hLO E hm (by rw [avoidAmb_iff, ← avoidAmb_perm hki hkj hij]; exact hav) hd
  set g : Fin 3 → ℝ := fun l => (μH (E l)).toReal - (μH (hG.Cr.core l)).toReal
  show 0 < g 0 + g 1 + g 2 ∧ ∀ l, Constrained hG.α l → 0 < g 0 + g 1 + g 2 + g l
  obtain ⟨h1, h2, h3, h4⟩ := hbad
  rw [sum3_perm hki hkj hij g]
  refine ⟨h1, fun l _ => ?_⟩
  rcases fin3_eq hki hkj hij l with rfl | rfl | rfl
  exacts [h2, h3, h4]

lemma threshold_between (i : Fin 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    {x | height H hG i x = 1} ⊆ {x | s < (height H hG i x).toReal} ∧
    {x | s < (height H hG i x).toReal} ⊆ {x | 0 < height H hG i x} := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [mem_ofPred_eq] at hx ⊢; rw [hx]; simpa using hs1
  · simp only [mem_ofPred_eq] at hx ⊢
    rw [pos_iff_ne_zero]; intro h; rw [h] at hx; simp at hx; linarith

/-- One application of the cuts, with `k` a maximizer of the missing heights. -/
lemma cut_pair (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) {ρ : ℝ} (hLO : LocalOptimal hG ρ)
    (hsmall : ∀ l, (μH (parts hG H l)).toReal < ρ) {h₀ : Amb} (hh₀ : h₀ ∈ H) (hne : h₀ ≠ 0)
    {k i j : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (hi : aGap hG H i ≤ aGap hG H k) (hj : aGap hG H j ≤ aGap hG H k) :
    (heightDist hG H i {1 / 2}ᶜ = 0 ∧ aGap hG H i = aGap hG H k) ∧
    (heightDist hG H j {1 / 2}ᶜ = 0 ∧ aGap hG H j = aGap hG H k) := by
  have hA := aGap_pos hG H hH hHG hh₀ hne k
  refine cut_lemma (heightDist hG H i) (heightDist hG H j) (heightDist_support hG H i)
    (heightDist_support hG H j) hA hi hj fun t ht => ?_
  classical
  set E : Fin 3 → Set Amb := fun l => if l = k then {x | 0 < (height H hG k x).toReal}
    else if l = i then {x | t < (height H hG i x).toReal} else {x | 1 - t < (height H hG j x).toReal}
  have hEk : E k = {x | 0 < (height H hG k x).toReal} := by simp [E]
  have hEi : E i = {x | t < (height H hG i x).toReal} := by simp [E, Ne.symm hki]
  have hEj : E j = {x | 1 - t < (height H hG j x).toReal} := by simp [E, Ne.symm hkj, Ne.symm hij]
  have hcases := fin3_eq hki hkj hij
  have hthr : ∀ l, ∃ s, 0 ≤ s ∧ s < 1 ∧ E l = {x | s < (height H hG l x).toReal} := by
    intro l
    rcases hcases l with rfl | rfl | rfl
    · exact ⟨0, le_rfl, one_pos, hEk⟩
    · exact ⟨t, ht.1.le, ht.2, hEi⟩
    · exact ⟨1 - t, by linarith [ht.2], by linarith [ht.1], hEj⟩
  have hm : ∀ l, MeasurableSet (E l) := fun l => by
    obtain ⟨s, -, -, he⟩ := hthr l
    rw [he]; exact measurableSet_lt measurable_const (measurable_height_toReal hG H l)
  have hd : ∀ l, (μH (symmDiff (E l) (hG.Cr.core l))).toReal < ρ := fun l => by
    obtain ⟨s, hs0, hs1, he⟩ := hthr l
    obtain ⟨h1, h0⟩ := threshold_between hG H l hs0 hs1
    rw [he]
    exact (toReal_symmDiff_le_parts hG H hH hHG l h1 h0).trans_lt (hsmall l)
  have hav : AvoidAmb (E k) (E i) (E j) := by
    rw [hEk, hEi, hEj]
    intro x hx y hy z hz hsum
    simp only [mem_ofPred_eq] at hx hy hz
    have hxk : 0 < height H hG k x := by
      rw [pos_iff_ne_zero]; intro h; rw [h] at hx; simp at hx
    have hb := pair_bound H hG hH hij (Ne.symm hkj) (Ne.symm hki) (xa := y) (xb := z) (xc := x)
      (by rw [← hsum]; abel) hxk
    have hfy : height H hG i y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (height_le_one H hG i y)
    have hfz : height H hG j z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (height_le_one H hG j z)
    have := ENNReal.toReal_mono ENNReal.one_ne_top hb
    rw [ENNReal.toReal_add hfy hfz, ENNReal.toReal_one] at this
    linarith
  have hnb := not_bad_of_localOptimal hG hLO hki hkj hij E hm hav hd
  rw [hEk, hEi, hEj, gain_threshold hG H hH hHG k le_rfl one_pos,
    gain_threshold hG H hH hHG i ht.1.le ht.2,
    gain_threshold hG H hH hHG j (by linarith [ht.2]) (by linarith [ht.1]),
    heightDist_Ioi_zero] at hnb
  exact hnb

/-- **Heights on partial sets are `1/2`.** -/
theorem half_heights (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) {ρ : ℝ}
    (hLO : LocalOptimal hG ρ) (hsmall : ∀ l, (μH (parts hG H l)).toReal < ρ) {h₀ : Amb}
    (hh₀ : h₀ ∈ H) (hne : h₀ ≠ 0) : ∀ l, heightDist hG H l {1 / 2}ᶜ = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ l, aGap hG H l ≤ aGap hG H k := by
    exact Finite.exists_max (aGap hG H)
  obtain ⟨i, j, hki, hkj, hij⟩ : ∃ i j : Fin 3, k ≠ i ∧ k ≠ j ∧ i ≠ j := by
    fin_cases k
    exacts [⟨1, 2, by decide, by decide, by decide⟩, ⟨0, 2, by decide, by decide, by decide⟩,
      ⟨0, 1, by decide, by decide, by decide⟩]
  obtain ⟨⟨hνi, hai⟩, ⟨hνj, -⟩⟩ := cut_pair hG H hH hHG hLO hsmall hh₀ hne hki hkj hij (hk i) (hk j)
  obtain ⟨⟨hνk, -⟩, -⟩ := cut_pair hG H hH hHG hLO hsmall hh₀ hne hki.symm hij hkj
    (by rw [hai]) (by rw [hai]; exact hk j)
  intro l
  rcases fin3_eq hki hkj hij l with rfl | rfl | rfl
  exacts [hνk, hνi, hνj]

end BridgePlan.Torus

end
