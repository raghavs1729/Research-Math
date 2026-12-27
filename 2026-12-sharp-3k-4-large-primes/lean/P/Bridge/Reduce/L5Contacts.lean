import P.Bridge.Reduce.L4Heights
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod

/-!
# Block `Reduce`, layer `L5Contacts`

The parts `Torus.IndexTwo`, `Torus.Contacts`, `Torus.TwoH`, one `section` each.
Each section treats one step of the reduction.
-/

/-! ## Part `Torus.IndexTwo` -/

section

/-!
# Block `Reduce`, 5.5: three half sets avoiding zero are periodic under `2K`

In an abelian group `K` with an invariant (under translation and negation) probability `m`: if
`U, V, W` are measurable, of measure `1/2` each, and `u + v + w ≠ 0` for all `u ∈ U, v ∈ V, w ∈ W`,
then every `2g` is a period in measure of `U` (paper w5, proof of Prop. `prop:2H`, contacts: the
period group of `U` has index two). The proof avoids closedness of the period group: if
`g ∉ W − W` then `W + g` is a.e. the complement of `W`, so `2g` is a period of `W`; periods of `V`
and of `W` are periods of `U`.
-/

open MeasureTheory Set Filter

namespace BridgePlan.Torus

variable {K : Type*} [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd K] [MeasurableNeg K]
  (m : Measure K) [IsProbabilityMeasure m] [m.IsAddRightInvariant] [m.IsNegInvariant]

/-- `g` is a period in measure of `S`. -/
def Per (S : Set K) (g : K) : Prop := (fun y => y + g) ⁻¹' S =ᵐ[m] S

variable {m}

lemma qmp_add (g : K) : QuasiMeasurePreserving (fun y => y + g) m m :=
  (measurePreserving_add_right m g).quasiMeasurePreserving

lemma qmp_refl (z : K) : QuasiMeasurePreserving (fun h => -h + -z) m m :=
  ((measurePreserving_add_right m (-z)).comp (Measure.measurePreserving_neg m)).quasiMeasurePreserving

lemma Per.add {S : Set K} {g g' : K} (h : Per m S g) (h' : Per m S g') : Per m S (g + g') := by
  unfold Per at *
  have e : (fun y => y + (g + g')) ⁻¹' S = (fun y => y + g') ⁻¹' ((fun y => y + g) ⁻¹' S) := by
    ext y; simp [add_assoc, add_comm g g']
  rw [e]
  exact (QuasiMeasurePreserving.preimage_ae_eq (qmp_add g') h).trans h'

lemma Per.neg {S : Set K} {g : K} (h : Per m S g) : Per m S (-g) := by
  unfold Per at *
  have e : S = (fun y => y + -g) ⁻¹' ((fun y => y + g) ⁻¹' S) := by ext y; simp
  conv_rhs => rw [e]
  exact (QuasiMeasurePreserving.preimage_ae_eq (qmp_add (-g)) h).symm

lemma measure_refl (z : K) {S : Set K} (hS : MeasurableSet S) : m ((fun h => -h + -z) ⁻¹' S) = m S :=
  ((measurePreserving_add_right m (-z)).comp (Measure.measurePreserving_neg m)).measure_preimage
    hS.nullMeasurableSet

variable {X Y Z : Set K}

/-- For `z ∈ Z`, the reflected set `−z − Y` is a.e. the complement of `X`. -/
lemma refl_ae_compl (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXm : m X = 1 / 2)
    (hYm : m Y = 1 / 2) (hav : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x + y + z ≠ 0) {z : K} (hz : z ∈ Z) :
    (fun h => -h + -z) ⁻¹' Y =ᵐ[m] Xᶜ := by
  set R := (fun h => -h + -z) ⁻¹' Y
  have hR : MeasurableSet R := (measurable_neg.add_const (-z)) hY
  have hRX : R ⊆ Xᶜ := fun h hh hhX => hav h hhX _ hh z hz (by simp)
  have hRm : m R = 1 / 2 := by rw [measure_refl z hY, hYm]
  have hXc : m Xᶜ = 1 / 2 := by
    rw [prob_compl_eq_one_sub hX, hXm, one_div, ENNReal.one_sub_inv_two]
  exact ae_eq_of_subset_of_measure_ge hRX (by rw [hRm, hXc]) hR.nullMeasurableSet (measure_ne_top _ _)

/-- Periods of `Y` are periods of `X`. -/
lemma per_of_per (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXm : m X = 1 / 2)
    (hYm : m Y = 1 / 2) (hZm : m Z = 1 / 2) (hav : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x + y + z ≠ 0)
    {g : K} (hg : Per m Y g) : Per m X g := by
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero (μ := m) (s := Z) (by rw [hZm]; simp)
  set R := (fun h => -h + -z) ⁻¹' Y
  have hRX := refl_ae_compl hX hY hXm hYm hav hz
  have hgn := hg.neg
  have hR : (fun y => y + g) ⁻¹' R =ᵐ[m] R := by
    have e : (fun y => y + g) ⁻¹' R = (fun h => -h + -z) ⁻¹' ((fun y => y + -g) ⁻¹' Y) := by
      ext y; simp only [R, mem_preimage]; congr 1; abel
    rw [e]
    exact QuasiMeasurePreserving.preimage_ae_eq (qmp_refl z) hgn
  unfold Per
  have h1 : (fun y => y + g) ⁻¹' X = ((fun y => y + g) ⁻¹' Xᶜ)ᶜ := by simp
  rw [h1]
  have h2 : (fun y => y + g) ⁻¹' Xᶜ =ᵐ[m] (fun y => y + g) ⁻¹' R :=
    QuasiMeasurePreserving.preimage_ae_eq (qmp_add g) hRX.symm
  have h3 : Xᶜ =ᵐ[m] R := hRX.symm
  calc ((fun y => y + g) ⁻¹' Xᶜ)ᶜ =ᵐ[m] ((fun y => y + g) ⁻¹' R)ᶜ := h2.compl
    _ =ᵐ[m] Rᶜ := hR.compl
    _ =ᵐ[m] Xᶜᶜ := h3.symm.compl
    _ = X := compl_compl X

/-- Differences of points of `Z` are periods of `Y`. -/
lemma per_of_diff (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXm : m X = 1 / 2)
    (hYm : m Y = 1 / 2) (hav : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x + y + z ≠ 0) {w w' : K} (hw : w ∈ Z)
    (hw' : w' ∈ Z) : Per m Y (w - w') := by
  have h1 := refl_ae_compl hX hY hXm hYm hav hw
  have h2 := refl_ae_compl hX hY hXm hYm hav hw'
  have h12 := h2.trans h1.symm
  have e1 : (fun y => y + (w - w')) ⁻¹' Y =
      (fun h => -h + -w) ⁻¹' ((fun h => -h + -w') ⁻¹' Y) := by
    ext y; simp only [mem_preimage]; congr 1; abel
  have e2 : Y = (fun h => -h + -w) ⁻¹' ((fun h => -h + -w) ⁻¹' Y) := by
    ext y; simp only [mem_preimage]; congr! 1; abel
  unfold Per
  rw [e1]
  conv_rhs => rw [e2]
  exact QuasiMeasurePreserving.preimage_ae_eq (qmp_refl w) h12

/-- **Three half sets avoiding zero: every `2g` is a period of `U`.** -/
theorem per_two (hU : MeasurableSet X) (hV : MeasurableSet Y) (hW : MeasurableSet Z)
    (hUm : m X = 1 / 2) (hVm : m Y = 1 / 2) (hWm : m Z = 1 / 2)
    (hav : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x + y + z ≠ 0) (g : K) : Per m X (g + g) := by
  have hav' : ∀ x ∈ X, ∀ z ∈ Z, ∀ y ∈ Y, x + z + y ≠ 0 := fun x hx z hz y hy h =>
    hav x hx y hy z hz (by rw [← h]; abel)
  by_cases hc : ∃ w ∈ Z, w + g ∈ Z
  · obtain ⟨w, hw, hwg⟩ := hc
    have := per_of_diff hU hV hUm hVm hav hwg hw
    rw [add_sub_cancel_left] at this
    have hUg := per_of_per hU hV hUm hVm hWm hav this
    exact hUg.add hUg
  · push Not at hc
    set T := (fun y => y + g) ⁻¹' Z
    have hT : MeasurableSet T := measurable_add_const g hW
    have hTW : T ⊆ Zᶜ := fun y hy hyZ => hc y hyZ hy
    have hTm : m T = 1 / 2 := by
      rw [(measurePreserving_add_right m g).measure_preimage hW.nullMeasurableSet, hWm]
    have hZc : m Zᶜ = 1 / 2 := by rw [prob_compl_eq_one_sub hW, hWm, one_div, ENNReal.one_sub_inv_two]
    have hTae : T =ᵐ[m] Zᶜ :=
      ae_eq_of_subset_of_measure_ge hTW (by rw [hTm, hZc]) hT.nullMeasurableSet (measure_ne_top _ _)
    have hZ2 : Per m Z (g + g) := by
      unfold Per
      have e : (fun y => y + (g + g)) ⁻¹' Z = (fun y => y + g) ⁻¹' T := by
        ext y; simp [T, add_assoc]
      rw [e]
      calc (fun y => y + g) ⁻¹' T =ᵐ[m] (fun y => y + g) ⁻¹' Zᶜ :=
            QuasiMeasurePreserving.preimage_ae_eq (qmp_add g) hTae
        _ = Tᶜ := by simp [T]
        _ =ᵐ[m] Zᶜᶜ := hTae.compl
        _ = Z := compl_compl Z
    exact per_of_per hU hW hUm hWm hVm hav' hZ2

end BridgePlan.Torus

end

/-! ## Part `Torus.Contacts` -/

section

/-!
# Block `Reduce`, 5.5: contacts (paper w5, Prop. `prop:2H`, last step), part 1

* `exists_sigma_inv`: an `H`-invariant measurable set contains an `H`-invariant σ-compact subset
  of full measure.
* `contact_null`: with heights `1/2` on the partial sets, almost every point of the partial set of
  `O_i` (in `B_i`) is `−(y + z)` with `y ∈ B_j`, `z ∈ B_k`; otherwise adding those whole cosets to
  `O_i` gains half their measure for free, against local optimality.
-/

open MeasureTheory Topology Set Filter
open scoped Pointwise

namespace BridgePlan.Torus

open FA

variable {F : FailSeq} (hG : GoodLimit F) (H : AddSubgroup Amb) [CompactSpace H]

local notation "μH" => (hG.L.μ : Measure Amb)

/-- `H`-invariance of a set. -/
def HInv (S : Set Amb) : Prop := ∀ x, ∀ h ∈ H, x + h ∈ S ↔ x ∈ S

omit [CompactSpace H] in
lemma exists_sigma_inv (hH : IsClosed (H : Set Amb)) {S : Set Amb} (hS : MeasurableSet S)
    (hinv : HInv H S) :
    ∃ C : ℕ → Set Amb, (∀ n, IsCompact (C n)) ∧ (⋃ n, C n) ⊆ S ∧ μH (S \ ⋃ n, C n) = 0 ∧
      HInv H (⋃ n, C n) := by
  have hK : ∀ n : ℕ, ∃ K ⊆ S, IsCompact K ∧ (μH (S \ K)).toReal < 1 / ((n : ℝ) + 1) :=
    fun n => exists_compact_close hS (by positivity)
  choose K hKS hKc hKm using hK
  refine ⟨fun n => K n + (H : Set Amb), fun n => (hKc n).add hH.isCompact, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, k, hk, h, hh, rfl⟩ := mem_iUnion.1 hx
    exact (hinv k h hh).2 (hKS n hk)
  · apply le_antisymm _ zero_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε by exact_mod_cast hε)
    rw [zero_add]
    calc μH (S \ ⋃ n, K n + (H : Set Amb)) ≤ μH (S \ K n) := measure_mono (sdiff_subset_sdiff_right
          (fun x hx => mem_iUnion.2 ⟨n, x, hx, 0, H.zero_mem, add_zero x⟩))
      _ = ENNReal.ofReal (μH (S \ K n)).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal ((hKm n).le.trans hn.le)
      _ = ε := ENNReal.ofReal_coe_nnreal
  · intro x h hh
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, k, hk, h', hh', he⟩
      refine ⟨n, k, hk, h' - h, H.sub_mem hh' hh, ?_⟩
      simp only at he ⊢
      rw [← add_sub_assoc, he, add_sub_cancel_right]
    · rintro ⟨n, k, hk, h', hh', rfl⟩
      exact ⟨n, k, hk, h' + h, H.add_mem hh' hh, by simp only; rw [add_assoc]⟩

/-- The points whose coset has height `1/2` or `1` in `O_l`. -/
def goodSet (l : Fin 3) : Set Amb := {x | height H hG l x = 2⁻¹ ∨ height H hG l x = 1}

lemma measurableSet_goodSet (l : Fin 3) : MeasurableSet (goodSet hG H l) :=
  (measurable_height hG H l (measurableSet_singleton _)).union
    (measurable_height hG H l (measurableSet_singleton _))

lemma hinv_goodSet (l : Fin 3) : HInv H (goodSet hG H l) := fun x h hh => by
  simp only [goodSet, mem_ofPred_eq, height_add H hG l x hh]

lemma hinv_parts (l : Fin 3) : HInv H (parts hG H l) := fun x h hh => by
  simp only [parts, mem_ofPred_eq, height_add H hG l x hh]

lemma pos_diff_goodSet_null (l : Fin 3) (hhalf : heightDist hG H l {1 / 2}ᶜ = 0) :
    μH ({x | 0 < height H hG l x} \ goodSet hG H l) = 0 := by
  rw [heightDist_apply hG H l (measurableSet_singleton _).compl] at hhalf
  refine measure_mono_null (fun x hx => ?_) hhalf
  obtain ⟨hpos, hng⟩ := hx
  simp only [goodSet, mem_ofPred_eq, not_or] at hpos hng
  have hfin : height H hG l x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (height_le_one H hG l x)
  refine ⟨fun h => hng.1 ?_, hpos, lt_of_le_of_ne (height_le_one H hG l x) hng.2⟩
  have : (height H hG l x).toReal = (2⁻¹ : ENNReal).toReal := by
    rw [show ((1 : ℝ) / 2) = (2⁻¹ : ENNReal).toReal by simp] at h; exact h
  exact (ENNReal.toReal_eq_toReal_iff' hfin (by simp)).1 this

lemma height_half_of_mem {l : Fin 3} {x : Amb} (hx : x ∈ parts hG H l ∩ goodSet hG H l) :
    height H hG l x = 2⁻¹ := by
  rcases hx.2 with h | h
  · exact h
  · exact absurd hx.1.2 (by rw [h]; exact lt_irrefl _)

/-- **Contacts.** -/
theorem contact_null (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) {ρ : ℝ} (hρ : 0 < ρ)
    (hLO : LocalOptimal hG ρ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsmall : (μH (parts hG H i)).toReal < ρ)
    (B : Fin 3 → Set Amb) (hBm : ∀ l, MeasurableSet (B l)) (hBinv : ∀ l, HInv H (B l))
    (hBgood : ∀ l, B l ⊆ goodSet hG H l) (hBfull : ∀ l, μH ({x | 0 < height H hG l x} \ B l) = 0)
    (hBjk : MeasurableSet (B j + B k)) :
    μH ((parts hG H i ∩ B i) \ -(B j + B k)) = 0 := by
  set E := (parts hG H i ∩ B i) \ -(B j + B k)
  have hEm : MeasurableSet E :=
    ((measurableSet_parts hG H i).inter (hBm i)).diff hBjk.neg
  have hEinv : HInv H E := by
    intro x h hh
    have hP := (hinv_parts hG H i) x h hh
    have hB := (hBinv i) x h hh
    have hN : x + h ∈ -(B j + B k) ↔ x ∈ -(B j + B k) := by
      simp only [Set.mem_neg, Set.mem_add]
      constructor
      · rintro ⟨b, hb, c, hc, he⟩
        refine ⟨b + h, (hBinv j b h hh).2 hb, c, hc, ?_⟩
        calc b + h + c = (b + c) + h := by abel
          _ = -(x + h) + h := by rw [he]
          _ = -x := by abel
      · rintro ⟨b, hb, c, hc, he⟩
        refine ⟨b - h, ?_, c, hc, ?_⟩
        · have := (hBinv j (b - h) h hh); rw [sub_add_cancel] at this; exact this.1 hb
        · calc b - h + c = (b + c) - h := by abel
            _ = -x - h := by rw [he]
            _ = -(x + h) := by abel
    simp only [E, Set.mem_sdiff, Set.mem_inter_iff, hP, hB, hN]
  by_contra hpos
  have hEpos : 0 < μH E := pos_iff_ne_zero.2 hpos
  -- the null pieces
  have hOB : ∀ l, μH (hG.Cr.openCore l \ B l) = 0 := fun l =>
    measure_mono_null (fun x (hx : x ∈ hG.Cr.openCore l \ B l) =>
      (⟨height_pos_of_mem hG H hHG hx.1, hx.2⟩ : x ∈ {x | 0 < height H hG l x} \ B l)) (hBfull l)
  have hcore : ∀ l, μH (hG.Cr.core l \ hG.Cr.openCore l) = 0 := measure_core_diff hG
  -- the gain of side `i`
  have hEO : μH (E ∩ hG.Cr.openCore i) = μH E / 2 := by
    rw [measure_inter_openCore hG H hH hHG i hEm hEinv,
      setLIntegral_congr_fun hEm (g := fun _ => 2⁻¹)
        (fun x hx => height_half_of_mem hG H ⟨hx.1.1, hBgood i hx.1.2⟩),
      setLIntegral_const, ENNReal.div_eq_inv_mul]
  classical
  set E' : Fin 3 → Set Amb := fun l => if l = i then (hG.Cr.openCore i ∩ B i) ∪ E
    else hG.Cr.openCore l ∩ B l
  have hEi : E' i = (hG.Cr.openCore i ∩ B i) ∪ E := by simp [E']
  have hEl : ∀ l, l ≠ i → E' l = hG.Cr.openCore l ∩ B l := fun l hl => by simp [E', hl]
  have hcases := fin3_eq hij hik hjk
  have hmeasOB : ∀ l, MeasurableSet (hG.Cr.openCore l ∩ B l) := fun l =>
    (measurableSet_openCore hG l).inter (hBm l)
  have hm : ∀ l, MeasurableSet (E' l) := fun l => by
    by_cases hl : l = i
    · subst hl; rw [hEi]; exact (hmeasOB _).union hEm
    · rw [hEl l hl]; exact hmeasOB l
  -- measures
  have hvOB : ∀ l, μH (hG.Cr.openCore l ∩ B l) = μH (hG.Cr.core l) := fun l => by
    rw [← measure_openCore hG l]
    have := measure_inter_add_sdiff (hG.Cr.openCore l) (hBm l) (μ := μH)
    rw [hOB l, add_zero] at this; exact this
  have hvEi : μH (E' i) = μH (hG.Cr.core i) + μH E / 2 := by
    rw [hEi, ← union_sdiff_self, measure_union disjoint_sdiff_right
      (hEm.diff (hmeasOB i)), hvOB i]
    congr 1
    have h1 : E \ (hG.Cr.openCore i ∩ B i) = E \ hG.Cr.openCore i := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff, not_and]
      exact ⟨fun h => ⟨h.1, fun ho => h.2 ho h.1.1.2⟩, fun h => ⟨h.1, fun ho _ => h.2 ho⟩⟩
    rw [h1]
    have h2 := measure_sdiff_add_inter E (measurableSet_openCore hG i) (μ := μH)
    rw [hEO] at h2
    have hfin : μH E / 2 ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top _ _) (by norm_num)
    have h3 : μH (E \ hG.Cr.openCore i) + μH E / 2 = μH E / 2 + μH E / 2 := by
      rw [h2, ENNReal.add_halves]
    exact (ENNReal.add_left_inj hfin).1 h3
  -- distances
  have hdOB : ∀ l, μH (symmDiff (hG.Cr.openCore l ∩ B l) (hG.Cr.core l)) = 0 := fun l => by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null (hOB l) (hcore l))
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact absurd (openCore_sub_core hG l hx1.1) hx2
    · by_cases ho : x ∈ hG.Cr.openCore l
      · exact Or.inl ⟨ho, fun hb => hx2 ⟨ho, hb⟩⟩
      · exact Or.inr ⟨hx1, ho⟩
  have hd : ∀ l, (μH (symmDiff (E' l) (hG.Cr.core l))).toReal < ρ := fun l => by
    by_cases hl : l = i
    · subst hl
      rw [hEi]
      refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) ?_) hsmall
      calc μH (symmDiff ((hG.Cr.openCore l ∩ B l) ∪ E) (hG.Cr.core l))
          ≤ μH (symmDiff (hG.Cr.openCore l ∩ B l) (hG.Cr.core l) ∪ E) := measure_mono (by
            intro x hx
            rcases hx with ⟨hx1 | hx1, hx2⟩ | ⟨hx1, hx2⟩
            · exact Or.inl (Or.inl ⟨hx1, hx2⟩)
            · exact Or.inr hx1
            · exact Or.inl (Or.inr ⟨hx1, fun h => hx2 (Or.inl h)⟩))
        _ ≤ μH (symmDiff (hG.Cr.openCore l ∩ B l) (hG.Cr.core l)) + μH E := measure_union_le _ _
        _ = μH E := by rw [hdOB l, zero_add]
        _ ≤ μH (parts hG H l) := measure_mono fun x hx => hx.1.1
    · rw [hEl l hl, hdOB l]; simpa using hρ
  -- avoidance
  have hav : AvoidAmb (E' i) (E' j) (E' k) := by
    rw [hEi, hEl j (Ne.symm hij), hEl k (Ne.symm hik)]
    rintro x (hx | hx) y hy z hz hsum
    · exact openCore_avoid hG hij hjk hik hx.1 hy.1 hz.1 hsum
    · apply hx.2
      refine ⟨y, hy.2, z, hz.2, ?_⟩
      simp only
      rw [eq_neg_iff_add_eq_zero, show y + z + x = x + y + z by abel]
      exact hsum
  apply not_bad_of_localOptimal hG hLO hij hik hjk E' hm hav hd
  rw [hvEi, hEl j (Ne.symm hij), hEl k (Ne.symm hik), hvOB j, hvOB k,
    ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.div_ne_top (measure_ne_top _ _) (by norm_num))]
  have hpos' : 0 < (μH E / 2).toReal :=
    ENNReal.toReal_pos (ENNReal.div_pos_iff.2 ⟨hEpos.ne', by norm_num⟩).ne'
      (ENNReal.div_ne_top (measure_ne_top _ _) (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end BridgePlan.Torus

end

/-! ## Part `Torus.TwoH` -/

section

/-!
# Block `Reduce`, 5.5: `2H_n = 0` for large `n` (paper w5, Prop. `prop:2H`)

The sections of a contact point and its two partners are half sets of `H` avoiding zero, so every
`2g` (`g ∈ H`) is a period in measure of the section (`per_two`); full and empty cosets trivially
have this property; integrating (`lintegral_disint`), `2g` is a period in measure of `O_i`, hence
`2g = 0` (`eq_zero_of_period`).
-/

open MeasureTheory Topology Set Filter
open scoped Pointwise

namespace BridgePlan.Torus

open FA

variable {F : FailSeq} (hG : GoodLimit F) (H : AddSubgroup Amb) [CompactSpace H]

local notation "μH" => (hG.L.μ : Measure Amb)

omit [CompactSpace H] in
lemma measurable_coe_comp {f : H → H} (hH : IsClosed (H : Set Amb))
    (hf : Measurable fun x => (f x : Amb)) : Measurable f :=
  (MeasurableEmbedding.subtype_coe hH.measurableSet).measurable_comp_iff.1 hf

instance : (haarH H).IsAddRightInvariant := inferInstance

instance : IsProbabilityMeasure (haarH H) := ⟨haarH_univ H⟩

lemma mH_eq (S : Set Amb) (hS : MeasurableSet S) : mH H S = haarH H (Subtype.val ⁻¹' S) := by
  rw [mH, Measure.map_apply continuous_subtypeVal.measurable hS]

/-- The section of `x` in `O_i`, as a set of `Amb`. -/
def sec (i : Fin 3) (x : Amb) : Set Amb := {h | x + h ∈ hG.Cr.openCore i}

lemma measurableSet_sec (i : Fin 3) (x : Amb) : MeasurableSet (sec hG i x) := measurableSet_shift hG i x

/-- Integrating null section differences gives a period. -/
lemma flip_null_of_sections (hH : IsClosed (H : Set Amb)) (hHG : H ≤ hG.L.G) (i : Fin 3) {h₀ : Amb}
    (hae : ∀ᵐ x ∂μH, mH H (symmDiff {h | h + h₀ ∈ sec hG i x} (sec hG i x)) = 0) :
    μH (flip hG i h₀) = 0 := by
  have hS := measurableSet_flip hG i h₀
  have hdis := lintegral_disint H hG.L hH hHG (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS] at hdis
  rw [hdis]
  suffices h : ∀ᵐ x ∂μH, ∫⁻ h, (flip hG i h₀).indicator 1 (x + h) ∂(mH H) = 0 by
    rw [lintegral_congr_ae h, lintegral_zero]
  filter_upwards [hae] with x hx
  have hin : ∫⁻ h, (flip hG i h₀).indicator 1 (x + h) ∂(mH H) = mH H {h | x + h ∈ flip hG i h₀} := by
    rw [← lintegral_indicator_one (show MeasurableSet {h : Amb | x + h ∈ flip hG i h₀} from
      measurable_const_add x hS)]
    congr 1
  rw [hin]
  refine measure_mono_null (fun h hh => ?_) hx
  simp only [flip, Set.mem_symmDiff, mem_ofPred_eq, sec] at hh ⊢
  rwa [show x + h + h₀ = x + (h + h₀) by abel] at hh

/-- Full and empty cosets: every element of `H` is a period of the section. -/
lemma section_null_of_not_parts {i : Fin 3} {x : Amb} (hx : x ∉ parts hG H i) {h₀ : Amb}
    (hh₀ : h₀ ∈ H) : mH H (symmDiff {h | h + h₀ ∈ sec hG i x} (sec hG i x)) = 0 := by
  have hOx := measurableSet_sec hG i x
  have hm1 : MeasurableSet {h : Amb | h + h₀ ∈ sec hG i x} := measurable_add_const h₀ hOx
  have hshift : mH H {h | h + h₀ ∈ sec hG i x} = mH H (sec hG i x) := mH_translate H _ hOx hh₀
  rcases height_cases hG H hx with h0 | h1
  · have hO0 : mH H (sec hG i x) = 0 := h0
    exact measure_mono_null symmDiff_subset_union (measure_union_null (by rw [hshift, hO0]) hO0)
  · have hO1 : mH H (sec hG i x) = 1 := h1
    have hc1 : mH H (sec hG i x)ᶜ = 0 := (prob_compl_eq_zero_iff hOx).2 hO1
    have hc2 : mH H {h | h + h₀ ∈ sec hG i x}ᶜ = 0 :=
      (prob_compl_eq_zero_iff hm1).2 (by rw [hshift, hO1])
    refine measure_mono_null (fun h hh => ?_) (measure_union_null hc2 hc1)
    rcases hh with ⟨_, hb⟩ | ⟨_, hb⟩
    · exact Or.inr hb
    · exact Or.inl hb

lemma half_of_good {l : Fin 3} {y : Amb} (hy : y ∈ goodSet hG H l) {a : ENNReal}
    (ha : a = 2⁻¹) (hle : a + height H hG l y ≤ 1) : height H hG l y = 2⁻¹ := by
  rcases hy with h | h
  · exact h
  · exfalso; rw [ha, h] at hle
    have : (2⁻¹ : ENNReal) + 1 > 1 := by
      have : (0 : ENNReal) < 2⁻¹ := by simp
      calc (1 : ENNReal) = 0 + 1 := (zero_add 1).symm
        _ < 2⁻¹ + 1 := ENNReal.add_lt_add_right ENNReal.one_ne_top this
    exact absurd hle (not_le.2 this)

lemma pos_of_good {l : Fin 3} {y : Amb} (hy : y ∈ goodSet hG H l) : 0 < height H hG l y := by
  rcases hy with h | h <;> rw [h] <;> simp

/-- **Sections of a contact point are periodic under `2H`.** -/
theorem section_null_of_contact (hH : IsClosed (H : Set Amb)) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) {x y z : Amb} (hx : x ∈ parts hG H i ∩ goodSet hG H i)
    (hy : y ∈ goodSet hG H j) (hz : z ∈ goodSet hG H k) (hsum : x + y + z = 0) {g : Amb}
    (hg : g ∈ H) : mH H (symmDiff {h | h + (g + g) ∈ sec hG i x} (sec hG i x)) = 0 := by
  have hxi : height H hG i x = 2⁻¹ := height_half_of_mem hG H hx
  have hyj : height H hG j y = 2⁻¹ :=
    half_of_good hG H hy hxi (pair_bound H hG hH hij hjk hik hsum (pos_of_good hG H hz))
  have hzk : height H hG k z = 2⁻¹ :=
    half_of_good hG H hz hxi (pair_bound H hG hH hik hjk.symm hij (xa := x) (xb := z) (xc := y)
      (by rw [← hsum]; abel) (by rw [hyj]; simp))
  set U' : Set H := Subtype.val ⁻¹' sec hG i x
  set V' : Set H := Subtype.val ⁻¹' sec hG j y
  set W' : Set H := Subtype.val ⁻¹' sec hG k z
  have hmU : MeasurableSet U' := measurable_subtype_coe (measurableSet_sec hG i x)
  have hmV : MeasurableSet V' := measurable_subtype_coe (measurableSet_sec hG j y)
  have hmW : MeasurableSet W' := measurable_subtype_coe (measurableSet_sec hG k z)
  have hvU : haarH H U' = 1 / 2 := by rw [one_div, ← hxi]; exact (mH_eq H _ (measurableSet_sec hG i x)).symm
  have hvV : haarH H V' = 1 / 2 := by rw [one_div, ← hyj]; exact (mH_eq H _ (measurableSet_sec hG j y)).symm
  have hvW : haarH H W' = 1 / 2 := by rw [one_div, ← hzk]; exact (mH_eq H _ (measurableSet_sec hG k z)).symm
  have hav : ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W', u + v + w ≠ 0 := by
    intro u hu v hv w hw huvw
    apply openCore_avoid hG hij hjk hik hu hv hw
    have : (u : Amb) + v + w = 0 := by
      have := congrArg Subtype.val huvw; simpa using this
    calc x + u + (y + v) + (z + w) = (x + y + z) + ((u : Amb) + v + w) := by abel
      _ = 0 := by rw [hsum, this, add_zero]
  have hper := per_two (m := haarH H) hmU hmV hmW hvU hvV hvW hav ⟨g, hg⟩
  have hm1 : MeasurableSet {h : Amb | h + (g + g) ∈ sec hG i x} :=
    measurable_add_const _ (measurableSet_sec hG i x)
  rw [mH_eq H _ (hm1.symmDiff (measurableSet_sec hG i x)), preimage_symmDiff]
  have e : Subtype.val ⁻¹' {h : Amb | h + (g + g) ∈ sec hG i x} =
      (fun y : H => y + (⟨g, hg⟩ + ⟨g, hg⟩)) ⁻¹' U' := by
    ext h; simp [U']
  rw [e]
  exact measure_symmDiff_eq_zero_iff.2 hper

omit [CompactSpace H] in
/-- **`2H_n = 0` for large `n`** (paper w5, Prop. `prop:2H`). -/
theorem two_Hn (hR : GridRadius hG) : ∃ n, ∀ g ∈ Hn hG n, g + g = 0 := by
  obtain ⟨ρ, hρ, hLO⟩ := localOptimal_of_gridRadius hG hR
  obtain ⟨n, hn⟩ := (partial_small hG (ENNReal.ofReal_pos.2 hρ)).exists
  refine ⟨n, ?_⟩
  set H := Hn hG n
  have hH : IsClosed (H : Set Amb) := isClosed_Hn hG n
  have hHG : H ≤ hG.L.G := Hn_le hG n
  have hsmall : ∀ l, (μH (parts hG H l)).toReal < ρ := fun l => by
    have := hn l
    rw [partialSet_eq] at this
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 this).trans_le
      (ENNReal.toReal_ofReal hρ.le).le
  by_cases htriv : ∀ g ∈ H, g = 0
  · intro g hg; rw [htriv g hg, add_zero]
  push Not at htriv
  obtain ⟨h₀, hh₀, hne⟩ := htriv
  have hhalf := half_heights hG H hH hHG hLO hsmall hh₀ hne
  have hB : ∀ l, ∃ C : ℕ → Set Amb, (∀ m, IsCompact (C m)) ∧ (⋃ m, C m) ⊆ goodSet hG H l ∧
      μH (goodSet hG H l \ ⋃ m, C m) = 0 ∧ HInv H (⋃ m, C m) := fun l =>
    exists_sigma_inv hG H hH (measurableSet_goodSet hG H l) (hinv_goodSet hG H l)
  choose C hCc hCsub hCnull hCinv using hB
  set B : Fin 3 → Set Amb := fun l => ⋃ m, C l m
  have hBm : ∀ l, MeasurableSet (B l) := fun l =>
    MeasurableSet.iUnion fun m => (hCc l m).isClosed.measurableSet
  have hBfull : ∀ l, μH ({x | 0 < height H hG l x} \ B l) = 0 := fun l =>
    measure_mono_null (fun x hx => by
      by_cases hgd : x ∈ goodSet hG H l
      · exact Or.inr ⟨hgd, hx.2⟩
      · exact Or.inl ⟨hx.1, hgd⟩)
      (measure_union_null (pos_diff_goodSet_null hG H l (hhalf l)) (hCnull l))
  have hBjk : MeasurableSet (B 1 + B 2) := by
    simp only [B, Set.iUnion_add, Set.add_iUnion]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      ((hCc 1 b).add (hCc 2 a)).isClosed.measurableSet
  have hcontact := contact_null hG H hH hHG hρ hLO (i := 0) (j := 1) (k := 2) (by decide)
    (by decide) (by decide) (hsmall 0) B hBm hCinv hCsub hBfull hBjk
  intro g hg
  apply eq_zero_of_period hG 0 (hG.L.G.add_mem (hHG hg) (hHG hg))
  apply flip_null_of_sections hG H hH hHG 0
  have h1 : ∀ᵐ x ∂μH, x ∉ (parts hG H 0 ∩ B 0) \ -(B 1 + B 2) :=
    measure_eq_zero_iff_ae_notMem.1 hcontact
  have h2 : ∀ᵐ x ∂μH, x ∉ {x | 0 < height H hG 0 x} \ B 0 :=
    measure_eq_zero_iff_ae_notMem.1 (hBfull 0)
  filter_upwards [h1, h2] with x hx1 hx2
  by_cases hxP : x ∈ parts hG H 0
  · have hxB : x ∈ B 0 := by by_contra hb; exact hx2 ⟨hxP.1, hb⟩
    have hxN : x ∈ -(B 1 + B 2) := by by_contra hneg; exact hx1 ⟨⟨hxP, hxB⟩, hneg⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Set.mem_add.1 (Set.mem_neg.1 hxN)
    exact section_null_of_contact hG H hH (by decide) (by decide) (by decide)
      ⟨hxP, hCsub 0 hxB⟩ (hCsub 1 hy) (hCsub 2 hz) (by rw [add_assoc, hyz, add_neg_cancel]) hg
  · exact section_null_of_not_parts hG H hxP (H.add_mem hg hg)

end BridgePlan.Torus

end
