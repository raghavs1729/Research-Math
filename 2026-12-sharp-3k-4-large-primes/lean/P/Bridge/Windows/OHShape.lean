import P.Bridge.Windows.OHInv

/-!
# w5 Lemma orderholes, third part: the shape at an inversion

`swap` (exchange of `A` and `B` when `L = M`), `end_bands` (the equality case of the tests gives full
bands at both ends), `hole_free` (no holes of `B` over an interval free of `U ∪ V` below the
inversion), and `inv_all`: at an adjacent inverted pair `(v,u)`, `L = M`, `u - v = 1/2 - L`, both sets
miss the band over `(v,u)`, contain the closed end bands of length `u - v`, the adjacent pair is unique,
and both sets contain every closed band below `v` free of `U ∪ V`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋} {A B : Set Amb}
  {L M : ℝ}

namespace OHData

variable (D : OHData hG χ A B L M)
include D

/-- Exchange of the two sets when `L = M`. -/
lemma swap (h : L = M) : OHData hG χ B A M L where
  surj := D.surj
  AG := D.BG
  BG := D.AG
  Acl := D.Bcl
  Bcl := D.Acl
  Areg := D.Breg
  Breg := D.Areg
  Anull := D.Bnull
  Bnull := D.Anull
  Amass := D.Bmass
  Bmass := D.Amass
  Aband := D.Bband
  Bband := D.Aband
  M0 := D.L0
  ML := h.le
  L2 := h ▸ D.L2
  a0 := D.b0
  aL := D.bM
  b0 := D.a0
  bM := D.aL
  sum := by rw [add_comm]; exact D.sum

lemma O_swap : gint hG.L.G B + gint hG.L.G A = gint hG.L.G A + gint hG.L.G B := add_comm _ _

lemma U_swap (h : L = M) : U' hG χ B A L = U' hG χ A B M := by
  ext t; simp only [U', mem_setOf_eq, D.O_swap, h]

lemma V_swap (h : L = M) : V' hG χ B A M L = V' hG χ A B L M := by
  ext t; simp only [V', mem_setOf_eq, D.O_swap, h]

lemma adj_swap (h : L = M) {v u : ℝ} : Adj hG χ B A M L v u ↔ Adj hG χ A B L M v u := by
  unfold Adj; rw [D.U_swap h, D.V_swap h]

/-- **Full end bands** from the equality case of the tests. -/
lemma end_bands (hLM : L = M) {v u : ℝ} (hadj : Adj hG χ A B L M v u)
    {w : Amb} (hwu : theta χ w = u) (ho1 : ovl' hG χ A B w 0 u = 0)
    {w' : Amb} (hwv : theta χ w' = L + v) (ho2 : ovl' hG χ A B w' (L - M + v) L = 0)
    (hBmiss : ∀ y ∈ B, theta χ y ∉ Ioo v u) :
    (∀ x ∈ hG.L.G, theta χ x ∈ Icc 0 (u - v) → x ∈ A) ∧
      (∀ x ∈ hG.L.G, theta χ x ∈ Icc (L - (u - v)) L → x ∈ A) := by
  obtain ⟨hvV, huU, hvu, -⟩ := hadj
  have hv01 := hvV.1
  have hu01 := huU.1
  have hv' : L - M + v = v := by rw [hLM]; ring
  rw [hv'] at ho2
  unfold ovl' at ho1 ho2
  rw [measureReal_eq_zero_iff] at ho1 ho2
  constructor
  · apply closed_band_of_null hG D.surj D.Acl le_rfl (by linarith)
      (by linarith [hu01.2, D.ML, D.L2, hv01.1])
    refine measure_mono_null ?_ ho1
    intro x ⟨hx, hxA⟩
    have hxu : theta χ x ≤ u := by linarith [hx.2, hv01.1]
    refine ⟨⟨⟨hx.1.le, hxu⟩, hxA⟩, fun hB => hBmiss _ hB ?_⟩
    rw [theta_sub χ (by rw [hwu]; exact hxu), hwu]
    constructor <;> linarith [hx.1, hx.2]
  · apply closed_band_of_null hG D.surj D.Acl (by linarith [hu01.2, hLM, hv01.1]) (by linarith)
      (by linarith [D.L2])
    refine measure_mono_null ?_ ho2
    intro x ⟨hx, hxA⟩
    have hxv : v ≤ theta χ x := by linarith [hx.1, hu01.2, hLM]
    have hxL : theta χ x ≤ L + v := by linarith [hx.2, hv01.1]
    refine ⟨⟨⟨hxv, hx.2.le⟩, hxA⟩, fun hB => hBmiss _ hB ?_⟩
    rw [theta_sub χ (by rw [hwv]; exact hxL), hwv]
    constructor <;> linarith [hx.1, hx.2]

/-- **No holes of `B`** over an interval below `v` free of `U ∪ V`. -/
lemma hole_free {a0 aL : Amb} (ha0 : a0 ∈ A) (haL : aL ∈ A) (ha0θ : theta χ a0 = 0)
    (haLθ : theta χ aL = L) {v u : ℝ} (hadj : Adj hG χ A B L M v u)
    (hN : hm hG χ (Bᶜ \ stab hG χ A B L M a0 aL) (Icc v u) =
      hm hG χ (Bᶜ \ stab hG χ A B L M a0 aL) (Icc 0 M))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbv : b ≤ v)
    (hfr : ∀ t ∈ Ioo a b, t ∉ U' hG χ A B M ∧ t ∉ V' hG χ A B L M) :
    ∀ x ∈ hG.L.G, theta χ x ∈ Icc a b → x ∈ B := by
  obtain ⟨hvV, huU, hvu, -⟩ := hadj
  set St := stab hG χ A B L M a0 aL
  set N := Bᶜ \ St
  have hsub : St ⊆ Bᶜ := D.stab_sub ha0 haL
  have hsplit : hm hG χ Bᶜ (Ioo a b) = hm hG χ N (Ioo a b) + hm hG χ St (Ioo a b) := by
    conv_lhs => rw [show Bᶜ = N ∪ St from (diff_union_of_subset hsub).symm]
    exact hm_union_T hG (D.stab_meas a0 aL) disjoint_sdiff_left measurableSet_Ioo
  have hS0 : hm hG χ St (Ioo a b) = 0 := D.hm_stab_zero ha0θ haLθ hfr
  have hNm : MeasurableSet N := D.Bmeas.compl.diff (D.stab_meas a0 aL)
  have hdisj : Disjoint (Ioo a b) (Icc v u) := by
    rw [Set.disjoint_left]; rintro t ht ht'; linarith [ht.2, ht'.1]
  have hU := hm_union hG (χ := χ) hNm measurableSet_Icc hdisj
  have hle : hm hG χ N (Ioo a b ∪ Icc v u) ≤ hm hG χ N (Icc 0 M) :=
    hm_mono hG le_rfl (union_subset (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hvV.1.2]⟩)
      (Icc_subset_Icc hvV.1.1 huU.1.2))
  have hn := hm_nonneg hG (χ := χ) N (Ioo a b)
  have h0 : hm hG χ Bᶜ (Ioo a b) = 0 := by linarith
  apply closed_band_of_null hG D.surj D.Bcl ha hab (by linarith [hvV.1.2, D.ML, D.L2])
  unfold hm at h0
  rw [measureReal_eq_zero_iff] at h0
  rwa [diff_eq]

/-- **Everything at an adjacent inverted pair.** -/
theorem inv_all {v u : ℝ} (hadj : Adj hG χ A B L M v u) :
    L = M ∧ u - v = 1 / 2 - L ∧
      (∀ x ∈ A ∪ B, theta χ x ∉ Ioo v u) ∧
      (∀ x ∈ hG.L.G, theta χ x ∈ Icc 0 (u - v) ∪ Icc (L - (u - v)) L → x ∈ A ∧ x ∈ B) ∧
      (∀ v' u', Adj hG χ A B L M v' u' → v' = v ∧ u' = u) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ v →
        (∀ t ∈ Ioo a b, t ∉ U' hG χ A B M ∧ t ∉ V' hG χ A B L M) →
        ∀ x ∈ hG.L.G, theta χ x ∈ Icc a b → x ∈ A ∧ x ∈ B) := by
  obtain ⟨a0, ha0, ha0θ⟩ := D.a0
  obtain ⟨aL, haL, haLθ⟩ := D.aL
  obtain ⟨b0, hb0, hb0θ⟩ := D.b0
  obtain ⟨bM, hbM, hbMθ⟩ := D.bM
  have hadj0 := hadj
  obtain ⟨⟨hv01, w', hw', hwO', hwv⟩, ⟨hu01, w, hw, hwO, hwu⟩, hvu, hfree⟩ := hadj0
  obtain ⟨hLM, o1, o2, hAvu, hNvu, hNtot⟩ :=
    D.inv_linear ha0 haL ha0θ haLθ hadj hw hwO hwu hw' hwO' hwv
  have D' := D.swap hLM
  have hadj' : Adj hG χ B A M L v u := (D.adj_swap hLM).2 hadj
  have hwO2 : w ∉ gint hG.L.G B + gint hG.L.G A := by rw [D.O_swap]; exact hwO
  have hwO2' : w' ∉ gint hG.L.G B + gint hG.L.G A := by rw [D.O_swap]; exact hwO'
  obtain ⟨-, o1', o2', hBvu, hN'vu, hN'tot⟩ :=
    D'.inv_linear hb0 hbM hb0θ (by rw [hbMθ]) hadj' hw hwO2 hwu hw' hwO2'
      (by rw [hwv, hLM])
  have hfree' : ∀ t ∈ Ioo v u, t ∉ U' hG χ B A L ∧ t ∉ V' hG χ B A M L := by
    rw [D.U_swap hLM, D.V_swap hLM]; exact hfree
  -- `u - v = 1/2 - L`
  have hs : u - v = 1 / 2 - L := by
    have hS0 : hm hG χ (stab hG χ B A M L b0 bM) (Icc v u) = 0 := by
      rw [← hm_Ioo_eq_Icc hG D.surj _ (D'.stab_meas b0 bM) hvu]
      exact D'.hm_stab_zero hb0θ (by rw [hbMθ]) hfree'
    have hsplit : hm hG χ Aᶜ (Icc v u) = hm hG χ (Aᶜ \ stab hG χ B A M L b0 bM) (Icc v u) +
        hm hG χ (stab hG χ B A M L b0 bM) (Icc v u) := by
      conv_lhs => rw [show Aᶜ = (Aᶜ \ stab hG χ B A M L b0 bM) ∪ stab hG χ B A M L b0 bM from
        (diff_union_of_subset (D'.stab_sub hb0 hbM)).symm]
      exact hm_union_T hG (D'.stab_meas b0 bM) disjoint_sdiff_left measurableSet_Icc
    linarith
  have hu1 : u < 1 := by linarith [hu01.2, D.ML, D.L2]
  -- both sets miss `(v,u)`
  have hAmiss : ∀ x ∈ A, theta χ x ∉ Ioo v u :=
    miss_band_of_null hG D.Areg hv01.1 hu1.le
      (null_of_full_holes hG D.surj D.Ameas hv01.1 hvu.le hu1 hAvu)
  have hBmiss : ∀ x ∈ B, theta χ x ∉ Ioo v u :=
    miss_band_of_null hG D.Breg hv01.1 hu1.le
      (null_of_full_holes hG D.surj D.Bmeas hv01.1 hvu.le hu1 hBvu)
  have eA := D.end_bands hLM hadj hwu o1 hwv o2 hBmiss
  have eB := D'.end_bands hLM.symm hadj' hwu o1' (by rw [hwv, hLM]) o2' hAmiss
  refine ⟨hLM, hs, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact hAmiss x hx
    · exact hBmiss x hx
  · rintro x hx (h | h)
    · exact ⟨eA.1 x hx h, eB.1 x hx h⟩
    · exact ⟨eA.2 x hx h, eB.2 x hx (by rw [← hLM]; exact h)⟩
  · -- uniqueness of the adjacent pair
    intro v' u' hadj2
    have hadj2' := hadj2
    obtain ⟨⟨hv01', z', hz', hzO', hzv⟩, ⟨hu01', z, hz, hzO, hzu⟩, hvu', -⟩ := hadj2'
    obtain ⟨-, -, -, -, hNvu2, -⟩ :=
      D.inv_linear ha0 haL ha0θ haLθ hadj2 hz hzO hzu hz' hzO' hzv
    set N := Bᶜ \ stab hG χ A B L M a0 aL
    have hNm : MeasurableSet N := D.Bmeas.compl.diff (D.stab_meas a0 aL)
    rcases D.adj_sep hadj hadj2 with h | h | h
    · exact h
    · exfalso
      have hd : Disjoint (Icc v u) (Ioc v' u') := by
        rw [Set.disjoint_left]; rintro t ht ht'; linarith [ht.2, ht'.1]
      have e := hm_union hG (χ := χ) hNm measurableSet_Ioc hd
      rw [hm_Ioc_eq_Icc hG D.surj N hNm hvu'.le] at e
      have hle : hm hG χ N (Icc v u ∪ Ioc v' u') ≤ hm hG χ N (Icc 0 M) :=
        hm_mono hG le_rfl (union_subset (Icc_subset_Icc hv01.1 hu01.2)
          (fun t ht => ⟨by linarith [ht.1, hv01'.1], by linarith [ht.2, hu01'.2]⟩))
      linarith [D.L2]
    · exfalso
      have hd : Disjoint (Icc v' u') (Ioc v u) := by
        rw [Set.disjoint_left]; rintro t ht ht'; linarith [ht.2, ht'.1]
      have e := hm_union hG (χ := χ) hNm measurableSet_Ioc hd
      rw [hm_Ioc_eq_Icc hG D.surj N hNm hvu.le] at e
      have hle : hm hG χ N (Icc v' u' ∪ Ioc v u) ≤ hm hG χ N (Icc 0 M) :=
        hm_mono hG le_rfl (union_subset (Icc_subset_Icc hv01'.1 hu01'.2)
          (fun t ht => ⟨by linarith [ht.1, hv01.1], by linarith [ht.2, hu01.2]⟩))
      linarith [D.L2]
  · intro a b ha hab hbv hfr x hx hxt
    have hfr' : ∀ t ∈ Ioo a b, t ∉ U' hG χ B A L ∧ t ∉ V' hG χ B A M L := by
      rw [D.U_swap hLM, D.V_swap hLM]; exact hfr
    refine ⟨D'.hole_free hb0 hbM hb0θ (by rw [hbMθ]) hadj' (by rw [hN'vu, hN'tot]) ha hab hbv hfr' x hx hxt,
      D.hole_free ha0 haL ha0θ haLθ hadj (by rw [hNvu, hNtot]) ha hab hbv hfr x hx hxt⟩

end OHData

end BridgePlan.Windows
