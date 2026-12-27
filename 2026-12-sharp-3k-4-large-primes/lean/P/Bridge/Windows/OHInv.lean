import P.Bridge.Windows.OHBasic

/-!
# w5 Lemma orderholes, second part: inversions

Generic band facts (`closed_band_of_null`, `miss_band_of_null`, `band_add`); the *stable holes*
`stab` of `B` (translates by `-a₀`, `-a_L` of the points of `G ∖ (A+B)` over `U` and over `L + V`), of
mass `≥ L + M - 3/4`, lying over `U ∪ V`; *adjacent* inverted pairs `(v,u)` (`v ∈ V`, `u ∈ U`,
`v < u`, nothing of `U ∪ V` strictly between); and the linear count `inv_linear` (w5 (oh1) and its
equality case): `L = M`, both tests exact, `A` has holes on all of `[v,u]`, and all non-stable holes of
`B` lie over `[v,u]`, of mass `1/2 - L`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq}

/-! ### Generic band facts -/

section Generic

variable (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}
  (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)

lemma theta_preimage_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    theta χ ⁻¹' Ioo a b = χ ⁻¹' (((↑) : ℝ → 𝕋) '' Ioo a b) := by
  rw [show theta χ ⁻¹' Ioo a b = χ ⁻¹' (lift ⁻¹' Ioo a b) from rfl,
    lift_preimage (fun t (ht : t ∈ Ioo a b) => ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩)]

include hsurj in
/-- A closed set containing almost all of an open band of phases contains the closed band. -/
lemma closed_band_of_null {P : Set Amb} (hP : IsClosed P) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (h : (hG.L.μ : Measure Amb) (theta χ ⁻¹' Ioo a b \ P) = 0) :
    ∀ x ∈ hG.L.G, theta χ x ∈ Icc a b → x ∈ P := by
  intro x hx hxt
  have hJ : IsOpen (((↑) : ℝ → 𝕋) '' Ioo a b) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  rw [theta_preimage_Ioo ha hb] at h
  refine band_subset_of_ae hG χ hsurj hP hJ h ⟨hx, ?_⟩
  have h1 := closure_image_Ioo (s := a) (g := b - a) (by linarith)
  rw [show a + (b - a) = b by ring] at h1
  apply h1
  refine ⟨theta χ x, ⟨hxt.1, by linarith [hxt.2]⟩, ?_⟩
  exact (chi_eq_theta χ x).symm

/-- A set that is the closure of its relative interior and is null over an open band of phases
misses the band. -/
lemma miss_band_of_null {P : Set Amb} (hPcl : P ⊆ closure (gint hG.L.G P)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (h : (hG.L.μ : Measure Amb) (theta χ ⁻¹' Ioo a b ∩ P) = 0) :
    ∀ x ∈ P, theta χ x ∉ Ioo a b := by
  intro x hxP hxt
  have hW : IsOpen (theta χ ⁻¹' Ioo a b) := isOpen_theta_preimage χ
    (fun t ht => ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩) isOpen_Ioo
  obtain ⟨y, hyW, hyP⟩ := mem_closure_iff.1 (hPcl hxP) _ hW hxt
  obtain ⟨W', hW', hW'e⟩ := gint_eq (hG.L.G : Set Amb) P
  have hy' : y ∈ (hG.L.G : Set Amb) ∩ W' := hW'e ▸ hyP
  have hpos := measure_open_pos hG (hW'.inter hW) ⟨y, ⟨hy'.2, hyW⟩, hy'.1⟩
  have hle : (hG.L.μ : Measure Amb) (W' ∩ theta χ ⁻¹' Ioo a b) ≤
      (hG.L.μ : Measure Amb) (theta χ ⁻¹' Ioo a b ∩ P) := by
    rw [← measure_inter_G hG]
    apply measure_mono
    rintro z ⟨⟨hzW', hzW⟩, hzG⟩
    have : z ∈ gint (hG.L.G : Set Amb) P := by rw [hW'e]; exact ⟨hzG, hzW'⟩
    exact ⟨hzW, gint_subset this⟩
  rw [h] at hle
  exact absurd (le_antisymm hle bot_le) hpos.ne'

include hsurj in
/-- Sums of open bands. -/
lemma band_add {P Q : Set Amb} {a b a' b' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hab : a < b)
    (hab' : a' < b') (hbb : b + b' ≤ 1)
    (hP : ∀ x ∈ hG.L.G, theta χ x ∈ Ioo a b → x ∈ P)
    (hQ : ∀ x ∈ hG.L.G, theta χ x ∈ Ioo a' b' → x ∈ Q) :
    ∀ z ∈ hG.L.G, theta χ z ∈ Ioo (a + a') (b + b') → z ∈ P + Q := by
  intro z hz hzt
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = theta χ z := ⟨_, rfl⟩
  rw [← hφ] at hzt
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (max a (φ - b') + min b (φ - a')) / 2 := ⟨_, rfl⟩
  have h1 : max a (φ - b') < min b (φ - a') := by
    apply max_lt <;> apply lt_min <;> linarith [hzt.1, hzt.2]
  have hψ1 : a < ψ := by have := le_max_left a (φ - b'); linarith
  have hψ2 : ψ < b := by have := min_le_left b (φ - a'); linarith
  have hψ3 : φ - b' < ψ := by have := le_max_right a (φ - b'); linarith
  have hψ4 : ψ < φ - a' := by have := min_le_right b (φ - a'); linarith
  obtain ⟨x, hx, hxt⟩ := hsurj ((ψ : ℝ) : 𝕋)
  have hxθ : theta χ x = ψ := theta_eq_of_chi χ (by linarith) (by linarith) hxt
  have hzx : theta χ (z - x) = φ - ψ := by rw [theta_sub χ (by rw [hxθ, ← hφ]; linarith), hxθ, hφ]
  refine ⟨x, hP x hx (by rw [hxθ]; exact ⟨hψ1, hψ2⟩), z - x,
    hQ (z - x) (hG.L.G.sub_mem hz hx) (by rw [hzx]; constructor <;> linarith), by abel⟩

include hsurj in
/-- Full holes over `[a,b]` make the set null over `(a,b)`. -/
lemma null_of_full_holes {P : Set Amb} (hPm : MeasurableSet P) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < 1) (h : hm hG χ Pᶜ (Icc a b) = b - a) :
    (hG.L.μ : Measure Amb) (theta χ ⁻¹' Ioo a b ∩ P) = 0 := by
  have h1 := measureReal_theta_Icc hG hsurj ha hb
  rw [max_eq_left (by linarith)] at h1
  have h2 := measureReal_inter_add_diff (μ := (hG.L.μ : Measure Amb)) (s := theta χ ⁻¹' Icc a b) hPm
  have h3 : Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' Icc a b ∩ P) = 0 := by
    unfold hm at h; rw [← diff_eq] at h; linarith
  rw [measureReal_eq_zero_iff] at h3
  exact measure_mono_null (inter_subset_inter_left _ (preimage_mono Ioo_subset_Icc_self)) h3

end Generic

/-! ### Stable holes and adjacent inverted pairs -/

/-- The stable holes of `B` (w5): translates by `-a₀`, `-a_L` of the points of `G ∖ (A + B)` over
`[0,M]`, resp. over `[L, L+M]`. -/
noncomputable def stab (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (A B : Set Amb) (L M : ℝ)
    (a0 aL : Amb) : Set Amb :=
  (fun y => y + a0) ⁻¹' ((hG.L.G : Set Amb) ∩ (A + B)ᶜ ∩ theta χ ⁻¹' Icc 0 M) ∪
  (fun y => y + aL) ⁻¹' ((hG.L.G : Set Amb) ∩ (A + B)ᶜ ∩ theta χ ⁻¹' Icc L (L + M))

/-- An adjacent inverted pair. -/
def Adj (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (A B : Set Amb) (L M v u : ℝ) :
    Prop :=
  v ∈ OHData.V' hG χ A B L M ∧ u ∈ OHData.U' hG χ A B M ∧ v < u ∧
    ∀ t ∈ Ioo v u, t ∉ OHData.U' hG χ A B M ∧ t ∉ OHData.V' hG χ A B L M

variable {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋} {A B : Set Amb} {L M : ℝ}

namespace OHData

variable (D : OHData hG χ A B L M)
include D

lemma Smeas : MeasurableSet (A + B) := (D.Acl.isCompact.add D.Bcl.isCompact).isClosed.measurableSet

lemma O_sub_S : gint hG.L.G A + gint hG.L.G B ⊆ A + B := add_subset_add gint_subset gint_subset

lemma S_band : ∀ z ∈ A + B, theta χ z ∈ Icc 0 (L + M) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h1 := D.Aband a ha; have h2 := D.Bband b hb
  rw [theta_add χ (by linarith [h1.2, h2.2, D.LM1])]
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

lemma stab_meas (a0 aL : Amb) : MeasurableSet (stab hG χ A B L M a0 aL) := by
  have hm1 : ∀ c d : ℝ, MeasurableSet ((hG.L.G : Set Amb) ∩ (A + B)ᶜ ∩ theta χ ⁻¹' Icc c d) :=
    fun c d => (hG.L.closed.measurableSet.inter D.Smeas.compl).inter
      (measurable_theta χ measurableSet_Icc)
  exact ((hm1 0 M).preimage (measurable_add_const a0)).union
    ((hm1 L (L + M)).preimage (measurable_add_const aL))

lemma stab_sub {a0 aL : Amb} (ha0 : a0 ∈ A) (haL : aL ∈ A) : stab hG χ A B L M a0 aL ⊆ Bᶜ := by
  rintro y (⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩) hyB
  · exact h ⟨a0, ha0, y, hyB, by abel⟩
  · exact h ⟨aL, haL, y, hyB, by abel⟩

lemma stab_phase {a0 aL : Amb} (ha0 : theta χ a0 = 0) (haL : theta χ aL = L) :
    ∀ y ∈ stab hG χ A B L M a0 aL,
      theta χ y ∈ OHData.U' hG χ A B M ∨ theta χ y ∈ OHData.V' hG χ A B L M := by
  rintro y (⟨⟨hG', hS⟩, ht⟩ | ⟨⟨hG', hS⟩, ht⟩)
  · have e : theta χ (y + a0) = theta χ y := by
      rw [theta_add χ (by rw [ha0]; linarith [theta_lt_one χ y]), ha0, add_zero]
    left
    refine ⟨e ▸ ht, y + a0, hG', fun h => hS (D.O_sub_S h), e⟩
  · have e : theta χ y = theta χ (y + aL) - L := by
      have := theta_sub χ (x := y + aL) (y := aL) (by rw [haL]; exact ht.1)
      rw [add_sub_cancel_right, haL] at this; exact this
    right
    refine ⟨⟨by rw [e]; linarith [ht.1], by rw [e]; linarith [ht.2]⟩, y + aL, hG',
      fun h => hS (D.O_sub_S h), by rw [e]; ring⟩

lemma stab_band {a0 aL : Amb} (ha0 : theta χ a0 = 0) (haL : theta χ aL = L) :
    stab hG χ A B L M a0 aL ⊆ theta χ ⁻¹' Icc 0 M := by
  intro y hy
  rcases D.stab_phase ha0 haL y hy with h | h
  · exact h.1
  · exact h.1

/-- **Mass of the stable holes**: at least `L + M - μ (A + B)`. -/
lemma stab_mass_aux {a0 aL : Amb} (ha0G : a0 ∈ hG.L.G) (haLG : aL ∈ hG.L.G) (ha0 : theta χ a0 = 0)
    (haL : theta χ aL = L) :
    L + M - Measure.real (hG.L.μ : Measure Amb) (A + B) ≤
      Measure.real (hG.L.μ : Measure Amb) (stab hG χ A B L M a0 aL) := by
  set μ' := (hG.L.μ : Measure Amb)
  set P₁ := (hG.L.G : Set Amb) ∩ (A + B)ᶜ ∩ theta χ ⁻¹' Icc 0 M
  set P₂ := (hG.L.G : Set Amb) ∩ (A + B)ᶜ ∩ theta χ ⁻¹' Icc L (L + M)
  have hm1 : ∀ c d : ℝ, MeasurableSet ((hG.L.G : Set Amb) ∩ (A + B)ᶜ ∩ theta χ ⁻¹' Icc c d) :=
    fun c d => (hG.L.closed.measurableSet.inter D.Smeas.compl).inter
      (measurable_theta χ measurableSet_Icc)
  -- disjointness of the two pieces (phases in `U` and in `V`)
  have hdisj : Disjoint ((fun y => y + a0) ⁻¹' P₁) ((fun y => y + aL) ⁻¹' P₂) := by
    rw [Set.disjoint_left]
    intro y h1 h2
    have p1 := D.stab_phase ha0 haL y (Or.inl h1)
    have p2 := D.stab_phase ha0 haL y (Or.inr h2)
    rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
    · -- both in `U`: the second gives `V` as well
      have e : theta χ y = theta χ (y + aL) - L := by
        have := theta_sub χ (x := y + aL) (y := aL) (by rw [haL]; exact h2.2.1)
        rw [add_sub_cancel_right, haL] at this; exact this
      refine D.U_disj_V p1 ⟨⟨by rw [e]; linarith [h2.2.1], by rw [e]; linarith [h2.2.2]⟩,
        y + aL, h2.1.1, fun h => h2.1.2 (D.O_sub_S h), by rw [e]; ring⟩
    · exact D.U_disj_V p1 p2
    · have e : theta χ (y + a0) = theta χ y := by
        rw [theta_add χ (by rw [ha0]; linarith [theta_lt_one χ y]), ha0, add_zero]
      exact D.U_disj_V ⟨e ▸ h1.2, y + a0, h1.1.1, fun h => h1.1.2 (D.O_sub_S h), e⟩ p1
    · have e : theta χ (y + a0) = theta χ y := by
        rw [theta_add χ (by rw [ha0]; linarith [theta_lt_one χ y]), ha0, add_zero]
      exact D.U_disj_V ⟨e ▸ h1.2, y + a0, h1.1.1, fun h => h1.1.2 (D.O_sub_S h), e⟩ p2
  have e1 : μ'.real ((fun y => y + a0) ⁻¹' P₁) = μ'.real P₁ := by
    simp only [measureReal_def, measure_preimage_add hG (hm1 0 M) ha0G, μ', P₁]
  have e2 : μ'.real ((fun y => y + aL) ⁻¹' P₂) = μ'.real P₂ := by
    simp only [measureReal_def, measure_preimage_add hG (hm1 L (L + M)) haLG, μ', P₂]
  have hu : μ'.real (stab hG χ A B L M a0 aL) = μ'.real P₁ + μ'.real P₂ := by
    rw [stab, measureReal_union hdisj ((hm1 L (L + M)).preimage (measurable_add_const aL)), e1, e2]
  -- the complement of `A + B` over `[0, L+M]` lies over `[0,M] ∪ [L, L+M]` (up to `Gᶜ`)
  have hcov : theta χ ⁻¹' Icc 0 (L + M) \ (A + B) ⊆ P₁ ∪ P₂ ∪ (hG.L.G : Set Amb)ᶜ := by
    intro z ⟨hz, hzS⟩
    by_cases hzG : z ∈ hG.L.G
    · by_cases h1 : theta χ z ≤ M
      · left; left; exact ⟨⟨hzG, hzS⟩, hz.1, h1⟩
      · by_cases h2 : L ≤ theta χ z
        · left; right; exact ⟨⟨hzG, hzS⟩, h2, hz.2⟩
        · exact absurd ⟨z, hzG, fun h => hzS (D.O_sub_S h), rfl⟩
            (D.not_miss_mid ⟨not_le.1 h1, not_le.1 h2⟩)
    · right; exact hzG
  have hS := measureReal_sdiff (μ := μ') (s₁ := theta χ ⁻¹' Icc 0 (L + M)) (s₂ := A + B)
    (fun z hz => D.S_band z hz) D.Smeas
  rw [measureReal_theta_Icc hG D.surj le_rfl D.LM1, sub_zero,
    max_eq_left (by linarith [D.L0, D.M0])] at hS
  have hle : μ'.real (theta χ ⁻¹' Icc 0 (L + M) \ (A + B)) ≤ μ'.real P₁ + μ'.real P₂ := by
    calc _ ≤ μ'.real (P₁ ∪ P₂ ∪ (hG.L.G : Set Amb)ᶜ) := measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ μ'.real (P₁ ∪ P₂) + μ'.real (hG.L.G : Set Amb)ᶜ := measureReal_union_le _ _
      _ ≤ μ'.real P₁ + μ'.real P₂ + 0 := by
          gcongr
          · exact measureReal_union_le _ _
          · rw [measureReal_def, measure_G_compl hG]; simp
      _ = _ := add_zero _
  linarith

/-- **Mass of the stable holes**: at least `L + M - 3/4`. -/
lemma stab_mass {a0 aL : Amb} (ha0G : a0 ∈ hG.L.G) (haLG : aL ∈ hG.L.G) (ha0 : theta χ a0 = 0)
    (haL : theta χ aL = L) :
    L + M - 3 / 4 ≤ Measure.real (hG.L.μ : Measure Amb) (stab hG χ A B L M a0 aL) := by
  linarith [D.stab_mass_aux ha0G haLG ha0 haL, D.sum]

lemma hm_stab_total {a0 aL : Amb} (ha0 : theta χ a0 = 0) (haL : theta χ aL = L) :
    hm hG χ (stab hG χ A B L M a0 aL) (Icc 0 M) =
      Measure.real (hG.L.μ : Measure Amb) (stab hG χ A B L M a0 aL) := by
  unfold hm; rw [inter_eq_right.2 (D.stab_band ha0 haL)]

lemma hm_stab_zero {a0 aL : Amb} (ha0 : theta χ a0 = 0) (haL : theta χ aL = L) {E : Set ℝ}
    (hE : ∀ t ∈ E, t ∉ OHData.U' hG χ A B M ∧ t ∉ OHData.V' hG χ A B L M) :
    hm hG χ (stab hG χ A B L M a0 aL) E = 0 := by
  unfold hm
  rw [show theta χ ⁻¹' E ∩ stab hG χ A B L M a0 aL = ∅ from ?_]
  · simp
  · ext y; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    intro hyE hy
    rcases D.stab_phase ha0 haL y hy with h | h
    · exact (hE _ hyE).1 h
    · exact (hE _ hyE).2 h

/-- From any inverted pair, an adjacent one inside it. -/
lemma adj_of_inv {v₀ u₀ : ℝ} (hv₀ : v₀ ∈ OHData.V' hG χ A B L M) (hu₀ : u₀ ∈ OHData.U' hG χ A B M)
    (hlt : v₀ < u₀) : ∃ v u, Adj hG χ A B L M v u ∧ v₀ ≤ v ∧ u ≤ u₀ := by
  set u := sInf (OHData.U' hG χ A B M ∩ Icc v₀ u₀)
  have hUc : IsCompact (OHData.U' hG χ A B M ∩ Icc v₀ u₀) := D.isCompact_U.inter_right isClosed_Icc
  have hu : u ∈ OHData.U' hG χ A B M ∩ Icc v₀ u₀ := hUc.sInf_mem ⟨u₀, hu₀, hlt.le, le_rfl⟩
  have hvu : v₀ < u := lt_of_le_of_ne hu.2.1 fun h => D.U_disj_V hu.1 (h ▸ hv₀)
  set v := sSup (OHData.V' hG χ A B L M ∩ Icc v₀ u)
  have hVc : IsCompact (OHData.V' hG χ A B L M ∩ Icc v₀ u) := D.isCompact_V.inter_right isClosed_Icc
  have hv : v ∈ OHData.V' hG χ A B L M ∩ Icc v₀ u := hVc.sSup_mem ⟨v₀, hv₀, le_rfl, hvu.le⟩
  have hvu' : v < u := lt_of_le_of_ne hv.2.2 fun h => D.U_disj_V hu.1 (h ▸ hv.1)
  refine ⟨v, u, ⟨hv.1, hu.1, hvu', fun t ht => ⟨fun htU => ?_, fun htV => ?_⟩⟩, hv.2.1, hu.2.2⟩
  · have := csInf_le hUc.bddBelow ⟨htU, by linarith [ht.1, hv.2.1], by linarith [ht.2, hu.2.2]⟩
    linarith [ht.2]
  · have := le_csSup hVc.bddAbove ⟨htV, by linarith [ht.1, hv.2.1], ht.2.le⟩
    linarith [ht.1]

/-- Two adjacent pairs are equal or their closed intervals meet in at most an end point. -/
lemma adj_sep {v u v' u' : ℝ} (h : Adj hG χ A B L M v u) (h' : Adj hG χ A B L M v' u') :
    (v' = v ∧ u' = u) ∨ u ≤ v' ∨ u' ≤ v := by
  obtain ⟨hv, hu, hvu, hfree⟩ := h
  obtain ⟨hv', hu', hvu', hfree'⟩ := h'
  by_contra hc
  push_neg at hc
  obtain ⟨hne, h1, h2⟩ := hc
  have hvv : v' = v := by
    rcases lt_trichotomy v v' with h | h | h
    · exact absurd hv' (hfree v' ⟨h, h1⟩).2
    · exact h.symm
    · exact absurd hv (hfree' v ⟨h, h2⟩).2
  have huu : u' = u := by
    rcases lt_trichotomy u u' with h | h | h
    · exact absurd hu (hfree' u ⟨by rw [hvv]; exact hvu, h⟩).1
    · exact h.symm
    · exact absurd hu' (hfree u' ⟨by rw [← hvv]; exact hvu', h⟩).1
  exact hne hvv huu

/-- **The linear count at an adjacent inverted pair** (w5 (oh1) with its equality case). -/
theorem inv_linear {a0 aL : Amb} (ha0 : a0 ∈ A) (haL : aL ∈ A) (ha0θ : theta χ a0 = 0)
    (haLθ : theta χ aL = L) {v u : ℝ} (hadj : Adj hG χ A B L M v u)
    {w : Amb} (hw : w ∈ hG.L.G) (hwO : w ∉ gint hG.L.G A + gint hG.L.G B) (hwu : theta χ w = u)
    {w' : Amb} (hw' : w' ∈ hG.L.G) (hwO' : w' ∉ gint hG.L.G A + gint hG.L.G B)
    (hwv : theta χ w' = L + v) :
    L = M ∧ ovl' hG χ A B w 0 u = 0 ∧ ovl' hG χ A B w' (L - M + v) L = 0 ∧
      hm hG χ Aᶜ (Icc v u) = u - v ∧
      hm hG χ (Bᶜ \ stab hG χ A B L M a0 aL) (Icc v u) = 1 / 2 - L ∧
      hm hG χ (Bᶜ \ stab hG χ A B L M a0 aL) (Icc 0 M) = 1 / 2 - L := by
  obtain ⟨hvV, huU, hvu, hfree⟩ := hadj
  have hv01 := hvV.1
  have hu01 := huU.1
  set St := stab hG χ A B L M a0 aL
  set N := Bᶜ \ St
  have hsub : St ⊆ Bᶜ := D.stab_sub ha0 haL
  have hBsplit : ∀ E : Set ℝ, MeasurableSet E → hm hG χ Bᶜ E = hm hG χ N E + hm hG χ St E := by
    intro E hE
    conv_lhs => rw [show Bᶜ = N ∪ St from (diff_union_of_subset hsub).symm]
    exact hm_union_T hG (D.stab_meas a0 aL) disjoint_sdiff_left hE
  have e1 := D.test_U hw hwO hwu
  have e2 := D.test_V hw' hwO' hv01 hwv
  have o1 := D.ovl_nonneg w 0 u
  have o2 := D.ovl_nonneg w' (L - M + v) L
  have hS0 : hm hG χ St (Icc v u) = 0 := by
    rw [← hm_Ioo_eq_Icc hG D.surj St (D.stab_meas a0 aL) hvu]
    exact D.hm_stab_zero ha0θ haLθ hfree
  have hStot := D.hm_stab_total ha0θ haLθ
  have hSm := D.stab_mass (D.AG ha0) (D.AG haL) ha0θ haLθ
  have hNle : hm hG χ N (Icc v u) ≤ hm hG χ N (Icc 0 M) :=
    hm_mono hG le_rfl (Icc_subset_Icc hv01.1 hu01.2)
  have b1 := hBsplit _ (measurableSet_Icc (a := v) (b := u))
  have b2 := hBsplit _ (measurableSet_Icc (a := (0:ℝ)) (b := M))
  have sB1 : hm hG χ Bᶜ (Icc 0 M) = hm hG χ Bᶜ (Icc 0 u) + hm hG χ Bᶜ (Icc u M) :=
    hm_Icc_split hG D.surj Bᶜ D.Bmeas.compl hu01.1 hu01.2
  have sB2 : hm hG χ Bᶜ (Icc v M) = hm hG χ Bᶜ (Icc v u) + hm hG χ Bᶜ (Icc u M) :=
    hm_Icc_split hG D.surj Bᶜ D.Bmeas.compl hvu.le hu01.2
  have hAt := D.hA_total
  have hBt := D.hB_total
  have nS := hm_nonneg hG (χ := χ) St (Icc 0 M)
  by_cases hcase : u ≤ L - M + v
  · exfalso
    have sA1 : hm hG χ Aᶜ (Icc 0 L) = hm hG χ Aᶜ (Icc 0 u) + hm hG χ Aᶜ (Icc u L) :=
      hm_Icc_split hG D.surj Aᶜ D.Ameas.compl hu01.1 (by linarith [hu01.2, D.ML])
    have sA2 : hm hG χ Aᶜ (Icc u L) = hm hG χ Aᶜ (Icc u (L - M + v)) +
        hm hG χ Aᶜ (Icc (L - M + v) L) :=
      hm_Icc_split hG D.surj Aᶜ D.Ameas.compl hcase (by linarith [hv01.2])
    have n1 := hm_nonneg hG (χ := χ) Aᶜ (Icc u (L - M + v))
    unfold ovl' at o1 o2 e1 e2
    linarith
  · push_neg at hcase
    have sA1 : hm hG χ Aᶜ (Icc 0 L) = hm hG χ Aᶜ (Icc 0 (L - M + v)) +
        hm hG χ Aᶜ (Icc (L - M + v) L) :=
      hm_Icc_split hG D.surj Aᶜ D.Ameas.compl (by linarith [hv01.1, D.ML]) (by linarith [hv01.2])
    have sA2 : hm hG χ Aᶜ (Icc 0 u) = hm hG χ Aᶜ (Icc 0 (L - M + v)) +
        hm hG χ Aᶜ (Icc (L - M + v) u) :=
      hm_Icc_split hG D.surj Aᶜ D.Ameas.compl (by linarith [hv01.1, D.ML]) hcase.le
    have l1 := hm_le_len' hG D.surj Aᶜ (by linarith [hv01.1, D.ML]) hcase.le
      (by linarith [hu01.2, D.ML, D.L2])
    unfold ovl' at o1 o2 e1 e2 ⊢
    have hLM : L = M := le_antisymm (by linarith) D.ML
    have hv' : L - M + v = v := by rw [hLM]; ring
    simp only [hv'] at l1 sA2 sA1 e2 o2 ⊢
    refine ⟨hLM, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end OHData

end BridgePlan.Windows
