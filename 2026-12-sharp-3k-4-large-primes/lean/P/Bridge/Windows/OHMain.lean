import P.Bridge.Windows.OHShape

/-!
# w5 Lemma orderholes ("a long open band"), the statement

`lower_shape`: at an inversion, `L = M` and below the (unique) adjacent pair `(v,u)` both sets equal the
closed band `[0,t₀]` (w5 "the lower pieces"). `reflect`: the data reflected about points over the upper
ends (`A ↦ a_L - A`, `B ↦ b_M - B`), which exchanges `U` and `V` (`t ↦ M - t`). `orderholes`: either
`gint A + gint B` contains an open band of length `1/2`, or `L = M` and `A = B` is a union of two closed
full bands `[0,τ] ∪ [τ',L]`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋} {A B : Set Amb}
  {L M : ℝ}

/-- A closed band inside `P` gives the open band inside `gint P`. -/
lemma gint_of_band {P : Set Amb} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ x ∈ hG.L.G, theta χ x ∈ Icc a b → x ∈ P) :
    ∀ x ∈ hG.L.G, theta χ x ∈ Ioo a b → x ∈ gint hG.L.G P := by
  intro x hx hxt
  refine mem_gint_of_open (isOpen_theta_preimage χ
    (fun t (ht : t ∈ Ioo a b) => ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩) isOpen_Ioo) ?_ ⟨hxt, hx⟩
  rintro z ⟨hz, hzG⟩
  exact h z hzG (Ioo_subset_Icc_self hz)

namespace OHData

variable (D : OHData hG χ A B L M)
include D

/-- **The lower pieces** (w5): at an inversion, `L = M`, and below the unique adjacent pair `(v,u)`
both sets are the closed band `[0,t₀]`. -/
theorem lower_shape (hinv : ∃ v ∈ V' hG χ A B L M, ∃ u ∈ U' hG χ A B M, v < u) :
    L = M ∧ ∃ v u t₀ : ℝ, Adj hG χ A B L M v u ∧
      (∀ v' u', Adj hG χ A B L M v' u' → v' = v ∧ u' = u) ∧ 0 < t₀ ∧ t₀ ≤ v ∧
      (∀ x ∈ hG.L.G, theta χ x ∈ Icc 0 t₀ → x ∈ A ∧ x ∈ B) ∧
      (∀ x ∈ A ∪ B, theta χ x ∉ Ioo t₀ u) := by
  obtain ⟨v₀, hv₀, u₀, hu₀, hlt⟩ := hinv
  obtain ⟨v, u, hadj, -, -⟩ := D.adj_of_inv hv₀ hu₀ hlt
  obtain ⟨hLM, hs, hmiss, hends, huniq, hfreeAB⟩ := D.inv_all hadj
  obtain ⟨hvV, huU, hvu, hfree⟩ := hadj
  set s := u - v with hs_def
  have hs0 : 0 < s := by linarith
  have hv01 := hvV.1
  have hu01 := huU.1
  have hL2 := D.L2
  have hL0 := D.L0
  have hML := D.ML
  have hL4 : 1 / 4 ≤ L := by
    have := D.hA_total; have := hm_nonneg hG (χ := χ) Aᶜ (Icc 0 L); linarith
  -- `O` contains the band over `(0, 2s)`
  have hgA : ∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 s → x ∈ gint hG.L.G A :=
    gint_of_band le_rfl (by linarith) fun x hx h => (hends x hx (Or.inl h)).1
  have hgB : ∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 s → x ∈ gint hG.L.G B :=
    gint_of_band le_rfl (by linarith) fun x hx h => (hends x hx (Or.inl h)).2
  have hO2s := band_add hG D.surj le_rfl le_rfl hs0 hs0 (by linarith) hgA hgB
  have hnot2s : ∀ t, Miss hG χ (gint hG.L.G A + gint hG.L.G B) t → t ∉ Ioo 0 (2 * s) := by
    rintro t ⟨w, hw, hwO, rfl⟩ ht
    exact hwO (hO2s w hw (by rw [zero_add, show s + s = 2 * s by ring]; exact ht))
  -- **`U ∩ (0, v] = ∅`**
  have hU7 : ∀ t ∈ U' hG χ A B M, 0 < t → v < t := by
    intro t htU ht0
    by_contra htv
    push_neg at htv
    have ht2s : 2 * s ≤ t := by
      by_contra h; push_neg at h; exact hnot2s t htU.2 ⟨ht0, h⟩
    set K := U' hG χ A B M ∩ Icc s v
    have hKc : IsCompact K := D.isCompact_U.inter_right isClosed_Icc
    have htK : t ∈ K := ⟨htU, by linarith, htv⟩
    set t₁ := sInf K
    have ht₁ : t₁ ∈ K := hKc.sInf_mem ⟨t, htK⟩
    have ht₁le : t₁ ≤ t := csInf_le hKc.bddBelow htK
    have hfr₁ : ∀ t' ∈ Ioo 0 t₁, t' ∉ U' hG χ A B M ∧ t' ∉ V' hG χ A B L M := by
      intro t' ht'
      constructor
      · intro ht'U
        have h2 : 2 * s ≤ t' := by
          by_contra h; push_neg at h; exact hnot2s t' ht'U.2 ⟨ht'.1, h⟩
        have := csInf_le hKc.bddBelow (⟨ht'U, by linarith, by linarith [ht'.2, ht₁.2.2]⟩ : t' ∈ K)
        linarith [ht'.2]
      · intro ht'V
        obtain ⟨v'', u'', hadj'', -, hu''⟩ := D.adj_of_inv ht'V ht₁.1 ht'.2
        have := (huniq v'' u'' hadj'').2
        linarith [ht₁.2.2]
    have hband := hfreeAB 0 t₁ le_rfl (by linarith [ht₁.2.1]) ht₁.2.2 hfr₁
    have hgA' := gint_of_band (P := A) le_rfl (by linarith [ht₁.2.2, hv01.2, D.ML])
      fun x hx h => (hband x hx h).1
    have hgB' := gint_of_band (P := B) le_rfl (by linarith [ht₁.2.2, hv01.2, D.ML])
      fun x hx h => (hband x hx h).2
    have hO' := band_add hG D.surj le_rfl le_rfl (by linarith [ht₁.2.1]) (by linarith [ht₁.2.1])
      (by linarith [ht₁.2.2, hv01.2, D.ML]) hgA' hgB'
    obtain ⟨-, w, hw, hwO, hwt⟩ := ht₁.1
    exact hwO (hO' w hw (by rw [hwt]; constructor <;> linarith [ht₁.2.1]))
  -- `t₀ = min (V ∩ [0,v])`
  set K₀ := V' hG χ A B L M ∩ Icc 0 v
  have hK₀c : IsCompact K₀ := D.isCompact_V.inter_right isClosed_Icc
  set t₀ := sInf K₀
  have ht₀ : t₀ ∈ K₀ := hK₀c.sInf_mem ⟨v, hvV, hv01.1, le_rfl⟩
  have ht₀pos : 0 < t₀ := lt_of_le_of_ne ht₀.2.1 fun h => D.U_disj_V D.zero_mem_U (h ▸ ht₀.1)
  -- at a point `t ∈ V ∩ [0,v]` both sets miss `(t, t+s)`
  have hmissV : ∀ t ∈ V' hG χ A B L M, t ≤ v → ∀ y ∈ A ∪ B, theta χ y ∉ Ioo t (t + s) := by
    intro t htV htv y hy hyt
    obtain ⟨ht01, w, hw, hwO, hwt⟩ := htV
    have hyG : y ∈ hG.L.G := by rcases hy with hy | hy; exacts [D.AG hy, D.BG hy]
    have hyL : theta χ y ≤ L := by
      rcases hy with hy | hy
      · exact (D.Aband y hy).2
      · exact (D.Bband y hy).2.trans D.ML
    have hθ : theta χ (w - y) = L + t - theta χ y := by
      rw [theta_sub χ (by rw [hwt]; linarith [ht01.1]), hwt]
    have hwyG : w - y ∈ hG.L.G := hG.L.G.sub_mem hw hyG
    have hband : theta χ (w - y) ∈ Ioo (L - s) L := by
      rw [hθ]; constructor <;> linarith [hyt.1, hyt.2]
    have hA' := gint_of_band (P := A) (by linarith) (by linarith)
      (fun x hx h => (hends x hx (Or.inr h)).1) (w - y) hwyG hband
    have hB' := gint_of_band (P := B) (by linarith) (by linarith)
      (fun x hx h => (hends x hx (Or.inr h)).2) (w - y) hwyG hband
    rcases hy with hy | hy
    · exact missing_core D.Areg hw hwO hB' (by rwa [sub_sub_cancel])
    · have hwO' : w ∉ gint hG.L.G B + gint hG.L.G A := by rw [D.O_swap]; exact hwO
      exact missing_core D.Breg hw hwO' hA' (by rwa [sub_sub_cancel])
  -- `[t₀, v] ⊆ V`
  have hVint : ∀ φ ∈ Icc t₀ v, φ ∈ V' hG χ A B L M := by
    intro φ hφ
    by_contra hφV
    set K' := V' hG χ A B L M ∩ Icc t₀ φ
    have hK'c : IsCompact K' := D.isCompact_V.inter_right isClosed_Icc
    set t' := sSup K'
    have ht' : t' ∈ K' := hK'c.sSup_mem ⟨t₀, ht₀.1, le_rfl, hφ.1⟩
    have ht'φ : t' < φ := lt_of_le_of_ne ht'.2.2 fun h => hφV (h ▸ ht'.1)
    set b := min (t' + s) φ
    have hb1 : t' < b := lt_min (by linarith) ht'φ
    have hb2 : b ≤ φ := min_le_right _ _
    have hb3 : b ≤ t' + s := min_le_left _ _
    have hfr' : ∀ t ∈ Ioo t' b, t ∉ U' hG χ A B M ∧ t ∉ V' hG χ A B L M := by
      intro t ht
      constructor
      · intro htU
        have := hU7 t htU (by linarith [ht.1, ht'.2.1, ht₀pos])
        linarith [ht.2, hφ.2]
      · intro htV
        have := le_csSup hK'c.bddAbove (⟨htV, by linarith [ht.1, ht'.2.1], by linarith [ht.2]⟩ : t ∈ K')
        linarith [ht.1]
    have hband := hfreeAB t' b (by linarith [ht'.2.1, ht₀pos]) hb1 (hb2.trans hφ.2) hfr'
    obtain ⟨x, hx, hxt⟩ := D.surj (((t' + b) / 2 : ℝ) : 𝕋)
    have hxθ : theta χ x = (t' + b) / 2 :=
      theta_eq_of_chi χ (by linarith [ht'.2.1, ht₀pos]) (by linarith [hφ.2, hv01.2, D.ML]) hxt
    have hxB := (hband x hx (by rw [hxθ]; constructor <;> linarith)).2
    exact hmissV t' ht'.1 (ht'.2.2.trans hφ.2) x (Or.inr hxB)
      (by rw [hxθ]; constructor <;> linarith)
  refine ⟨hLM, v, u, t₀, ⟨hvV, huU, hvu, hfree⟩, huniq, ht₀pos, ht₀.2.2, ?_, ?_⟩
  · -- no holes over `(0, t₀)`
    apply hfreeAB 0 t₀ le_rfl ht₀pos ht₀.2.2
    intro t ht
    constructor
    · intro htU; have := hU7 t htU ht.1; linarith [ht.2, ht₀.2.2]
    · intro htV
      have := csInf_le hK₀c.bddBelow (⟨htV, ht.1.le, by linarith [ht.2, ht₀.2.2]⟩ : t ∈ K₀)
      linarith [ht.2]
  · intro x hx hxt
    by_cases h : v < theta χ x
    · exact hmiss x hx ⟨h, hxt.2⟩
    · push_neg at h
      set t := max t₀ (theta χ x - s / 2)
      have htV : t ∈ V' hG χ A B L M :=
        hVint t ⟨le_max_left _ _, max_le ht₀.2.2 (by linarith)⟩
      refine hmissV t htV (max_le ht₀.2.2 (by linarith)) x hx ⟨?_, ?_⟩
      · exact max_lt hxt.1 (by linarith)
      · have := le_max_right t₀ (theta χ x - s / 2); linarith

end OHData

/-! ### Reflection -/

lemma theta_zero : theta χ 0 = 0 := by
  unfold theta; rw [map_zero, show (0 : 𝕋) = ((0 : ℝ) : 𝕋) by simp, lift_coe le_rfl one_pos]

/-- Reflection `x ↦ c - x` (`c ∈ G`) commutes with relative interiors. -/
lemma gint_reflect {P : Set Amb} {c : Amb} (hc : c ∈ hG.L.G) :
    gint hG.L.G ((fun x => c - x) ⁻¹' P) = (fun x => c - x) ⁻¹' gint hG.L.G P := by
  have hcont : Continuous fun x : Amb => c - x := continuous_const.sub continuous_id
  ext x; constructor
  · rintro ⟨hxG, U, hU, hxU, hUP⟩
    refine ⟨hG.L.G.sub_mem hc hxG, (fun z => c - z) ⁻¹' U, hU.preimage hcont,
      by simpa using hxU, ?_⟩
    rintro z ⟨hzU, hzG⟩
    have := hUP ⟨hzU, hG.L.G.sub_mem hc hzG⟩
    simpa using this
  · rintro ⟨hxG, U, hU, hxU, hUP⟩
    have hx : x ∈ hG.L.G := by
      have := hG.L.G.sub_mem hc hxG; simpa using this
    refine ⟨hx, (fun z => c - z) ⁻¹' U, hU.preimage hcont, hxU, ?_⟩
    rintro z ⟨hzU, hzG⟩
    exact hUP ⟨hzU, hG.L.G.sub_mem hc hzG⟩

lemma add_reflect (P Q : Set Amb) (a b : Amb) :
    (fun x => a - x) ⁻¹' P + (fun x => b - x) ⁻¹' Q = (fun x => (a + b) - x) ⁻¹' (P + Q) := by
  ext z; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨a - x, hx, b - y, hy, ?_⟩
    show a - x + (b - y) = a + b - (x + y); abel
  · rintro ⟨p, hp, q, hq, hpq⟩
    refine ⟨a - p, by simpa using hp, b - q, by simpa using hq, ?_⟩
    show a - p + (b - q) = z
    have hpq' : p + q = a + b - z := hpq
    rw [show a - p + (b - q) = a + b - (p + q) by abel, hpq']; abel

namespace OHData

variable (D : OHData hG χ A B L M)
include D

/-- **The reflected data**: `A ↦ a_L - A`, `B ↦ b_M - B`. -/
lemma reflect {aL bM : Amb} (haL : aL ∈ A) (haLθ : theta χ aL = L) (hbM : bM ∈ B)
    (hbMθ : theta χ bM = M) :
    OHData hG χ ((fun x => aL - x) ⁻¹' A) ((fun x => bM - x) ⁻¹' B) L M := by
  have haG := D.AG haL
  have hbG := D.BG hbM
  have hmemG : ∀ {c x : Amb}, c ∈ hG.L.G → c - x ∈ hG.L.G → x ∈ hG.L.G := fun hc h => by
    have := hG.L.G.sub_mem hc h; simpa using this
  have hreg : ∀ {P : Set Amb} {c : Amb}, c ∈ hG.L.G → P ⊆ closure (gint hG.L.G P) →
      (fun x => c - x) ⁻¹' P ⊆ closure (gint hG.L.G ((fun x => c - x) ⁻¹' P)) := by
    intro P c hc hP
    rw [gint_reflect hc]
    have := (Homeomorph.subLeft c).preimage_closure (gint hG.L.G P)
    simp only [Homeomorph.coe_subLeft] at this
    rw [← this]
    exact preimage_mono hP
  have hnull : ∀ {P : Set Amb} {c : Amb}, c ∈ hG.L.G → (hG.L.μ : Measure Amb) (P \ gint hG.L.G P) = 0 →
      (hG.L.μ : Measure Amb) ((fun x => c - x) ⁻¹' P \ gint hG.L.G ((fun x => c - x) ⁻¹' P)) = 0 := by
    intro P c hc h
    rw [gint_reflect hc, ← preimage_diff]
    exact measure_reflect_null hG h hc
  have hmass : ∀ {P : Set Amb} {c : Amb}, c ∈ hG.L.G → MeasurableSet P →
      Measure.real (hG.L.μ : Measure Amb) ((fun x => c - x) ⁻¹' P) =
        Measure.real (hG.L.μ : Measure Amb) P := by
    intro P c hc hP
    simp only [measureReal_def, measure_reflect hG hP hc]
  have hband : ∀ {P : Set Amb} {c : Amb} {N : ℝ}, theta χ c = N → (∀ x ∈ P, theta χ x ∈ Icc 0 N) →
      ∀ x ∈ (fun x => c - x) ⁻¹' P, theta χ x ∈ Icc 0 N := by
    intro P c N hc hP x hx
    have h := hP _ hx
    have e := theta_sub χ (x := c) (y := c - x) (by rw [hc]; exact h.2)
    rw [sub_sub_cancel, hc] at e
    rw [e]; constructor <;> linarith [h.1, h.2]
  obtain ⟨a0, ha0, ha0θ⟩ := D.a0
  obtain ⟨b0, hb0, hb0θ⟩ := D.b0
  have hend : ∀ {P : Set Amb} {c d : Amb} {N : ℝ}, theta χ c = N → theta χ d = 0 → d ∈ P →
      theta χ (c - d) = N ∧ c - (c - d) ∈ P := by
    intro P c d N hc hd hdP
    refine ⟨by rw [theta_sub χ (by rw [hc, hd]; linarith [theta_nonneg χ c, hc]), hc, hd, sub_zero],
      by simpa using hdP⟩
  refine
    { surj := D.surj
      AG := fun x hx => hmemG haG (D.AG hx)
      BG := fun x hx => hmemG hbG (D.BG hx)
      Acl := D.Acl.preimage (continuous_const.sub continuous_id)
      Bcl := D.Bcl.preimage (continuous_const.sub continuous_id)
      Areg := hreg haG D.Areg
      Breg := hreg hbG D.Breg
      Anull := hnull haG D.Anull
      Bnull := hnull hbG D.Bnull
      Amass := by rw [hmass haG D.Ameas, D.Amass]
      Bmass := by rw [hmass hbG D.Bmeas, D.Bmass]
      Aband := hband haLθ D.Aband
      Bband := hband hbMθ D.Bband
      M0 := D.M0
      ML := D.ML
      L2 := D.L2
      a0 := ⟨0, by simpa using haL, theta_zero⟩
      aL := ⟨aL - a0, (hend haLθ ha0θ ha0).2, (hend haLθ ha0θ ha0).1⟩
      b0 := ⟨0, by simpa using hbM, theta_zero⟩
      bM := ⟨bM - b0, (hend hbMθ hb0θ hb0).2, (hend hbMθ hb0θ hb0).1⟩
      sum := by
        rw [add_reflect, hmass (hG.L.G.add_mem haG hbG) D.Smeas]
        exact D.sum }

lemma O_reflect {aL bM : Amb} (haL : aL ∈ A) (hbM : bM ∈ B) :
    gint hG.L.G ((fun x => aL - x) ⁻¹' A) + gint hG.L.G ((fun x => bM - x) ⁻¹' B) =
      (fun x => (aL + bM) - x) ⁻¹' (gint hG.L.G A + gint hG.L.G B) := by
  rw [gint_reflect (D.AG haL), gint_reflect (D.BG hbM), add_reflect]

lemma miss_reflect {aL bM : Amb} (haL : aL ∈ A) (haLθ : theta χ aL = L) (hbM : bM ∈ B)
    (hbMθ : theta χ bM = M) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ L + M) :
    Miss hG χ (gint hG.L.G ((fun x => aL - x) ⁻¹' A) + gint hG.L.G ((fun x => bM - x) ⁻¹' B)) t ↔
      Miss hG χ (gint hG.L.G A + gint hG.L.G B) (L + M - t) := by
  rw [D.O_reflect haL hbM]
  have hcG : aL + bM ∈ hG.L.G := hG.L.G.add_mem (D.AG haL) (D.BG hbM)
  have hcθ : theta χ (aL + bM) = L + M := by
    rw [theta_add χ (by rw [haLθ, hbMθ]; exact D.LM1), haLθ, hbMθ]
  constructor
  · rintro ⟨w, hw, hwO, rfl⟩
    refine ⟨aL + bM - w, hG.L.G.sub_mem hcG hw, hwO, ?_⟩
    rw [theta_sub χ (by rw [hcθ]; exact h1), hcθ]
  · rintro ⟨w, hw, hwO, hwt⟩
    refine ⟨aL + bM - w, hG.L.G.sub_mem hcG hw, by simpa using hwO, ?_⟩
    rw [theta_sub χ (by rw [hcθ, hwt]; linarith), hcθ, hwt]; ring

lemma adj_reflect {aL bM : Amb} (haL : aL ∈ A) (haLθ : theta χ aL = L) (hbM : bM ∈ B)
    (hbMθ : theta χ bM = M) {v u : ℝ}
    (h : Adj hG χ ((fun x => aL - x) ⁻¹' A) ((fun x => bM - x) ⁻¹' B) L M v u) :
    Adj hG χ A B L M (M - u) (M - v) := by
  have hL0 := D.L0
  have hU : ∀ t ∈ Icc 0 M, t ∈ U' hG χ ((fun x => aL - x) ⁻¹' A) ((fun x => bM - x) ⁻¹' B) M ↔
      M - t ∈ V' hG χ A B L M := by
    intro t ht
    simp only [U', V', mem_setOf_eq]
    rw [D.miss_reflect haL haLθ hbM hbMθ ht.1 (by linarith [ht.2]),
      show L + M - t = L + (M - t) by ring]
    constructor
    · rintro ⟨-, h⟩; exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨ht, h⟩
  have hV : ∀ t ∈ Icc 0 M, t ∈ V' hG χ ((fun x => aL - x) ⁻¹' A) ((fun x => bM - x) ⁻¹' B) L M ↔
      M - t ∈ U' hG χ A B M := by
    intro t ht
    simp only [U', V', mem_setOf_eq]
    rw [D.miss_reflect haL haLθ hbM hbMθ (by linarith [ht.1]) (by linarith [ht.2]),
      show L + M - (L + t) = M - t by ring]
    constructor
    · rintro ⟨-, h⟩; exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨ht, h⟩
  obtain ⟨hv, hu, hvu, hfree⟩ := h
  refine ⟨(hU u hu.1).1 hu, (hV v hv.1).1 hv, by linarith, fun t ht => ⟨fun htU => ?_, fun htV => ?_⟩⟩
  · have hmem : M - t ∈ Icc 0 M := ⟨by linarith [ht.2, hv.1.1, hvu, hu.1.2], by linarith [ht.1, hu.1.2, hv.1.1]⟩
    refine (hfree (M - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2 ((hV (M - t) hmem).2 ?_)
    rwa [sub_sub_cancel]
  · have hmem : M - t ∈ Icc 0 M := ⟨by linarith [ht.2, hv.1.1, hvu, hu.1.2], by linarith [ht.1, hu.1.2, hv.1.1]⟩
    refine (hfree (M - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1 ((hU (M - t) hmem).2 ?_)
    rwa [sub_sub_cancel]

end OHData

namespace OHData

variable (D : OHData hG χ A B L M)
include D

/-- At an adjacent inverted pair, `μ (A + B) = 3/4` (w5: "equality `ϱ = 1`"). -/
lemma sum_eq_of_adj {v u : ℝ} (hadj : Adj hG χ A B L M v u) :
    Measure.real (hG.L.μ : Measure Amb) (A + B) = 3 / 4 := by
  obtain ⟨a0, ha0, ha0θ⟩ := D.a0
  obtain ⟨aL, haL, haLθ⟩ := D.aL
  have hadj0 := hadj
  obtain ⟨⟨hv01, w', hw', hwO', hwv⟩, ⟨hu01, w, hw, hwO, hwu⟩, hvu, hfree⟩ := hadj0
  obtain ⟨hLM, -, -, -, -, hNtot⟩ := D.inv_linear ha0 haL ha0θ haLθ hadj hw hwO hwu hw' hwO' hwv
  have hsub := D.stab_sub (B := B) ha0 haL
  have hsplit : hm hG χ Bᶜ (Icc 0 M) = hm hG χ (Bᶜ \ stab hG χ A B L M a0 aL) (Icc 0 M) +
      hm hG χ (stab hG χ A B L M a0 aL) (Icc 0 M) := by
    conv_lhs => rw [show Bᶜ = (Bᶜ \ stab hG χ A B L M a0 aL) ∪ stab hG χ A B L M a0 aL from
      (diff_union_of_subset hsub).symm]
    exact hm_union_T hG (D.stab_meas a0 aL) disjoint_sdiff_left measurableSet_Icc
  have h1 := D.stab_mass_aux (D.AG ha0) (D.AG haL) ha0θ haLθ
  have h2 := D.hm_stab_total ha0θ haLθ
  have h3 := D.hB_total
  linarith [D.sum]

end OHData

/-- **w5 Lemma orderholes ("a long open band")**, in units `𝕋 = ℝ/ℤ`, total mass `1`. -/
theorem orderholes (D : OHData hG χ A B L M) :
    (∃ c : ℝ, 0 ≤ c ∧ c + 1 / 2 < 1 ∧ ∀ z ∈ hG.L.G, theta χ z ∈ Ioo c (c + 1 / 2) →
      z ∈ gint hG.L.G A + gint hG.L.G B) ∨
    (L = M ∧ Measure.real (hG.L.μ : Measure Amb) (A + B) = 3 / 4 ∧ ∃ τ τ' : ℝ, 0 < τ ∧ τ < τ' ∧ τ' < L ∧
      A = (hG.L.G : Set Amb) ∩ theta χ ⁻¹' (Icc 0 τ ∪ Icc τ' L) ∧
      B = (hG.L.G : Set Amb) ∩ theta χ ⁻¹' (Icc 0 τ ∪ Icc τ' L)) := by
  by_cases hinv : ∃ v ∈ OHData.V' hG χ A B L M, ∃ u ∈ OHData.U' hG χ A B M, v < u
  · right
    obtain ⟨hLM, v, u, t₀, hadj, huniq, ht₀, ht₀v, hlow, hmissl⟩ := D.lower_shape hinv
    obtain ⟨aL, haL, haLθ⟩ := D.aL
    obtain ⟨bM, hbM, hbMθ⟩ := D.bM
    have R := D.reflect haL haLθ hbM hbMθ
    have hadj0 := hadj
    obtain ⟨hvV, huU, hvu, -⟩ := hadj0
    have hinvR : ∃ v ∈ OHData.V' hG χ ((fun x => aL - x) ⁻¹' A) ((fun x => bM - x) ⁻¹' B) L M,
        ∃ u ∈ OHData.U' hG χ ((fun x => aL - x) ⁻¹' A) ((fun x => bM - x) ⁻¹' B) M, v < u := by
      have hL0 := D.L0
      refine ⟨M - u, ⟨⟨by linarith [huU.1.2], by linarith [huU.1.1]⟩, ?_⟩,
        M - v, ⟨⟨by linarith [hvV.1.2], by linarith [hvV.1.1]⟩, ?_⟩, by linarith⟩
      · rw [D.miss_reflect haL haLθ hbM hbMθ (by linarith [hvV.1.1, huU.1.2]) (by linarith [huU.1.1]),
          show L + M - (L + (M - u)) = u by ring]
        exact huU.2
      · rw [D.miss_reflect haL haLθ hbM hbMθ (by linarith [hvV.1.2]) (by linarith [hvV.1.1]),
          show L + M - (M - v) = L + v by ring]
        exact hvV.2
    obtain ⟨-, v'', u'', t₀', hadjR, -, ht₀', ht₀'v, hlowR, hmissR⟩ := R.lower_shape hinvR
    obtain ⟨e1, e2⟩ := huniq _ _ (D.adj_reflect haL haLθ hbM hbMθ hadjR)
    have hu'' : u'' = M - v := by linarith
    have hv'' : v'' = M - u := by linarith
    have hL0 := D.L0
    have hshape : ∀ {P : Set Amb} {c : Amb}, P ⊆ hG.L.G → theta χ c = L → c ∈ hG.L.G →
        (∀ x ∈ P, theta χ x ∈ Icc 0 L) →
        (∀ x ∈ hG.L.G, theta χ x ∈ Icc 0 t₀ → x ∈ P) → (∀ x ∈ P, theta χ x ∉ Ioo t₀ u) →
        (∀ x ∈ hG.L.G, theta χ x ∈ Icc 0 t₀' → x ∈ (fun x => c - x) ⁻¹' P) →
        (∀ x ∈ (fun x => c - x) ⁻¹' P, theta χ x ∉ Ioo t₀' u'') →
        P = (hG.L.G : Set Amb) ∩ theta χ ⁻¹' (Icc 0 t₀ ∪ Icc (L - t₀') L) := by
      intro P c hPG hcθ hcG hPband hlo hmi hloR hmiR
      ext x; constructor
      · intro hx
        refine ⟨hPG hx, ?_⟩
        have hb := hPband x hx
        by_cases h1 : theta χ x ≤ t₀
        · exact Or.inl ⟨hb.1, h1⟩
        by_cases h2 : L - t₀' ≤ theta χ x
        · exact Or.inr ⟨h2, hb.2⟩
        exfalso
        push_neg at h1 h2
        by_cases h3 : theta χ x < u
        · exact hmi x hx ⟨h1, h3⟩
        · push_neg at h3
          have hx' : c - x ∈ (fun x => c - x) ⁻¹' P := by simpa using hx
          have e := theta_sub χ (x := c) (y := x) (by rw [hcθ]; exact hb.2)
          rw [hcθ] at e
          exact hmiR (c - x) hx' (by rw [e, hu'']; constructor <;> linarith)
      · rintro ⟨hxG, hx | hx⟩
        · exact hlo x hxG hx
        · have e := theta_sub χ (x := c) (y := x) (by rw [hcθ]; exact hx.2)
          rw [hcθ] at e
          have := hloR (c - x) (hG.L.G.sub_mem hcG hxG) (by rw [e]; constructor <;> linarith [hx.1, hx.2])
          simpa using this
    refine ⟨hLM, D.sum_eq_of_adj hadj, t₀, L - t₀', ht₀, by linarith, by linarith, ?_, ?_⟩
    · exact hshape D.AG haLθ (D.AG haL) D.Aband (fun x hx h => (hlow x hx h).1)
        (fun x hx => hmissl x (Or.inl hx)) (fun x hx h => (hlowR x hx h).1)
        (fun x hx => hmissR x (Or.inl hx))
    · exact hshape D.BG (by rw [hbMθ, hLM]) (D.BG hbM) (fun x hx => by
          have := D.Bband x hx; rw [← hLM] at this; exact this)
        (fun x hx h => (hlow x hx h).2)
        (fun x hx => hmissl x (Or.inr hx)) (fun x hx h => (hlowR x hx h).2)
        (fun x hx => hmissR x (Or.inr hx))
  · left
    apply D.band_of_no_inversion
    intro u hu v hv
    by_contra h
    push_neg at h
    rcases h.lt_or_eq with h | h
    · exact hinv ⟨v, hv, u, hu, h⟩
    · exact D.U_disj_V hu (h ▸ hv)

end BridgePlan.Windows
