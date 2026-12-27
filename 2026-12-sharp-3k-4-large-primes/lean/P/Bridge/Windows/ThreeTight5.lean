import P.Bridge.Windows.ThreeTight4

/-!
# Three tight cores, interior case with a nonconstant profile (w5 Step 6)

`Lc`/`Uc`: the lower/upper profile is constant (`hm X [a,b] = (b-a)/2`). If not both are constant,
every open pair sum `gint P₁ + gint P₂` (`P₁ ≠ P₂` among `X, Y, Z`) contains the band over
`(t, t + 1/2)` (`band_pair`), so the three traces lie in closed semicircles (`step6`).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- A trace avoiding a band of length `1/2` in an open pair sum lies in a closed semicircle. -/
lemma window_T {q : Amb} {K S : Set Amb} (hKG : K ⊆ hG.L.G) (hqG : q ∈ hG.L.G)
    (hav : ∀ a ∈ K, q - a ∉ S) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c + 1 / 2 < 1)
    (hband : ∀ z ∈ hG.L.G, theta χ z ∈ Ioo c (c + 1 / 2) → z ∈ S) :
    InWindow (χ '' K) (1 / 2) := by
  refine ⟨theta χ q - c - 1, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  set z := q - κ
  have hzG : z ∈ hG.L.G := hG.L.G.sub_mem hqG (hKG hκ)
  have hnot : theta χ z ∉ Ioo c (c + 1 / 2) := fun hz => hav κ hκ (hband z hzG hz)
  have hχ : χ κ = ((theta χ q - theta χ z : ℝ) : 𝕋) := by
    have : κ = q - z := by simp [z]
    rw [this, map_sub, chi_eq_theta χ q, chi_eq_theta χ z, AddCircle.coe_sub]
  have h0 := theta_nonneg χ z
  have h1 := theta_lt_one χ z
  by_cases hz : c + 1 / 2 ≤ theta χ z
  · exact ⟨theta χ q - theta χ z, ⟨by linarith, by linarith⟩, hχ.symm⟩
  · have hz' : theta χ z ≤ c := by
      by_contra h; push_neg at h hz; exact hnot ⟨h, hz⟩
    refine ⟨theta χ q - theta χ z - 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hχ, AddCircle.coe_sub,
      show ((1:ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ)), sub_zero]

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- Constant lower profile. -/
def Lc (_D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q) : Prop :=
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ theta χ q → hm hG χ X (Icc a b) = (b - a) / 2

/-- Constant upper profile. -/
def Uc (_D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q) : Prop :=
  ∀ a b, theta χ q ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ X (Icc a b) = (b - a) / 2

lemma dich_low (ht : theta χ q < 1 / 2) :
    D.Lc ∨ ∀ s, 0 < s → s < theta χ q → theta χ q - s < 2 * hm hG χ X (Icc s (theta χ q)) := by
  obtain ⟨mX, -⟩ := D.masses_int ht
  exact (D.hyp_low ht).dichotomy (theta_nonneg χ q) mX

lemma dich_up (ht : theta χ q < 1 / 2) :
    D.Uc ∨ ∀ e, 0 < e → e < 1 / 2 - theta χ q →
      e < 2 * hm hG χ X (Icc (theta χ q) (theta χ q + e)) := by
  obtain ⟨-, -, -, mX, -⟩ := D.masses_int ht
  set t := theta χ q with htdef
  have ht0 := theta_nonneg χ q
  have htot : hm hG χ D.PU (Icc 0 (1 / 2 - t)) = (1 / 2 - t) / 2 := by
    rw [D.hmU le_rfl (by linarith)]; rw [show 1 / 2 - (1 / 2 - t) = t by ring, sub_zero]; exact mX
  rcases (D.hyp_up ht).dichotomy (by linarith) htot with h | h
  · left
    intro a b ha hab hb
    have := h (1 / 2 - b) (1 / 2 - a) (by linarith) (by linarith) (by linarith)
    rw [D.hmU (by linarith) (by linarith), show 1 / 2 - (1 / 2 - a) = a by ring,
      show 1 / 2 - (1 / 2 - b) = b by ring] at this
    rw [this]; ring
  · right
    simp only [← htdef] at h
    intro e he heD
    have := h (1 / 2 - t - e) (by linarith) (by linarith)
    rw [D.hmU (a := 1 / 2 - t - e) (b := 1 / 2 - t) (by linarith) (by linarith), show 1 / 2 - (1 / 2 - t) = t by ring,
      show 1 / 2 - (1 / 2 - t - e) = t + e by ring] at this
    linarith

/-- The meeting argument with masses of `X`. -/
lemma meet {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁) (hP₂ : IsClosed P₂)
    (hn₁ : (hG.L.μ : Measure Amb) (P₁ \ gint hG.L.G P₁) = 0)
    (hn₂ : (hG.L.μ : Measure Amb) (P₂ \ gint hG.L.G P₂) = 0)
    (he₁ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ P₁ (Icc a b) = hm hG χ X (Icc a b))
    (he₂ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ P₂ (Icc a b) = hm hG χ X (Icc a b))
    {ρ : Amb} (hρ : ρ ∈ hG.L.G) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbρ : b ≤ theta χ ρ)
    (hb2 : b ≤ 1 / 2) (hρa : theta χ ρ - a ≤ 1 / 2)
    (hlt : b - a < hm hG χ X (Icc a b) + hm hG χ X (Icc (theta χ ρ - b) (theta χ ρ - a))) :
    ρ ∈ gint hG.L.G P₁ + gint hG.L.G P₂ := by
  by_contra hcon
  have hav : ∀ x ∈ gint hG.L.G P₁, ρ - x ∉ gint hG.L.G P₂ := fun x hx hx' =>
    hcon ⟨x, hx, ρ - x, hx', by abel⟩
  have := exact_le hG D.surj (measurableSet_gint hG.L.closed) hρ ha hab hbρ hav
  rw [hm_gint hG hP₁.measurableSet hn₁, hm_gint hG hP₂.measurableSet hn₂, he₁ a b ha hab hb2,
    he₂ _ _ (by linarith) (by linarith) hρa] at this
  linarith

/-- **The band over `(t, t + 1/2)` in an open pair sum** (w5 Step 6). -/
theorem band_pair (ht : theta χ q < 1 / 2) (hnc : ¬ (D.Lc ∧ D.Uc)) {P₁ P₂ : Set Amb}
    (hP₁ : IsClosed P₁) (hP₂ : IsClosed P₂)
    (hn₁ : (hG.L.μ : Measure Amb) (P₁ \ gint hG.L.G P₁) = 0)
    (hn₂ : (hG.L.μ : Measure Amb) (P₂ \ gint hG.L.G P₂) = 0)
    (he₁ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ P₁ (Icc a b) = hm hG χ X (Icc a b))
    (he₂ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ P₂ (Icc a b) = hm hG χ X (Icc a b)) :
    ∀ ρ ∈ hG.L.G, theta χ ρ ∈ Ioo (theta χ q) (theta χ q + 1 / 2) →
      ρ ∈ gint hG.L.G P₁ + gint hG.L.G P₂ := by
  intro ρ hρ hw
  set t := theta χ q with htdef
  set w := theta χ ρ with hwdef
  have ht0 := theta_nonneg χ q
  have M := fun {a b : ℝ} => D.meet hP₁ hP₂ hn₁ hn₂ he₁ he₂ hρ (a := a) (b := b)
  -- the upper case `w > 2t`, with a strict upper profile
  have hupper : (∀ e, 0 < e → e < 1 / 2 - t → e < 2 * hm hG χ X (Icc t (t + e))) → 2 * t < w →
      ρ ∈ gint hG.L.G P₁ + gint hG.L.G P₂ := by
    intro hUs hw2
    have := hUs (w - 2 * t) (by linarith) (by linarith [hw.2])
    refine M (a := t) (b := w - t) ht0 (by linarith) (by linarith) (by linarith [hw.2])
      (by linarith [hw.2]) ?_
    rw [show w - (w - t) = t by ring]
    rw [show t + (w - 2 * t) = w - t by ring] at this
    linarith
  -- the lower case `w < 2t`, with a strict lower profile
  have hlower : (∀ s, 0 < s → s < t → t - s < 2 * hm hG χ X (Icc s t)) → w < 2 * t →
      ρ ∈ gint hG.L.G P₁ + gint hG.L.G P₂ := by
    intro hLs hw2
    have := hLs (w - t) (by linarith [hw.1]) (by linarith)
    refine M (a := w - t) (b := t) (by linarith [hw.1]) (by linarith) (by linarith [hw.1])
      ht.le (by linarith) ?_
    rw [show w - (w - t) = t by ring]
    linarith
  rcases D.dich_low ht with hLc | hLs
  · -- constant lower profile: strict upper profile
    have hUs : ∀ e, 0 < e → e < 1 / 2 - t → e < 2 * hm hG χ X (Icc t (t + e)) := by
      rcases D.dich_up ht with hUc | hUs
      · exact absurd ⟨hLc, hUc⟩ hnc
      · exact hUs
    rcases lt_or_ge (2 * t) w with hw2 | hw2
    · exact hupper hUs hw2
    · set e := min (w - t) (1 / 2 - t) / 2 with hedef
      have hm0 : 0 < min (w - t) (1 / 2 - t) := lt_min (by linarith [hw.1]) (by linarith)
      have he0 : 0 < e := by positivity
      have he1 : e < w - t := by have := min_le_left (w - t) (1 / 2 - t); linarith
      have he2 : e < 1 / 2 - t := by have := min_le_right (w - t) (1 / 2 - t); linarith
      have h1 := hLc (w - t - e) (w - t) (by linarith) (by linarith) (by linarith)
      have h2 := hUs e he0 he2
      refine M (a := w - t - e) (b := w - t) (by linarith) (by linarith) (by linarith [hw.1])
        (by linarith) (by linarith) ?_
      rw [show w - (w - t) = t by ring, show w - (w - t - e) = t + e by ring, h1]
      linarith
  · rcases D.dich_up ht with hUc | hUs
    · rcases lt_or_ge w (2 * t) with hw2 | hw2
      · exact hlower hLs hw2
      · -- strict lower, constant upper, `w ≥ 2t`
        have htpos : 0 < t := by
          by_contra h0
          have h0' : t = 0 := le_antisymm (not_lt.1 h0) ht0
          apply hnc
          refine ⟨fun a b ha hab hb => ?_, hUc⟩
          have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          subst ha0 hb0
          rw [Icc_self, hm_singleton hG D.surj]; ring
        set e := min t (t + 1 / 2 - w) / 2 with hedef
        have hm0 : 0 < min t (t + 1 / 2 - w) := lt_min htpos (by linarith [hw.2])
        have he0 : 0 < e := by positivity
        have he1 : e < t := by have := min_le_left t (t + 1 / 2 - w); linarith
        have he2 : e < t + 1 / 2 - w := by have := min_le_right t (t + 1 / 2 - w); linarith
        have h1 := hLs (t - e) (by linarith) (by linarith)
        have h2 := hUc (w - t) (w - t + e) (by linarith) (by linarith) (by linarith)
        refine M (a := t - e) (b := t) (by linarith) (by linarith) (by linarith [hw.1])
          ht.le (by linarith) ?_
        rw [show w - (t - e) = w - t + e by ring, h2]
        linarith
    · rcases lt_trichotomy w (2 * t) with hw2 | hw2 | hw2
      · exact hlower hLs hw2
      · -- both strict at `w = 2t`
        have htpos : 0 < t := by linarith [hw.1]
        set e := min t (1 / 2 - t) / 2 with hedef
        have hm0 : 0 < min t (1 / 2 - t) := lt_min htpos (by linarith)
        have he0 : 0 < e := by positivity
        have he1 : e < t := by have := min_le_left t (1 / 2 - t); linarith
        have he2 : e < 1 / 2 - t := by have := min_le_right t (1 / 2 - t); linarith
        have h1 := hLs (t - e) (by linarith) (by linarith)
        have h2 := hUs e he0 he2
        refine M (a := t - e) (b := t) (by linarith) (by linarith) (by linarith) ht.le
          (by linarith) ?_
        rw [← hwdef, hw2, show 2 * t - t = t by ring, show 2 * t - (t - e) = t + e by ring]
        simp only [← htdef] at h1 h2
        linarith
      · exact hupper hUs hw2

/-- **w5 Step 6**: unless both profiles are constant, the three traces lie in closed semicircles. -/
theorem step6 (ht : theta χ q < 1 / 2) (hnc : ¬ (D.Lc ∧ D.Uc)) (hKX : KX ⊆ hG.L.G)
    (hKY : KY ⊆ hG.L.G) (hKZ : KZ ⊆ hG.L.G) :
    InWindow (χ '' KX) (1 / 2) ∧ InWindow (χ '' KY) (1 / 2) ∧ InWindow (χ '' KZ) (1 / 2) := by
  have eX : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ X (Icc a b) = hm hG χ X (Icc a b) :=
    fun _ _ _ _ _ => rfl
  have eY := fun a b (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) => D.hmY ht ha hab hb
  have eZ := fun a b (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) => D.hmZ ht ha hab hb
  have ht0 := theta_nonneg χ q
  refine ⟨?_, ?_, ?_⟩
  · refine window_T hKX D.qG (S := gint hG.L.G Y + gint hG.L.G Z) ?_ ht0 (by linarith)
      (D.band_pair ht hnc D.Ycl D.Zcl D.Ynull D.Znull eY eZ)
    rintro a ha ⟨y, hy, z, hz, hyz⟩
    apply D.TXY a ha y (gint_subset hy)
    have : q - (a + y) = z := by
      calc q - (a + y) = (q - a) - y := by abel
        _ = (y + z) - y := by rw [← show y + z = q - a from hyz]
        _ = z := by abel
    rw [this]; exact hz
  · refine window_T hKY D.qG (S := gint hG.L.G X + gint hG.L.G Z) ?_ ht0 (by linarith)
      (D.band_pair ht hnc D.Xcl D.Zcl D.Xnull D.Znull eX eZ)
    rintro a ha ⟨x, hx, z, hz, hxz⟩
    apply D.TYX a ha x (gint_subset hx)
    have : q - (a + x) = z := by
      calc q - (a + x) = (q - a) - x := by abel
        _ = (x + z) - x := by rw [← show x + z = q - a from hxz]
        _ = z := by abel
    rw [this]; exact hz
  · refine window_T hKZ D.qG (S := gint hG.L.G X + gint hG.L.G Y) ?_ ht0 (by linarith)
      (D.band_pair ht hnc D.Xcl D.Ycl D.Xnull D.Ynull eX eY)
    rintro a ha ⟨x, hx, y, hy, hxy⟩
    apply D.TZY a ha y (gint_subset hy)
    have : q - (a + y) = x := by
      calc q - (a + y) = (q - a) - y := by abel
        _ = (x + y) - y := by rw [← show x + y = q - a from hxy]
        _ = x := by abel
    rw [this]; exact hx

end T3Data

end BridgePlan.Windows
