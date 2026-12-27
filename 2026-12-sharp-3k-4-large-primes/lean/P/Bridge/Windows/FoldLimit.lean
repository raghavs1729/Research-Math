import P.Bridge.Windows.FoldReal

/-!
# Fold: passage to the limit (w5 Lemma equalspans, finite input (pc1))

`fold_core`: for sequences `Y₁, Y₂, Z` with `Y₁ + Y₂ ⊆ Z`, a multiplier `m`, and translations
`u₁, u₂` such that `Y₁` has mass `1` on `[u₁, u₁ + 2]` with both ends in its support and `Y₂` has
mass `1` on `[u₂, u₂ + 2]`: for every `η ∈ (0, 1/100]`, either (pc1) holds up to `46 η`
(sumset of the projections modulo the span nearly full: "Missing sums"), or both limit densities
are at most `1/2 + 4η` on their spans, up to `12 η` (Kneser). The alternative is decided along the
ultrafilter.

`pc1_of_core`: with a gap (one side flat on an interval of length `g > 0` inside its span, w5
"Gaps"), the second alternative is impossible for small `η`, and (pc1) follows.
-/

open Finset Filter Topology
open scoped Pointwise

namespace BridgePlan.Above.Fold

open LowDensity Windows

variable {F : FailSeq} (hG : GoodLimit F) (m : (n : ℕ) → ZMod (F.p n))

lemma lifts_eq (n : ℕ) (Y : Finset (ZMod (F.p n))) (x1 x2 : ℝ) :
    lifts m n Y (hG.α * x1) (hG.α * x2) =
      (Finset.Ico ⌈x1 * (hG.α * F.p n)⌉ ⌈x2 * (hG.α * F.p n)⌉).filter (Lf m n Y) := by
  unfold lifts
  rw [show hG.α * x1 * (F.p n : ℝ) = x1 * (hG.α * F.p n) by ring,
    show hG.α * x2 * (F.p n : ℝ) = x2 * (hG.α * F.p n) by ring]

lemma tendsto_win (hm : ∀ᶠ n in Uf, m n ≠ 0) (Y : (n : ℕ) → Finset (ZMod (F.p n))) {x1 x2 : ℝ}
    (h : x1 ≤ x2) :
    Tendsto (fun n => (((Finset.Ico ⌈x1 * (hG.α * F.p n)⌉ ⌈x2 * (hG.α * F.p n)⌉).filter
      (Lf m n (Y n))).card : ℝ) / (hG.α * F.p n)) Uf (𝓝 (Φ hG m Y x2 - Φ hG m Y x1)) := by
  have := tendsto_lifts m hG hm Y h
  simpa only [lifts_eq] using this

lemma ev_count (hm : ∀ᶠ n in Uf, m n ≠ 0) (Y : (n : ℕ) → Finset (ZMod (F.p n))) {x1 x2 c : ℝ}
    (h : x1 ≤ x2) (hc : c < Φ hG m Y x2 - Φ hG m Y x1) :
    ∀ᶠ n in Uf, c * (hG.α * F.p n) ≤ (((Finset.Ico ⌈x1 * (hG.α * F.p n)⌉ ⌈x2 * (hG.α * F.p n)⌉).filter
      (Lf m n (Y n))).card : ℝ) := by
  have ha := alpha_pos hG
  filter_upwards [(tendsto_win hG m hm Y h).eventually (lt_mem_nhds hc)] with n hn
  have hp := p_pos' (F := F) n
  rw [lt_div_iff₀ (by positivity)] at hn
  exact hn.le

lemma ev_lift (hm : ∀ᶠ n in Uf, m n ≠ 0) (Y : (n : ℕ) → Finset (ZMod (F.p n))) {x1 x2 : ℝ}
    (h : x1 ≤ x2) (hlt : Φ hG m Y x1 < Φ hG m Y x2) :
    ∀ᶠ n in Uf, ∃ N : ℤ, Lf m n (Y n) N ∧ x1 * (hG.α * F.p n) ≤ N ∧ (N : ℝ) < x2 * (hG.α * F.p n) := by
  have ha := alpha_pos hG
  filter_upwards [(tendsto_win hG m hm Y h).eventually (lt_mem_nhds (sub_pos.2 hlt))] with n hn
  have hp := p_pos' (F := F) n
  have hpos : 0 < ((Finset.Ico ⌈x1 * (hG.α * F.p n)⌉ ⌈x2 * (hG.α * F.p n)⌉).filter
      (Lf m n (Y n))).card := by
    by_contra h0; push Not at h0
    rw [Nat.le_zero.1 h0] at hn; simp at hn
  obtain ⟨N, hN⟩ := card_pos.1 hpos
  obtain ⟨hN1, hN2⟩ := mem_filter.1 hN
  obtain ⟨l1, l2⟩ := Finset.mem_Ico.1 hN1
  refine ⟨N, hN2, ?_, Int.lt_ceil.1 l2⟩
  exact (Int.le_ceil _).trans (by exact_mod_cast l1)

lemma div_helper {A K b c : ℝ} (hK : 0 < K) (h : A ≤ b * K + c) : A / K ≤ b + c / K := by
  rw [div_le_iff₀ hK, add_mul, div_mul_cancel₀ _ hK.ne']; exact h

lemma clip_cases {u v η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 2) :
    (u ≤ max u (6 * η) ∧ max u (6 * η) ≤ u + 6 * η ∧ v - 6 * η ≤ min v (2 - 6 * η) ∧
      min v (2 - 6 * η) ≤ v ∧ 6 * η ≤ max u (6 * η) ∧ min v (2 - 6 * η) ≤ 2 - 6 * η) ∧
    (¬ max u (6 * η) ≤ min v (2 - 6 * η) → v - u ≤ 6 * η) := by
  refine ⟨⟨le_max_left _ _, max_le (by linarith) (by linarith), le_min (by linarith) (by linarith),
    min_le_left _ _, le_max_right _ _, min_le_right _ _⟩, fun h => ?_⟩
  rcases le_total u (6 * η) with h1 | h1 <;> rcases le_total v (2 - 6 * η) with h2 | h2
  · rw [max_eq_right h1, min_eq_left h2] at h; linarith
  · rw [max_eq_right h1, min_eq_right h2] at h; linarith
  · rw [max_eq_left h1, min_eq_left h2] at h; linarith
  · rw [max_eq_left h1, min_eq_right h2] at h; linarith

variable (Y1 Y2 Z : (n : ℕ) → Finset (ZMod (F.p n)))

/-- **The limit dichotomy.** -/
theorem fold_core (hm : ∀ᶠ n in Uf, m n ≠ 0) (hsum : ∀ n, ∀ a ∈ Y1 n, ∀ b ∈ Y2 n, a + b ∈ Z n)
    (u1 u2 : ℝ) (hm1 : Φ hG m Y1 (u1 + 2) - Φ hG m Y1 u1 = 1)
    (hs0 : ∀ ε > 0, Φ hG m Y1 (u1 - ε) < Φ hG m Y1 (u1 + ε))
    (hs2 : ∀ ε > 0, Φ hG m Y1 (u1 + 2 - ε) < Φ hG m Y1 (u1 + 2 + ε))
    (hm2 : Φ hG m Y2 (u2 + 2) - Φ hG m Y2 u2 = 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) :
    (∀ u v, 0 ≤ u → u ≤ v → v ≤ 2 →
      (v - u) + (Φ hG m Y2 (u2 + v) - Φ hG m Y2 (u2 + u)) ≤
        (Φ hG m Z (u1 + u2 + v) - Φ hG m Z (u1 + u2 + u)) +
        (Φ hG m Z (u1 + u2 + 2 + v) - Φ hG m Z (u1 + u2 + 2 + u)) + 46 * η) ∨
    (∀ u v, 0 ≤ u → u ≤ v → v ≤ 2 →
      Φ hG m Y1 (u1 + v) - Φ hG m Y1 (u1 + u) ≤ (v - u) * (1 / 2 + 4 * η) + 12 * η ∧
      Φ hG m Y2 (u2 + v) - Φ hG m Y2 (u2 + u) ≤ (v - u) * (1 / 2 + 4 * η) + 12 * η) := by
  have ha := alpha_pos hG
  have hinv : 100 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have eK : ∀ᶠ n in Uf, 10 / η / η ≤ hG.α * F.p n :=
    (tendsto_p.const_mul_atTop ha).eventually_ge_atTop _
  have eK' : ∀ᶠ n in Uf, 10 / η ≤ η * (hG.α * F.p n) := eK.mono fun n hn => by
    have : 10 / η = η * (10 / η / η) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hn hη.le
  have ea0 := ev_lift hG m hm Y1 (x1 := u1 - η) (x2 := u1 + η) (by linarith) (hs0 η hη)
  have ea1 := ev_lift hG m hm Y1 (x1 := u1 + 2 - η) (x2 := u1 + 2 + η) (by linarith) (hs2 η hη)
  have l1 := Φ_lip hG m Y1 hm u1 (u1 + η) (by linarith)
  have l2 := Φ_lip hG m Y1 hm (u1 + 2 - η) (u1 + 2) (by linarith)
  have eX := ev_count hG m hm Y1 (x1 := u1 + η) (x2 := u1 + 2 - η) (c := 1 - 3 * η) (by linarith)
    (by linarith)
  have eY := ev_count hG m hm Y2 (x1 := u2) (x2 := u2 + 2) (c := 1 - η) (by linarith) (by linarith)
  by_cases hgood : ∀ᶠ n in Uf, ∃ a0 a1 : ℤ, Lf m n (Y1 n) a0 ∧ Lf m n (Y1 n) a1 ∧
      (u1 - η) * (hG.α * F.p n) ≤ a0 ∧ (a0 : ℝ) < (u1 + η) * (hG.α * F.p n) ∧
      (u1 + 2 - η) * (hG.α * F.p n) ≤ a1 ∧ (a1 : ℝ) < (u1 + 2 + η) * (hG.α * F.p n) ∧
      ((a1 - a0 : ℤ) : ℝ) - (Esum (Lf m n (Y1 n)) (Lf m n (Y2 n)) a0 a1
        ⌈(u2 - 3 * η) * (hG.α * F.p n)⌉ ⌊(u2 + 2 + 3 * η) * (hG.α * F.p n)⌋).card ≤
        16 * η * (hG.α * F.p n)
  · left
    intro u v hu huv hv
    obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, ctriv⟩ := clip_cases hη hη1 hu huv hv
    set u' := max u (6 * η)
    set v' := min v (2 - 6 * η)
    by_cases hc : u' ≤ v'
    · have t2 := tendsto_win hG m hm Y2 (x1 := u2 + u') (x2 := u2 + v') (by linarith)
      have tS1 := tendsto_win hG m hm Z (x1 := u1 + u2 + u' - η) (x2 := u1 + u2 + v' + 2 * η)
        (by linarith)
      have tS2 := tendsto_win hG m hm Z (x1 := u1 + u2 + 2 + u' - η)
        (x2 := u1 + u2 + 2 + v' + 2 * η) (by linarith)
      have key := le_of_ev hG ((t2.sub tS1).sub tS2) (b := 16 * η - (v' - u')) (c := 1) (by
        filter_upwards [hgood, eK'] with n ⟨a0, a1, ha0, ha1, h0l, h0r, h1l, h1r, hg⟩ hK
        have hp := p_pos' (F := F) n
        have hK0 : 0 < hG.α * F.p n := by positivity
        have hK2 : 2 ≤ η * (hG.α * F.p n) := by
          have : 1000 ≤ 10 / η := by rw [le_div_iff₀ hη]; linarith
          linarith
        have := good_real (PA := Lf m n (Y1 n)) (PB := Lf m n (Y2 n)) (PS := Lf m n (Z n))
          (fun x y hx hy => lf_add m (hsum n) hx hy) hη hη1 hK2 c5 hc c6 ha0 ha1 h0l h0r h1l h1r hg
        rw [← sub_div, ← sub_div]
        exact div_helper hK0 (by linarith))
      -- clipping
      have m1 := Φ_lip hG m Y2 hm (u2 + v') (u2 + v) (by linarith)
      have m2 := Φ_lip hG m Y2 hm (u2 + u) (u2 + u') (by linarith)
      have m3 := Φ_mono hG m Z (show u1 + u2 + v' + 2 * η ≤ u1 + u2 + v + 2 * η by linarith)
      have m4 := Φ_lip hG m Z hm (u1 + u2 + v) (u1 + u2 + v + 2 * η) (by linarith)
      have m5 := Φ_mono hG m Z (show u1 + u2 + u - η ≤ u1 + u2 + u' - η by linarith)
      have m6 := Φ_lip hG m Z hm (u1 + u2 + u - η) (u1 + u2 + u) (by linarith)
      have m7 := Φ_mono hG m Z (show u1 + u2 + 2 + v' + 2 * η ≤ u1 + u2 + 2 + v + 2 * η by linarith)
      have m8 := Φ_lip hG m Z hm (u1 + u2 + 2 + v) (u1 + u2 + 2 + v + 2 * η) (by linarith)
      have m9 := Φ_mono hG m Z (show u1 + u2 + 2 + u - η ≤ u1 + u2 + 2 + u' - η by linarith)
      have m10 := Φ_lip hG m Z hm (u1 + u2 + 2 + u - η) (u1 + u2 + 2 + u) (by linarith)
      linarith
    · have hvu := ctriv hc
      have m1 := Φ_lip hG m Y2 hm (u2 + u) (u2 + v) (by linarith)
      have m2 := Φ_mono hG m Z (show u1 + u2 + u ≤ u1 + u2 + v by linarith)
      have m3 := Φ_mono hG m Z (show u1 + u2 + 2 + u ≤ u1 + u2 + 2 + v by linarith)
      linarith
  · right
    have hbad := (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 hgood
    intro u v hu huv hv
    obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, ctriv⟩ := clip_cases hη hη1 hu huv hv
    set u' := max u (6 * η)
    set v' := min v (2 - 6 * η)
    have hpos : 0 ≤ (v - u) * (1 / 2 + 4 * η) := mul_nonneg (by linarith) (by linarith)
    by_cases hc : u' ≤ v'
    · have ev := (hbad.and (ea0.and (ea1.and (eX.and (eY.and eK'))))).mono
        fun n ⟨hb, ⟨a0, ha0, h0l, h0r⟩, ⟨a1, ha1, h1l, h1r⟩, hX, hY, hK⟩ => by
        have hb' : 16 * η * (hG.α * F.p n) < ((a1 - a0 : ℤ) : ℝ) -
            (Esum (Lf m n (Y1 n)) (Lf m n (Y2 n)) a0 a1 ⌈(u2 - 3 * η) * (hG.α * F.p n)⌉
              ⌊(u2 + 2 + 3 * η) * (hG.α * F.p n)⌋).card := by
          by_contra hle; push Not at hle
          exact hb ⟨a0, a1, ha0, ha1, h0l, h0r, h1l, h1r, hle⟩
        exact bad_real (PA := Lf m n (Y1 n)) (PB := Lf m n (Y2 n)) hη hη1 hK ha0 h0l h0r h1l h1r
          hb' hX hY c5 hc c6
      have hp' : ∀ n, 0 < hG.α * F.p n := fun n => by have := p_pos' (F := F) n; positivity
      have kA := le_of_ev hG (tendsto_win hG m hm Y1 (x1 := u1 + u') (x2 := u1 + v') (by linarith))
        (b := (v' - u') * (1 / 2 + 4 * η)) (c := (1 + 6 / η) * (1 / 2 + 4 * η))
        (ev.mono fun n hn => div_helper (hp' n) (by linarith [hn.1]))
      have kB := le_of_ev hG (tendsto_win hG m hm Y2 (x1 := u2 + u') (x2 := u2 + v') (by linarith))
        (b := (v' - u') * (1 / 2 + 4 * η)) (c := (1 + 6 / η) * (1 / 2 + 4 * η))
        (ev.mono fun n hn => div_helper (hp' n) (by linarith [hn.2]))
      have hmul : (v' - u') * (1 / 2 + 4 * η) ≤ (v - u) * (1 / 2 + 4 * η) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have a1' := Φ_lip hG m Y1 hm (u1 + v') (u1 + v) (by linarith)
      have a2' := Φ_lip hG m Y1 hm (u1 + u) (u1 + u') (by linarith)
      have b1' := Φ_lip hG m Y2 hm (u2 + v') (u2 + v) (by linarith)
      have b2' := Φ_lip hG m Y2 hm (u2 + u) (u2 + u') (by linarith)
      constructor <;> linarith
    · have hvu := ctriv hc
      have a1' := Φ_lip hG m Y1 hm (u1 + u) (u1 + v) (by linarith)
      have b1' := Φ_lip hG m Y2 hm (u2 + u) (u2 + v) (by linarith)
      constructor <;> linarith

/-- **(pc1) from a gap.** -/
theorem pc1_of_core (hm : ∀ᶠ n in Uf, m n ≠ 0) (hsum : ∀ n, ∀ a ∈ Y1 n, ∀ b ∈ Y2 n, a + b ∈ Z n)
    (u1 u2 : ℝ) (hm1 : Φ hG m Y1 (u1 + 2) - Φ hG m Y1 u1 = 1)
    (hs0 : ∀ ε > 0, Φ hG m Y1 (u1 - ε) < Φ hG m Y1 (u1 + ε))
    (hs2 : ∀ ε > 0, Φ hG m Y1 (u1 + 2 - ε) < Φ hG m Y1 (u1 + 2 + ε))
    (hm2 : Φ hG m Y2 (u2 + 2) - Φ hG m Y2 u2 = 1) {t g : ℝ} (ht : 0 ≤ t) (hg : 0 < g)
    (htg : t + g ≤ 2)
    (hgap : Φ hG m Y1 (u1 + (t + g)) = Φ hG m Y1 (u1 + t) ∨
      Φ hG m Y2 (u2 + (t + g)) = Φ hG m Y2 (u2 + t)) :
    ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2 →
      (v - u) + (Φ hG m Y2 (u2 + v) - Φ hG m Y2 (u2 + u)) ≤
        (Φ hG m Z (u1 + u2 + v) - Φ hG m Z (u1 + u2 + u)) +
        (Φ hG m Z (u1 + u2 + 2 + v) - Φ hG m Z (u1 + u2 + 2 + u)) := by
  intro u v hu huv hv
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := min (min (1 / 100) (g / 128)) (ε / 46)
  have hη : 0 < η := lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  have hη1 : η ≤ 1 / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have hηg : η ≤ g / 128 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η ≤ ε / 46 := min_le_right _ _
  rcases fold_core hG m Y1 Y2 Z hm hsum u1 u2 hm1 hs0 hs2 hm2 hη hη1 with h | h
  · have := h u v hu huv hv; linarith
  · exfalso
    have hgη : 0 ≤ g * η := mul_nonneg hg.le hη.le
    rcases hgap with e | e
    · obtain ⟨k1, -⟩ := h 0 t le_rfl ht (by linarith)
      obtain ⟨k2, -⟩ := h (t + g) 2 (by linarith) htg le_rfl
      rw [add_zero] at k1
      linarith
    · obtain ⟨-, k1⟩ := h 0 t le_rfl ht (by linarith)
      obtain ⟨-, k2⟩ := h (t + g) 2 (by linarith) htg le_rfl
      rw [add_zero] at k1
      linarith

end BridgePlan.Above.Fold
