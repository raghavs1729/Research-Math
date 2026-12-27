import P.Bridge.Windows.AboveRestart

/-!
# Above four: the restart step (finite part)

`restart_step`: at a fixed small `ε`, eventually the retained parts `A_ε`, `B_ε` (points with a lift
within `ε` of the arcs of `A`, `B`) form with `C' = -(ℤ/p ∖ (A_ε + B_ε))` an admissible trio of smaller
excess; it is solved, and its common difference `d` puts all but `ε α p` points of `A` and of `B` on
arcs of length `σ - 1 + 7ε` in the coordinates of `d⁻¹`.
-/

open Finset Filter Topology Set
open scoped Pointwise

namespace BridgePlan.Above

open LowDensity Windows

variable {F : FailSeq} (hG : GoodLimit F)

open Classical in
lemma card_sdiff_filter_le (m : (n : ℕ) → ZMod (F.p n)) (n : ℕ) (Y : Finset (ZMod (F.p n)))
    {t w : ℝ} (hw : t ≤ w) (hw1 : w ≤ t + 1) :
    ((Y \ Y.filter (fun x => ∃ j : ℤ, t ≤ ph m n x + j ∧ ph m n x + j < w)).card : ℤ) ≤
      cnt m n Y (t + 1) - cnt m n Y w := by
  rw [cnt_sub, card_eq_sum_ones, Nat.cast_sum]
  calc ∑ x ∈ Y \ Y.filter (fun x => ∃ j : ℤ, t ≤ ph m n x + j ∧ ph m n x + j < w), ((1 : ℕ) : ℤ)
      ≤ ∑ x ∈ Y \ Y.filter (fun x => ∃ j : ℤ, t ≤ ph m n x + j ∧ ph m n x + j < w), cw m n x w (t + 1) := by
        refine sum_le_sum fun x hx => ?_
        rw [Finset.mem_sdiff, mem_filter] at hx
        have hn : ¬ (∃ j : ℤ, t ≤ ph m n x + j ∧ ph m n x + j < w) := fun h => hx.2 ⟨hx.1, h⟩
        push Not at hn
        have h1 : t ≤ ph m n x + ⌈t - ph m n x⌉ := by linarith [Int.le_ceil (t - ph m n x)]
        have h2 : ph m n x + ⌈t - ph m n x⌉ < t + 1 := by linarith [Int.ceil_lt_add_one (t - ph m n x)]
        simpa using one_le_cw n x ⌈t - ph m n x⌉ (hn _ h1) h2
    _ ≤ ∑ x ∈ Y, cw m n x w (t + 1) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun x _ _ => cw_nonneg m n x (by linarith)

lemma card_add_le_cnt (m : (n : ℕ) → ZMod (F.p n)) (n : ℕ) (X Y Z : Finset (ZMod (F.p n)))
    (hXYZ : X + Y ⊆ Z) {tX wX tY wY : ℝ} (hle : tX + tY ≤ wX + wY)
    (hX : ∀ x ∈ X, ∃ j : ℤ, tX ≤ ph m n x + j ∧ ph m n x + j < wX)
    (hY : ∀ y ∈ Y, ∃ j : ℤ, tY ≤ ph m n y + j ∧ ph m n y + j < wY) :
    ((X + Y).card : ℤ) ≤ cnt m n Z (wX + wY) - cnt m n Z (tX + tY) := by
  rw [cnt_sub, card_eq_sum_ones, Nat.cast_sum]
  calc ∑ s ∈ X + Y, ((1 : ℕ) : ℤ) ≤ ∑ s ∈ X + Y, cw m n s (tX + tY) (wX + wY) := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
        obtain ⟨j, hj1, hj2⟩ := hX x hx
        obtain ⟨j', hj1', hj2'⟩ := hY y hy
        obtain ⟨k, hk⟩ := ph_add m n x y
        simpa using one_le_cw n (x + y) (j + j' - k) (by rw [hk]; push_cast; linarith)
          (by rw [hk]; push_cast; linarith)
    _ ≤ ∑ s ∈ Z, cw m n s (tX + tY) (wX + wY) :=
        sum_le_sum_of_subset_of_nonneg hXYZ fun s _ _ => cw_nonneg m n s hle

open Classical in
set_option maxHeartbeats 1600000 in
/-- **The restart step.** -/
theorem restart_step (m : (n : ℕ) → ZMod (F.p n)) (hm : ∀ᶠ n in Uf, m n ≠ 0)
    (cA cB a b σ ε : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hσ3 : σ < 3) (hL4 : 4 < 1 / hG.α)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hεσ : ε ≤ (3 - σ) / 40) (hεD : ε ≤ (1 / hG.α - a - b) / 8)
    (hεL : ε ≤ (1 / hG.α - 2 * σ + 2) / 40)
    (hAm : Φ hG m F.A (cA + a) - Φ hG m F.A cA = 1)
    (hBm : Φ hG m F.B (cB + b) - Φ hG m F.B cB = 1)
    (hσ : Φ hG m (fun n => F.A n + F.B n) (cA + cB + (a + b)) -
      Φ hG m (fun n => F.A n + F.B n) (cA + cB) = σ) :
    ∀ᶠ n in Uf, ∃ d : ZMod (F.p n), d ≠ 0 ∧ ∃ PA PB : ℝ, (0 ≤ PA ∧ PA ≤ 1 / hG.α) ∧
      (0 ≤ PB ∧ PB ≤ 1 / hG.α) ∧
      (badCount d⁻¹ (F.A n) hG.α PA (σ - 1 + 7 * ε) : ℝ) ≤ ε * (hG.α * F.p n) ∧
      (badCount d⁻¹ (F.B n) hG.α PB (σ - 1 + 7 * ε) : ℝ) ≤ ε * (hG.α * F.p n) := by
  have ha := alpha_pos hG
  set L := 1 / hG.α with hL
  have hLα : hG.α * L = 1 := by rw [hL]; field_simp
  set S : (n : ℕ) → Finset (ZMod (F.p n)) := fun n => F.A n + F.B n
  -- eventual facts
  have E1 : ∀ᶠ n in Uf, ((cnt m n (F.A n) (hG.α * (cA - ε + L)) -
      cnt m n (F.A n) (hG.α * (cA + a + ε)) : ℤ) : ℝ) < ε * (hG.α * F.p n) := by
    apply eventually_cnt_lt hG m F.A
    have hper := Φ_per hG m F.A 1 (by rw [one_mul]; exact hG.sizeA) (cA - ε)
    have h1 := Φ_mono hG m F.A (show cA - ε ≤ cA by linarith)
    have h2 := Φ_mono hG m F.A (show cA + a ≤ cA + a + ε by linarith)
    linarith
  have E2 : ∀ᶠ n in Uf, ((cnt m n (F.B n) (hG.α * (cB - ε + L)) -
      cnt m n (F.B n) (hG.α * (cB + b + ε)) : ℤ) : ℝ) < ε * (hG.α * F.p n) := by
    apply eventually_cnt_lt hG m F.B
    have hper := Φ_per hG m F.B 1 (by rw [one_mul]; exact hG.sizeB) (cB - ε)
    have h1 := Φ_mono hG m F.B (show cB - ε ≤ cB by linarith)
    have h2 := Φ_mono hG m F.B (show cB + b ≤ cB + b + ε by linarith)
    linarith
  have E3 : ∀ᶠ n in Uf, ((cnt m n (S n) (hG.α * (cA + cB + (a + b) + 2 * ε)) -
      cnt m n (S n) (hG.α * (cA + cB - 2 * ε)) : ℤ) : ℝ) < (σ + 5 * ε) * (hG.α * F.p n) := by
    apply eventually_cnt_lt hG m S
    have l1 := Φ_lip hG m S hm (cA + cB + (a + b)) (cA + cB + (a + b) + 2 * ε) (by linarith)
    have l2 := Φ_lip hG m S hm (cA + cB - 2 * ε) (cA + cB) (by linarith)
    linarith
  have E4 : ∀ᶠ n in Uf, (1 - ε) * (hG.α * F.p n) < (F.A n).card := by
    have := hG.sizeA.eventually (lt_mem_nhds (show (1 - ε) * hG.α < hG.α by nlinarith))
    filter_upwards [this] with n hn
    have hp := p_pos' (F := F) n
    rw [lt_div_iff₀ hp] at hn; linarith
  have E5 : ∀ᶠ n in Uf, (1 - ε) * (hG.α * F.p n) < (F.B n).card := by
    have := hG.sizeB.eventually (lt_mem_nhds (show (1 - ε) * hG.α < hG.α by nlinarith))
    filter_upwards [this] with n hn
    have hp := p_pos' (F := F) n
    rw [lt_div_iff₀ hp] at hn; linarith
  have E6 : ∀ᶠ n in Uf, (1 - ε) * (hG.α * F.p n) < (F.r n : ℝ) + 3 := by
    have := hG.ratio.eventually (lt_mem_nhds (show (1 - ε) * hG.α < hG.α by nlinarith))
    filter_upwards [this] with n hn
    have hp := p_pos' (F := F) n
    rw [lt_div_iff₀ hp] at hn; linarith
  have hk1 : 0 < (3 - σ - 11 * ε) * hG.α := mul_pos (by linarith) ha
  have hk2 : 0 < 1 - hG.α * (2 * σ - 2 + 14 * ε) := by
    have : 2 * σ - 2 + 14 * ε < L := by linarith
    have := mul_lt_mul_of_pos_left this ha
    linarith
  have E7 : ∀ᶠ n in Uf, 10 / ((3 - σ - 11 * ε) * hG.α) + 10 / (1 - hG.α * (2 * σ - 2 + 14 * ε)) <
      F.p n := eventually_p_gt _
  filter_upwards [E1, E2, E3, E4, E5, E6, E7, hm] with n e1 e2 e3 e4 e5 e6 e7 hmn
  letI := F.fact n
  have hp := p_pos' (F := F) n
  have hp1 : 10 ≤ (3 - σ - 11 * ε) * hG.α * F.p n := by
    have := (div_lt_iff₀ hk1).1 (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) e7)
    linarith
  have hp2 : 10 ≤ (1 - hG.α * (2 * σ - 2 + 14 * ε)) * F.p n := by
    have := (div_lt_iff₀ hk2).1 (lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) e7)
    linarith
  -- retained parts
  set Aε := (F.A n).filter (fun x => ∃ j : ℤ, hG.α * (cA - ε) ≤ ph m n x + j ∧
    ph m n x + j < hG.α * (cA + a + ε)) with hAε
  set Bε := (F.B n).filter (fun x => ∃ j : ℤ, hG.α * (cB - ε) ≤ ph m n x + j ∧
    ph m n x + j < hG.α * (cB + b + ε)) with hBε
  have eA : hG.α * (cA - ε + L) = hG.α * (cA - ε) + 1 := by rw [mul_add, hLα]
  have eB : hG.α * (cB - ε + L) = hG.α * (cB - ε) + 1 := by rw [mul_add, hLα]
  have dA := card_sdiff_filter_le m n (F.A n) (t := hG.α * (cA - ε)) (w := hG.α * (cA + a + ε))
    (by nlinarith) (by nlinarith)
  have dB := card_sdiff_filter_le m n (F.B n) (t := hG.α * (cB - ε)) (w := hG.α * (cB + b + ε))
    (by nlinarith) (by nlinarith)
  rw [← eA] at dA; rw [← eB] at dB
  have dA' : (((F.A n) \ Aε).card : ℝ) < ε * (hG.α * F.p n) := by
    have : ((((F.A n) \ Aε).card : ℤ) : ℝ) ≤ ((cnt m n (F.A n) (hG.α * (cA - ε + L)) -
      cnt m n (F.A n) (hG.α * (cA + a + ε)) : ℤ) : ℝ) := by exact_mod_cast dA
    push_cast at this e1 ⊢; linarith
  have dB' : (((F.B n) \ Bε).card : ℝ) < ε * (hG.α * F.p n) := by
    have : ((((F.B n) \ Bε).card : ℤ) : ℝ) ≤ ((cnt m n (F.B n) (hG.α * (cB - ε + L)) -
      cnt m n (F.B n) (hG.α * (cB + b + ε)) : ℤ) : ℝ) := by exact_mod_cast dB
    push_cast at this e2 ⊢; linarith
  have cA' : ((F.A n).card : ℝ) = Aε.card + ((F.A n) \ Aε).card := by
    rw [← Nat.cast_add, add_comm, card_sdiff_add_card_eq_card (filter_subset _ _)]
  have cB' : ((F.B n).card : ℝ) = Bε.card + ((F.B n) \ Bε).card := by
    rw [← Nat.cast_add, add_comm, card_sdiff_add_card_eq_card (filter_subset _ _)]
  have hAεc : (1 - 2 * ε) * (hG.α * F.p n) < Aε.card := by nlinarith
  have hBεc : (1 - 2 * ε) * (hG.α * F.p n) < Bε.card := by nlinarith
  -- the sumset of the retained parts
  have hsum := card_add_le_cnt m n Aε Bε (S n) (add_subset_add (filter_subset _ _) (filter_subset _ _))
    (tX := hG.α * (cA - ε)) (wX := hG.α * (cA + a + ε)) (tY := hG.α * (cB - ε))
    (wY := hG.α * (cB + b + ε)) (by nlinarith)
    (fun x hx => (mem_filter.1 hx).2) (fun y hy => (mem_filter.1 hy).2)
  rw [show hG.α * (cA + a + ε) + hG.α * (cB + b + ε) = hG.α * (cA + cB + (a + b) + 2 * ε) by ring,
    show hG.α * (cA - ε) + hG.α * (cB - ε) = hG.α * (cA + cB - 2 * ε) by ring] at hsum
  have hsum' : ((Aε + Bε).card : ℝ) < (σ + 5 * ε) * (hG.α * F.p n) := by
    have : (((Aε + Bε).card : ℤ) : ℝ) ≤ ((cnt m n (S n) (hG.α * (cA + cB + (a + b) + 2 * ε)) -
      cnt m n (S n) (hG.α * (cA + cB - 2 * ε)) : ℤ) : ℝ) := by exact_mod_cast hsum
    push_cast at this e3 ⊢; linarith
  -- the new trio
  set C' : Finset (ZMod (F.p n)) := ((Aε + Bε)ᶜ).image (fun x => -x) with hC'
  have hC'c : (C'.card : ℝ) = F.p n - (Aε + Bε).card := by
    rw [hC', Finset.card_image_of_injective _ neg_injective, card_compl, ZMod.card, Nat.cast_sub]
    calc (Aε + Bε).card ≤ (Finset.univ : Finset (ZMod (F.p n))).card := card_le_univ _
      _ = F.p n := by rw [card_univ, ZMod.card]
  have hr' : (trioR Aε Bε C' : ℝ) = (Aε + Bε).card - Aε.card - Bε.card := by
    unfold trioR; push_cast; rw [hC'c]; ring
  have hav : Avoids Aε Bε C' := by
    intro x hx y hy c hc h0
    rw [hC', Finset.mem_image] at hc
    obtain ⟨z, hz, rfl⟩ := hc
    rw [Finset.mem_compl] at hz
    apply hz
    rw [show z = x + y by linear_combination -h0]
    exact add_mem_add hx hy
  have hrF : (F.r n : ℝ) = trioR (F.A n) (F.B n) (F.C n) := rfl
  have hlt : trioR Aε Bε C' < trioR (F.A n) (F.B n) (F.C n) := by
    have : (trioR Aε Bε C' : ℝ) < trioR (F.A n) (F.B n) (F.C n) := by
      rw [hr', ← hrF]; nlinarith
    exact_mod_cast this
  have hAne : Aε.Nonempty := by
    rw [← card_pos]; have : (0 : ℝ) < Aε.card := by nlinarith
    exact_mod_cast this
  have hBne : Bε.Nonempty := by
    rw [← card_pos]; have : (0 : ℝ) < Bε.card := by nlinarith
    exact_mod_cast this
  have hσL : hG.α * (σ + 5 * ε) < 1 := by
    have := mul_lt_mul_of_pos_left (show σ + 5 * ε < L by linarith) ha; linarith
  have hCne : C'.Nonempty := by
    rw [← card_pos]; have : (0 : ℝ) < C'.card := by rw [hC'c]; nlinarith
    exact_mod_cast this
  have hadm : Admissible Aε Bε C' := by
    apply admissible_of hAne hBne hCne hav
    · have : (trioR Aε Bε C' : ℝ) + 4 ≤ Aε.card := by rw [hr']; nlinarith
      exact_mod_cast this
    · have : (trioR Aε Bε C' : ℝ) + 4 ≤ Bε.card := by rw [hr']; nlinarith
      exact_mod_cast this
    · have : (trioR Aε Bε C' : ℝ) + 4 ≤ C'.card := by rw [hr', hC'c]; nlinarith
      exact_mod_cast this
  obtain ⟨d, hd, hcA, hcB, -⟩ := solved_of_lt (F.extremal n) hadm hlt
  -- positions in the coordinates of `d⁻¹`
  have posit : ∀ (Y Yε : Finset (ZMod (F.p n))), Yε ⊆ Y → (Y \ Yε).card < ε * (hG.α * F.p n) →
      CoveredBy d (Yε.card + trioR Aε Bε C' + 1) Yε →
      ((Yε.card : ℝ) + trioR Aε Bε C' ≤ (σ - 1 + 7 * ε) * (hG.α * F.p n)) →
      ∃ P : ℝ, (0 ≤ P ∧ P ≤ L) ∧
        (badCount d⁻¹ Y hG.α P (σ - 1 + 7 * ε) : ℝ) ≤ ε * (hG.α * F.p n) := by
    intro Y Yε hsub hbad hcov hlen
    obtain ⟨a0, N, hN, hYε⟩ := hcov
    refine ⟨ph1 d⁻¹ a0 / hG.α, ⟨div_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) ha.le, ?_⟩, ?_⟩
    · rw [hL]; apply div_le_div_of_nonneg_right _ ha.le
      rw [ph1, div_le_one hp]
      haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
      exact_mod_cast (ZMod.val_lt _).le
    · have := badCount_le_of_subset d⁻¹ Y Yε hG.α (ph1 d⁻¹ a0 / hG.α) (σ - 1 + 7 * ε) (by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hYε hx)
        rw [Finset.mem_range] at hi
        obtain ⟨j, hj⟩ := lift_prog d a0 hd i
        refine ⟨j, ?_, ?_⟩
        · rw [hj]; apply div_le_div_of_nonneg_right _ ha.le
          have : (0 : ℝ) ≤ i / F.p n := div_nonneg (Nat.cast_nonneg _) hp.le
          linarith
        · rw [hj, add_div]
          have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
          have hN' : (N : ℝ) ≤ Yε.card + trioR Aε Bε C' + 1 := by exact_mod_cast hN
          have : (i : ℝ) / F.p n / hG.α ≤ σ - 1 + 7 * ε := by
            rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
          linarith)
      have h2 : ((Y \ Yε).card : ℝ) < ε * (hG.α * F.p n) := hbad
      have h3 : (badCount d⁻¹ Y hG.α (ph1 d⁻¹ a0 / hG.α) (σ - 1 + 7 * ε) : ℝ) ≤ (Y \ Yε).card := by
        exact_mod_cast this
      linarith
  obtain ⟨PA, hPA, hbA⟩ := posit (F.A n) Aε (filter_subset _ _) dA' hcA (by rw [hr']; nlinarith)
  obtain ⟨PB, hPB, hbB⟩ := posit (F.B n) Bε (filter_subset _ _) dB' hcB (by rw [hr']; nlinarith)
  exact ⟨d, hd, PA, PB, hPA, hPB, hbA, hbB⟩

end BridgePlan.Above
