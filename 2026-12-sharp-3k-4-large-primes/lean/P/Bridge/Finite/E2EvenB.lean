import P.Bridge.Finite.E2EvenBasic

/-! # Lemma E2, Step 4(b): `q` even, `α < m − 1` gives `ρ₁(B) ≤ 3` -/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E2P

variable {m α q : ℤ} {W : Finset ℤ} (h : E2P m α q W)
include h

theorem even_b (hev : q % 2 = 0) (hαq : 2 * α = q + m) (hαm : α < m - 1) : zruns W 1 ≤ 3 := by
  have hm := h.hm; have hevm := h.even; have hq1 := h.q1; have hq2 := h.q2
  obtain ⟨hq, hβ1, hβW, hrefl⟩ := h.even_data hev hαq
  set β := α - m / 2 with hβ
  have hout := fun {H w : ℤ} (hH : H ∉ W.erase α + W) (hw : w ∈ W) (h0 : 0 ≤ H - w)
    (h1 : H - w ≤ m - 1) => h.even_out hev hαq hH hw h0 h1
  have hsr := fun {s : ℤ} (h0 : 0 ≤ s) (hs : s ≤ q) (hsb : s ≠ β) => h.srefl_even hev hαq h0 hs hsb
  -- output helpers
  have outLow : ∀ {H w : ℤ}, H ∉ W.erase α + W → w ∈ W → 0 ≤ H - w → H - w ≤ m - 1 →
      0 ≤ q - H + w → q - H + w ≤ m - 1 → q - H + w ∈ W ∨ q - H + w = β := by
    intro H w hH hw h0 h1 h2 h3
    rcases hout hH hw h0 h1 with e | e
    · left; rwa [inR_lt h2 (by omega)] at e
    · right; rwa [Int.emod_eq_of_lt h2 (by omega)] at e
  have outNeg : ∀ {H w : ℤ}, H ∉ W.erase α + W → w ∈ W → 0 ≤ H - w → H - w ≤ m - 1 →
      -m ≤ q - H + w → q - H + w < 0 → q - H + w + m ∈ W := by
    intro H w hH hw h0 h1 h2 h3
    rcases hout hH hw h0 h1 with e | e
    · rwa [inR_neg h2 h3] at e
    · exfalso
      rw [show q - H + w = (q - H + w + m) + (-1) * m by ring, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)] at e
      -- `q − H + w + m = β < q`, impossible since then `H − w > m − 1`… check bounds
      omega
  -- `q + 1 ∉ W`, and `m − 1` is outer
  have hqp1 : q + 1 ∉ W := by
    have := (hrefl (m - 1) (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
      (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)).1
      ((inR_lt (by omega) (by omega)).2 h.hm1)
    rwa [inR_neg (by omega) (by omega), show q - (m - 1) + m = q + 1 by ring] at this
  have hF : (W.filter (q < ·)).Nonempty := ⟨m - 1, mem_filter.2 ⟨h.hm1, by omega⟩⟩
  set z := (W.filter (q < ·)).min' hF with hz
  have hzF := min'_mem _ hF
  rw [← hz, mem_filter] at hzF
  have hzmin : ∀ w ∈ W, q < w → z ≤ w := fun w hw h1 => by
    have := min'_le (W.filter (q < ·)) w (mem_filter.2 ⟨hw, h1⟩); rwa [← hz] at this
  have hz2 : q + 2 ≤ z := by
    rcases (show z = q + 1 ∨ q + 2 ≤ z by omega) with e | e
    · exact absurd (e ▸ hzF.1) hqp1
    · exact e
  have hzm : z ≤ m - 1 := hzmin _ h.hm1 (by omega)
  have hzgap : ∀ t, q < t → t < z → t ∉ W := fun t h1 h2 ht => by have := hzmin t ht h1; omega
  have hout1 : q + 1 ∉ W.erase α + W := by
    intro hT
    have hH := (h.hole1 (q + 1) (by omega) (by omega) hqp1 (by omega)).1 hT
    have := outNeg hH hzF.1 (by omega) (by omega) (by omega) (by omega)
    exact hzgap (z - 1) (by omega) (by omega) (by rwa [show q - (q + 1 + m) + z + m = z - 1 by ring] at this)
  have down : ∀ w ∈ W, 0 < w → w < q → w - 1 ∈ W ∨ w - 1 = β := by
    intro w hw h1 h2
    have := outLow hout1 hw (by omega) (by omega) (by omega) (by omega)
    rwa [show q - (q + 1) + w = w - 1 by ring] at this
  -- `1`'s choice
  have hqm1 : q - 1 ∉ W := by
    have := (hsr (s := 1) (by norm_num) (by omega) (fun e => hβW (e ▸ h.h1))).1 h.h1; exact this
  rw [zruns_split W q h.q_notin]
  by_cases hT1 : q - 1 ∈ W.erase α + W
  · -- `1` outer
    have hH := (h.hole1 (q - 1) (by omega) (by omega) hqm1 (by omega)).1 hT1
    have up : ∀ w ∈ W, q < w → w < m → w + 1 ∈ W := by
      intro w hw h1 h2
      rcases (show w + 1 = m ∨ w + 1 < m by omega) with e | e
      · rw [e]; exact h.hmm
      · have := outNeg hH hw (by omega) (by omega) (by omega) (by omega)
        rwa [show q - (q - 1 + m) + w + m = w + 1 by ring] at this
    have hlo : zruns (W.filter (· < q)) 1 ≤ ({0, β + 1} : Finset ℤ).card := by
      apply zruns_le_card_starts
      intro w hw hn
      rw [mem_filter] at hw
      have hw0 := (h.mem_le hw.1).1
      by_contra hc
      simp only [mem_insert, mem_singleton, not_or] at hc
      rcases down w hw.1 (by omega) hw.2 with e | e
      · exact hn (mem_filter.2 ⟨e, by omega⟩)
      · omega
    have hhi : zruns (W.filter (q < ·)) 1 ≤ ({m} : Finset ℤ).card := by
      apply zruns_le_of_ends
      intro w hw hn
      rw [mem_filter] at hw
      have hwm := (h.mem_le hw.1).2
      by_contra hc
      simp only [mem_singleton] at hc
      exact hn (mem_filter.2 ⟨up w hw.1 hw.2 (by omega), by omega⟩)
    have := card_le_two (a := (0 : ℤ)) (b := β + 1)
    simp only [card_singleton] at hhi
    omega
  -- `1` inner
  have upLow : ∀ w ∈ W, 0 ≤ w → w ≤ q - 2 → w + 1 ∈ W ∨ w + 1 = β := by
    intro w hw h1 h2
    have := outLow hT1 hw (by omega) (by omega) (by omega) (by omega)
    rwa [show q - (q - 1) + w = w + 1 by ring] at this
  have hlowI : ∀ t, 0 ≤ t → t ≤ β - 1 → t ∈ W := by
    apply Icc_sub_of_up W 0 (β - 1) h.h0
    intro w hw h1 h2
    rcases upLow w hw h1 (by omega) with e | e
    · exact e
    · omega
  have hmidI : ∀ t, β ≤ t → t ≤ q → t ∉ W := by
    intro t h1 h2
    rcases lt_or_eq_of_le h1 with h1 | e
    · have := hlowI (q - t) (by omega) (by omega)
      exact (hsr (s := q - t) (by omega) (by omega) (by omega)).1 this
        |> fun h' => by rwa [show q - (q - t) = t by ring] at h'
    · rw [← e]; exact hβW
  have hβ2 : 2 ≤ β := by
    by_contra hc; exact hmidI 1 (by omega) (by omega) h.h1
  -- `2` is outer
  have hq2T : q - 2 ∈ W.erase α + W := by
    have := h.sum_mem (hlowI (β - 1) (by omega) le_rfl) (hlowI (β - 1) (by omega) le_rfl) (by omega)
    rwa [show β - 1 + (β - 1) = q - 2 by omega] at this
  have hH2 := (h.hole1 (q - 2) (by omega) (by omega) (hmidI (q - 2) (by omega) (by omega))
    (by omega)).1 hq2T
  have up2 : ∀ w ∈ W, q < w → w ≤ m - 2 → w + 2 ∈ W := by
    intro w hw h1 h2
    rcases (show w + 2 = m ∨ w + 2 < m by omega) with e | e
    · rw [e]; exact h.hmm
    · have := outNeg hH2 hw (by omega) (by omega) (by omega) (by omega)
      rwa [show q - (q - 2 + m) + w + m = w + 2 by ring] at this
  -- the high part is `[z, m]`
  have hhigh : ∀ t, z ≤ t → t ≤ m → t ∈ W := by
    by_cases hzα : z = α
    · -- counting
      have hsub : W ⊆ Icc 0 (β - 1) ∪ (W.filter (α ≤ ·)) := by
        intro w hw
        have hwb := h.mem_le hw
        rcases lt_or_ge w β with e | e
        · exact mem_union_left _ (mem_Icc.2 ⟨hwb.1, by omega⟩)
        · refine mem_union_right _ (mem_filter.2 ⟨hw, ?_⟩)
          by_contra hc
          rcases le_or_gt w q with e2 | e2
          · exact hmidI w e e2 hw
          · exact hzgap w e2 (by omega) hw
      have hc1 := card_le_card hsub
      have hc2 := card_union_le (Icc 0 (β - 1)) (W.filter (α ≤ ·))
      rw [Int.card_Icc] at hc2
      have hc3 : (W.filter (α ≤ ·)) ⊆ Icc α m := by
        intro w hw; rw [mem_filter] at hw; exact mem_Icc.2 ⟨hw.2, (h.mem_le hw.1).2⟩
      have hc4 : W.filter (α ≤ ·) = Icc α m := by
        apply eq_of_subset_of_card_le hc3
        rw [Int.card_Icc]; have := h.card; omega
      intro t h1 h2
      have : t ∈ W.filter (α ≤ ·) := by rw [hc4]; exact mem_Icc.2 ⟨by omega, h2⟩
      exact (mem_filter.1 this).1
    · -- `z` has a choice, which is outer
      have hzβ : z ≠ β := by omega
      have hr := (hrefl z (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact hzα)
        (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact hzβ)).1
        ((inR_lt (by omega) (by omega)).2 hzF.1)
      rw [inR_neg (by omega) (by omega)] at hr
      have hT : q - z + m + m ∈ W.erase α + W := by
        by_contra hc
        have := outNeg hc h.hm1 (by omega) (by omega) (by omega) (by omega)
        exact hzgap (z - 1) (by omega) (by omega)
          (by rwa [show q - (q - z + m + m) + (m - 1) + m = z - 1 by ring] at this)
      have hH : q - z + m ∉ W.erase α + W := fun h' =>
        (h.hole1 (q - z + m) (by omega) (by omega) hr (by omega)).1 h' hT
      have hz1 : z + 1 ∈ W := by
        rcases (show z + 1 = m ∨ z + 1 < m by omega) with e | e
        · rw [e]; exact h.hmm
        · have := outNeg hH h.h1 (by omega) (by omega) (by omega) (by omega)
          rwa [show q - (q - z + m) + 1 + m = z + 1 by ring] at this
      intro t h1 h2
      obtain ⟨n, hn⟩ : ∃ n : ℕ, t - z = n := ⟨(t - z).toNat, by omega⟩
      induction n using Nat.strong_induction_on generalizing t with
      | _ n ih =>
        rcases (show t = z ∨ t = z + 1 ∨ z + 2 ≤ t by omega) with e | e | e
        · rw [e]; exact hzF.1
        · rw [e]; exact hz1
        · have := ih (n - 2) (by omega) (t - 2) (by omega) (by omega) (by omega)
          have := up2 (t - 2) this (by omega) (by omega)
          rwa [show t - 2 + 2 = t by ring] at this
  have hlo : zruns (W.filter (· < q)) 1 ≤ ({0} : Finset ℤ).card := by
    apply zruns_le_card_starts
    intro w hw hn
    rw [mem_filter] at hw
    have hw0 := (h.mem_le hw.1).1
    by_contra hc
    simp only [mem_singleton] at hc
    have : w < β := by by_contra hc'; exact hmidI w (by omega) (by omega) hw.1
    exact hn (mem_filter.2 ⟨hlowI (w - 1) (by omega) (by omega), by omega⟩)
  have hhi : zruns (W.filter (q < ·)) 1 ≤ ({m} : Finset ℤ).card := by
    apply zruns_le_of_ends
    intro w hw hn
    rw [mem_filter] at hw
    have hwm := (h.mem_le hw.1).2
    by_contra hc
    simp only [mem_singleton] at hc
    have := hzmin w hw.1 hw.2
    exact hn (mem_filter.2 ⟨hhigh (w + 1) (by omega) (by omega), by omega⟩)
  simp only [card_singleton] at hlo hhi
  omega

end E2P

end BridgePlan.Finite
