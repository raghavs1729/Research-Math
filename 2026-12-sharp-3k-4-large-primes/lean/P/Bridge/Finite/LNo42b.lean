import P.Bridge.Finite.LNo42a

/-!
# Lemma L, no neighbour, step (iv.2), `q ≠ 1` (w4b l.1193–1206)

Then the duplication is at `2`, `c₀ = 3`, `E_s = [s ≥ q + 2, s ≡ q (2)]`, `q` is even, `w ≥ q + 2`,
and `B = {0} ∪ (one odd run in [3, q]) ∪ {q + 2, q + 4, …, N, N + 2}`: `ρ₂(B) ≤ 3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace N42

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : N42 l m a b p q A B)
include h

theorem case_q (hq1 : q ≠ 1) (hnf : ¬ FewRuns A B m) : False := by
  obtain ⟨hl, hlm, hm, hba, ha⟩ := h.basics
  have hq := h.n4.nb.lq
  have hqlo := hq.hq1; have hqhi := hq.hq2
  have hqA := hq.q_notA; have hqT := hq.hqT
  obtain ⟨c0, hc0a, hc0b, hex, hrest⟩ := h.excess
  have R := fun s (h3 : 3 ≤ s) (hs : s ≤ l - 1) => h.rec2 ⟨hc0a, hc0b⟩ hex hrest h3 hs
  have U := fun s (h2 : 2 ≤ s) (hs : s ≤ l - 1) => h.n4.upper (s := s) h2 hs
  have Eb := fun s => h.n4.E_bd s
  have hT2 := (h.n4.nb.two_mem h.n4.hbig).1
  have hA2 := h.A2
  have hE2 : ind (A + B) 2 - ind A 2 = 0 := by rw [ind_pos hT2, ind_pos hA2]; norm_num
  have hE1 : ind (A + B) 1 - ind A 1 = 0 := by rw [ind_neg h.n4.T1, ind_neg h.n4.A1]; norm_num
  -- the duplication is at `2`
  have hdup2 : (2 : ℤ) + l ∈ A + B := by
    rcases h.n4.at2 with ⟨h2B, -⟩ | ⟨-, hq', -⟩ | ⟨-, -, hd⟩
    · exact absurd h2B h.h2B
    · exact absurd hq' hq1
    · exact hd
  -- `D'` misses a class `w`
  obtain ⟨w, hw0, hwl, hw, -⟩ : ∃ w, 0 ≤ w ∧ w < l ∧ w ∉ resid (A + B) l ∧
      betaR (A + B) l (resid B l) ≠ 0 := by
    rcases h.n4.hcase with hfull | hw'
    · exfalso
      have hc := h.n4.nb.count
      have hβ0 : betaR (A + B) l (resid B l) ≤ 0 := by split_ifs at hc <;> omega
      have hcnt := card_double_le (A + B) l (resid B l)
      have h2in : (2 : ℤ) ∈ ((resid (A + B) l) \ resid B l).filter
          (fun s => 2 ≤ (fib (A + B) l s).card) := by
        refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨2, hT2, Int.emod_eq_of_lt (by norm_num)
          (by omega)⟩, fun hb => ?_⟩, ?_⟩
        · rcases (h.n4.nb.mem_B' (by norm_num) (by omega)).1 hb with hb | hb
          · exact h.h2B hb
          · omega
        · have hsub : ({2, 2 + l} : Finset ℤ) ⊆ fib (A + B) l 2 := by
            intro v hv
            rcases mem_insert.1 hv with rfl | hv
            · exact mem_filter.2 ⟨hT2, Int.emod_eq_of_lt (by norm_num) (by omega)⟩
            · rw [mem_singleton.1 hv]
              exact mem_filter.2 ⟨hdup2, by rw [Int.add_emod_right, Int.emod_eq_of_lt (by norm_num) (by omega)]⟩
          have := card_le_card hsub
          rwa [card_pair (by omega)] at this
      have := card_pos.2 ⟨2, h2in⟩
      omega
    · exact hw'
  obtain ⟨hw3, hwl2, hiff⟩ := h.n4.nb.w_facts h.n4.hbig hw0 hwl hw
  have hwT : w ∉ A + B := fun hT => hw (mem_resid.2 ⟨w, hT, Int.emod_eq_of_lt hw0 hwl⟩)
  have hwlT : w + l ∉ A + B := fun hT => hw (mem_resid.2 ⟨w + l, hT, by
    rw [Int.add_emod_right, Int.emod_eq_of_lt hw0 hwl]⟩)
  -- `c₀ = 3`
  have hc03 : c0 = 3 := by
    have e := R 3 le_rfl (by omega)
    rw [show (3 : ℤ) - 2 = 1 by norm_num, hE1, if_neg hq1,
      Int.emod_eq_of_lt (by norm_num) (by omega), if_pos rfl] at e
    have := (Eb 3).1
    by_contra hne
    rw [if_neg (fun e' => hne e'.symm)] at e
    omega
  -- `E_s` explicitly
  have hEform : ∀ s, 2 ≤ s → s ≤ l - 1 →
      ind (A + B) s - ind A s = if q ≤ s - 2 ∧ (s - q) % 2 = 0 then 1 else 0 := by
    refine two_step_ind (fun s => ind (A + B) s - ind A s =
      if q ≤ s - 2 ∧ (s - q) % 2 = 0 then 1 else 0) 2 (l - 1) ?_ ?_ ?_
    · rw [hE2, if_neg (by omega)]
    · have e := R 3 le_rfl (by omega)
      rw [show (3 : ℤ) - 2 = 1 by norm_num, hE1, if_neg hq1,
        Int.emod_eq_of_lt (by norm_num) (by omega), if_pos hc03.symm, if_pos rfl] at e
      rw [show (2 : ℤ) + 1 = 3 by norm_num, if_neg (by omega)]; omega
    · intro s hs2 hs ih
      have e := R s (by omega) hs
      rw [if_neg (show s ≠ 3 by omega), ih] at e
      have hD : (if s % (l - 1) = c0 then (1 : ℤ) else 0) = 0 := by
        rw [if_neg]
        by_cases hsN : s = l - 1
        · rw [hsN, Int.emod_self]; omega
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      rw [hD] at e
      rw [e]
      by_cases hqs : q = s - 2
      · rw [if_pos hqs, if_neg (by omega), if_pos (by omega)]; ring
      · rw [if_neg hqs]
        by_cases hc : q ≤ s - 2 - 2 ∧ (s - 2 - q) % 2 = 0
        · rw [if_pos hc, if_pos (by omega)]; ring
        · rw [if_neg hc, if_neg (by omega)]; ring
  have hEN := hEform (l - 1) (by omega) le_rfl
  rw [ind_pos (h.n4.clsB h.hNB).1, ind_neg h.n4.Al1] at hEN
  have hqN : q ≤ l - 1 - 2 ∧ (l - 1 - q) % 2 = 0 := by
    by_contra hc; rw [if_neg hc] at hEN; omega
  -- `w ≥ q + 2`
  have hwq : q + 2 ≤ w := by
    have e := U w (by omega) (by omega)
    rw [ind_neg hwlT, hEform (w - 1) (by omega) (by omega)] at e
    by_contra hc
    by_cases hwq1 : w - 1 = q
    · have hqB : q ∈ resid B l := by
        rw [hiff q (by omega) (by omega), show w - q = 1 by omega,
          Int.emod_eq_of_lt (by norm_num) (by omega)]
        intro h1
        obtain ⟨x, hx, ex⟩ := mem_resid.1 h1
        have := h.n4.nb.lq.ld.hA x hx
        by_cases hxl : x = l
        · rw [hxl, Int.emod_self] at ex; omega
        · rw [Int.emod_eq_of_lt (by omega) (by omega)] at ex
          exact h.n4.A1 (ex ▸ hx)
      rcases (h.n4.nb.mem_B' (by omega) (by omega)).1 hqB with hb | hb
      · exact hqT (h.n4.clsB hb).1
      · exact hq1 hb
    · rw [if_neg hwq1, if_neg (by omega)] at e
      omega
  -- membership of `B`
  have hBlow : ∀ s, 3 ≤ s → s ≤ q → (s ∈ B ↔ s ∈ A) ∧ (s ∈ A + B ↔ s ∈ A) := by
    intro s hs3 hsq
    have hE := hEform s (by omega) (by omega)
    rw [if_neg (by omega)] at hE
    have hTA : s ∈ A + B ↔ s ∈ A := by
      constructor
      · intro hT; by_contra hA; rw [ind_pos hT, ind_neg hA] at hE; omega
      · intro hA; exact (h.n4.nb.lq.ld.inA hA).1
    refine ⟨⟨fun hB => hTA.1 (h.n4.clsB hB).1, fun hA => ?_⟩, hTA⟩
    have e := U s (by omega) (by omega)
    rw [hEform (s - 1) (by omega) (by omega), if_neg (by omega), if_neg (by omega)] at e
    have hsl : s + l ∈ A + B := ind_eq_one.1 (by omega)
    by_contra hB
    have := h.n4.dup_unique (s := s) (s' := 2) (by omega) (by omega) hB (hTA.2 hA) hsl le_rfl
      (by omega) h.h2B hT2 hdup2
    omega
  have hBq1 : q + 1 ∉ B := by
    intro hB
    have e := U (q + 1) (by omega) (by omega)
    rw [ind_pos (h.n4.clsB hB).2, show q + 1 - 1 = q by ring, hEform q (by omega) (by omega),
      if_neg (by omega), if_pos rfl] at e
    omega
  have hBev : ∀ s, q + 2 ≤ s → s ≤ l - 1 → (s - q) % 2 = 0 → s ∈ B := by
    intro s h1 h2 hev
    have hE := hEform s (by omega) h2
    rw [if_pos ⟨by omega, hev⟩] at hE
    have hsT : s ∈ A + B := by
      by_contra hT; rw [ind_neg hT] at hE; have := ind_nonneg A s; omega
    have e := U s (by omega) h2
    rw [hEform (s - 1) (by omega) (by omega), if_neg (by omega), if_neg (by omega)] at e
    have hsl : s + l ∈ A + B := ind_eq_one.1 (by omega)
    by_contra hB
    have := h.n4.dup_unique (s := s) (s' := 2) (by omega) (by omega) hB hsT hsl le_rfl
      (by omega) h.h2B hT2 hdup2
    omega
  have hBodd : ∀ s, q + 3 ≤ s → s ≤ l - 1 → (s - q) % 2 = 1 → s ∉ B := by
    intro s h1 h2 hodd hB
    have e := U s (by omega) h2
    rw [ind_pos (h.n4.clsB hB).2, hEform (s - 1) (by omega) (by omega), if_pos ⟨by omega, by omega⟩,
      if_neg (by omega)] at e
    omega
  have hqB : q ∉ B := fun hB => hqT (h.n4.clsB hB).1
  -- closure in `[3, q]`
  have hclos : ∀ s ∈ B, 3 ≤ s → s + 2 ≤ q → s + 2 ∈ B := by
    intro s hs h3 h4
    have hT : s + 2 ∈ A + B := by rw [show s + 2 = 2 + s by ring]; exact h.n4.nb.lq.ld.mem_T hA2 hs
    exact ((hBlow (s + 2) (by omega) h4).1).2 (((hBlow (s + 2) (by omega) h4).2).1 hT)
  have hreach : ∀ s ∈ B, 3 ≤ s → s ≤ q → ∀ k : ℕ, s + 2 * k ≤ q → s + 2 * k ∈ B := by
    intro s hs h3 hsq k
    induction k with
    | zero => intro _; simpa using hs
    | succ k ih =>
      intro hk
      have := hclos _ (ih (by push_cast at hk ⊢; omega)) (by omega) (by push_cast at hk ⊢; omega)
      rwa [show s + 2 * (k : ℤ) + 2 = s + 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hnoev : ∀ s ∈ B, 3 ≤ s → s ≤ q → (q - s) % 2 = 1 := by
    intro s hs h3 hsq
    by_contra hc
    have := hreach s hs h3 hsq ((q - s) / 2).toNat (by omega)
    rw [show s + 2 * (((q - s) / 2).toNat : ℤ) = q by omega] at this
    exact hqB this
  -- `ρ₂(B) ≤ 3`
  apply hnf
  refine ⟨2, by norm_num, by omega, Or.inr ?_⟩
  set O := B.filter (fun y => 3 ≤ y ∧ y ≤ q)
  have hstart : ∀ y ∈ B, y - 2 ∉ B → y = 0 ∨ y = q + 2 ∨ (y ∈ O ∧ ∀ y' ∈ O, y ≤ y') := by
    intro y hy hy2
    have hyb := h.n4.nb.lq.ld.hB y hy
    by_cases hy0 : y = 0
    · left; exact hy0
    by_cases hy12 : y ≤ 2
    · exfalso
      rcases (show y = 1 ∨ y = 2 by omega) with rfl | rfl
      · exact h.n4.nb.h1B hy
      · exact h.h2B hy
    by_cases hyq : y ≤ q
    · right; right
      refine ⟨mem_filter.2 ⟨hy, by omega, hyq⟩, fun y' hy' => ?_⟩
      obtain ⟨hy'B, hy'3, hy'q⟩ := mem_filter.1 hy'
      by_contra hlt; push Not at hlt
      have h1 := hnoev y hy (by omega) hyq
      have h2 := hnoev y' hy'B hy'3 hy'q
      have := hreach y' hy'B hy'3 hy'q ((y - 2 - y') / 2).toNat (by omega)
      rw [show y' + 2 * (((y - 2 - y') / 2).toNat : ℤ) = y - 2 by omega] at this
      exact hy2 this
    · right; left
      by_contra hne
      by_cases hyN : y ≤ l - 1
      · by_cases hpar : (y - q) % 2 = 0
        · exact hy2 (hBev (y - 2) (by
            by_contra hc
            have : y = q + 1 := by omega
            exact hBq1 (this ▸ hy)) (by omega) (by omega))
        · exact hBodd y (by
            by_contra hc
            have : y = q + 1 := by omega
            exact hBq1 (this ▸ hy)) hyN (by omega) hy
      · rcases (show y = l ∨ y = l + 1 by omega) with e | e
        · exact h.n4.nb.hm1B (by rw [show m - 1 = y by omega]; exact hy)
        · exact hy2 (by rw [show y - 2 = l - 1 by omega]; exact h.hNB)
  by_cases hO : O.Nonempty
  · apply zruns_le_three' B 2 0 (q + 2) (O.min' hO)
    intro y hy hy2
    rcases hstart y hy hy2 with e | e | ⟨hyO, hmin⟩
    · left; exact e
    · right; left; exact e
    · right; right; exact le_antisymm (hmin _ (O.min'_mem hO)) (O.min'_le y hyO)
  · apply zruns_le_three' B 2 0 (q + 2) 0
    intro y hy hy2
    rcases hstart y hy hy2 with e | e | ⟨hyO, -⟩
    · left; exact e
    · right; left; exact e
    · exact absurd ⟨y, hyO⟩ hO

end N42

end BridgePlan.Finite
