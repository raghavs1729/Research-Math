import P.Bridge.Finite.LNo42a

/-!
# Lemma L, no neighbour, step (iv.2), `q = 1` (w4b l.1208–1219)

Then `E_s = E_{s−2} + δ_s`, so the excess class is an even `t ≥ 4`, `E_s = 0` for odd `s`,
`E_s = [s ≥ t]` for even `s`. If `D'` misses `w`: `w` is odd, `w ≥ 5`, `z = 3`, and
`x = m + 2 − w` gives `x + (w − 1) = q + m ∈ T`, a contradiction. If `D'` is full: `B` consists of
`{0}`, one odd run and one even run (continued by `m`): `ρ₂(B) ≤ 3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace N42

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : N42 l m a b p q A B)
include h

theorem case_q1 (hq1 : q = 1) (hnf : ¬ FewRuns A B m) : False := by
  obtain ⟨hl, hlm, hm, hba, ha⟩ := h.basics
  have hq := h.n4.nb.lq
  have hqA := hq.q_notA; have hqT := hq.hqT; have hqmT := hq.hqmT
  obtain ⟨c0, hc0a, hc0b, hex, hrest⟩ := h.excess
  have R := fun s (h3 : 3 ≤ s) (hs : s ≤ l - 1) => h.rec2 ⟨hc0a, hc0b⟩ hex hrest h3 hs
  have U := fun s (h2 : 2 ≤ s) (hs : s ≤ l - 1) => h.n4.upper (s := s) h2 hs
  have Eb := fun s => h.n4.E_bd s
  have hT2 := (h.n4.nb.two_mem h.n4.hbig).1
  have hA2 := h.A2
  have hE2 : ind (A + B) 2 - ind A 2 = 0 := by rw [ind_pos hT2, ind_pos hA2]; norm_num
  have hE1 : ind (A + B) 1 - ind A 1 = 0 := by rw [ind_neg h.n4.T1, ind_neg h.n4.A1]; norm_num
  have hEN : ind (A + B) (l - 1) - ind A (l - 1) = 1 := by
    rw [ind_pos (h.n4.clsB h.hNB).1, ind_neg h.n4.Al1]; norm_num
  -- the class `t`
  set t := if c0 = 0 then l - 1 else c0 with ht
  have hD : ∀ s, 3 ≤ s → s ≤ l - 1 → (if s % (l - 1) = c0 then (1 : ℤ) else 0) = if s = t then 1 else 0 := by
    intro s h3 hs
    by_cases hsN : s = l - 1
    · rw [hsN, Int.emod_self]
      by_cases hc : c0 = 0
      · rw [if_pos hc.symm, ht, if_pos hc, if_pos rfl]
      · rw [if_neg (Ne.symm hc), ht, if_neg hc, if_neg (by omega)]
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      by_cases hc : c0 = 0
      · rw [if_neg (by omega), ht, if_pos hc, if_neg hsN]
      · rw [ht, if_neg hc]
  have hR' : ∀ s, 3 ≤ s → s ≤ l - 1 → ind (A + B) s - ind A s =
      ind (A + B) (s - 2) - ind A (s - 2) + (if s = t then 1 else 0) := by
    intro s h3 hs
    have e := R s h3 hs
    rw [hD s h3 hs] at e
    by_cases hs3 : s = 3
    · subst hs3
      rw [show (3 : ℤ) - 2 = 1 by norm_num, if_pos hq1, if_pos rfl] at e
      rw [show (3 : ℤ) - 2 = 1 by norm_num]; linarith
    · rw [if_neg hs3, if_neg (by omega)] at e; linarith
  -- `t` is even, `4 ≤ t ≤ N`
  have ht' : 3 ≤ t ∧ t ≤ l - 1 := by
    by_contra hc
    have ht12 : t ≤ 2 := by
      have : t ≤ l - 1 := by rw [ht]; split_ifs <;> omega
      have : 0 ≤ t := by rw [ht]; split_ifs <;> omega
      omega
    have hzero : ∀ s, 2 ≤ s → s ≤ l - 1 → ind (A + B) s - ind A s = 0 := by
      refine two_step_ind (fun s => ind (A + B) s - ind A s = 0) 2 (l - 1) hE2 ?_ ?_
      · have := hR' 3 le_rfl (by omega)
        rw [show (3 : ℤ) - 2 = 1 by norm_num, hE1, if_neg (by omega)] at this
        rw [show (2 : ℤ) + 1 = 3 by norm_num]; linarith
      · intro s hs2 hs ih
        have := hR' s (by omega) hs
        rw [ih, if_neg (by omega)] at this; linarith
    have := hzero (l - 1) (by omega) le_rfl
    omega
  have hEform : ∀ s, 2 ≤ s → s ≤ l - 1 →
      ind (A + B) s - ind A s = if t ≤ s ∧ (s - t) % 2 = 0 then 1 else 0 := by
    refine two_step_ind (fun s => ind (A + B) s - ind A s =
      if t ≤ s ∧ (s - t) % 2 = 0 then 1 else 0) 2 (l - 1) ?_ ?_ ?_
    · rw [hE2, if_neg (by omega)]
    · have := hR' 3 le_rfl (by omega)
      rw [show (3 : ℤ) - 2 = 1 by norm_num, hE1] at this
      rw [show (2 : ℤ) + 1 = 3 by norm_num, this]
      by_cases h3 : (3 : ℤ) = t
      · rw [if_pos h3, if_pos (by omega)]; ring
      · rw [if_neg h3, if_neg (by omega)]; ring
    · intro s hs2 hs ih
      have := hR' s (by omega) hs
      rw [ih] at this
      rw [this]
      by_cases hst : s = t
      · rw [if_pos hst, if_neg (by omega), if_pos (by omega)]; ring
      · rw [if_neg hst]
        by_cases hc : t ≤ s - 2 ∧ (s - 2 - t) % 2 = 0
        · rw [if_pos hc, if_pos (by omega)]; ring
        · rw [if_neg hc, if_neg (by omega)]; ring
  have htev : (l - 1 - t) % 2 = 0 := by
    have := hEform (l - 1) (by omega) le_rfl
    rw [hEN] at this
    by_contra hc; rw [if_neg (by omega)] at this; omega
  have ht4 : 4 ≤ t := by omega
  have hEodd : ∀ s, 2 ≤ s → s ≤ l - 1 → s % 2 = 1 → ind (A + B) s - ind A s = 0 := by
    intro s h2 hs hodd; rw [hEform s h2 hs, if_neg (by omega)]
  have hEev : ∀ s, 2 ≤ s → s ≤ l - 1 → s % 2 = 0 →
      ind (A + B) s - ind A s = if t ≤ s then 1 else 0 := by
    intro s h2 hs hev; rw [hEform s h2 hs]
    by_cases hts : t ≤ s
    · rw [if_pos ⟨hts, by omega⟩, if_pos hts]
    · rw [if_neg (by omega), if_neg hts]
  rcases h.n4.hcase with hfull | ⟨w, hw0, hwl, hw, -⟩
  · -- `D'` full
    have hβ0 : betaR (A + B) l (resid B l) = 0 := by
      have hc := h.n4.nb.count; have := h.n4.nb.beta_nonneg
      split_ifs at hc <;> omega
    have hnodup : ∀ s, 2 ≤ s → s ≤ l - 1 → s ∉ B → ¬ (s ∈ A + B ∧ s + l ∈ A + B) := by
      intro s h2 hs hsB ⟨hsT, hslT⟩
      have hcnt := card_double_le (A + B) l (resid B l)
      rw [hβ0] at hcnt
      have : s ∈ ((resid (A + B) l) \ resid B l).filter (fun s => 2 ≤ (fib (A + B) l s).card) := by
        refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨s, hsT, Int.emod_eq_of_lt (by omega) (by omega)⟩,
          fun hb => ?_⟩, ?_⟩
        · rcases (h.n4.nb.mem_B' (by omega) (by omega)).1 hb with hb | hb
          · exact hsB hb
          · omega
        · have hsub : ({s, s + l} : Finset ℤ) ⊆ fib (A + B) l s := by
            intro v hv
            rcases mem_insert.1 hv with rfl | hv
            · exact mem_filter.2 ⟨hsT, Int.emod_eq_of_lt (by omega) (by omega)⟩
            · rw [mem_singleton.1 hv]
              exact mem_filter.2 ⟨hslT, by rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]⟩
          have := card_le_card hsub
          rwa [card_pair (by omega)] at this
      have := card_pos.2 ⟨s, this⟩
      omega
    have hupper : ∀ s, 3 ≤ s → s ≤ l - 1 →
        ind (A + B) (s + l) = 1 - (ind (A + B) (s - 1) - ind A (s - 1)) := by
      intro s h3 hs
      have := U s (by omega) hs
      rw [if_neg (by omega)] at this; linarith
    have hlowB : ∀ s, 3 ≤ s → s ≤ t - 1 → (s ∈ B ↔ s ∈ A) ∧ (s ∈ A + B ↔ s ∈ A) := by
      intro s h3 hs
      have hE := hEform s (by omega) (by omega)
      rw [if_neg (by omega)] at hE
      have hTA : s ∈ A + B ↔ s ∈ A := by
        constructor
        · intro hT; by_contra hA; rw [ind_pos hT, ind_neg hA] at hE; omega
        · intro hA; exact (h.n4.nb.lq.ld.inA hA).1
      have e := hupper s h3 (by omega)
      rw [hEform (s - 1) (by omega) (by omega), if_neg (by omega)] at e
      have hsl : s + l ∈ A + B := ind_eq_one.1 (by omega)
      refine ⟨⟨fun hB => hTA.1 (h.n4.clsB hB).1, fun hA => ?_⟩, hTA⟩
      by_contra hB
      exact hnodup s (by omega) (by omega) hB ⟨hTA.2 hA, hsl⟩
    have hevB : ∀ s, t ≤ s → s ≤ l - 1 → s % 2 = 0 → s ∈ B := by
      intro s h1 h2 hev
      have hE := hEev s (by omega) h2 hev
      rw [if_pos h1] at hE
      have hsT : s ∈ A + B := by
        by_contra hT; rw [ind_neg hT] at hE; have := ind_nonneg A s; omega
      have e := hupper s (by omega) h2
      rw [hEodd (s - 1) (by omega) (by omega) (by omega)] at e
      have hsl : s + l ∈ A + B := ind_eq_one.1 (by omega)
      by_contra hB
      exact hnodup s (by omega) h2 hB ⟨hsT, hsl⟩
    have hoddB : ∀ s, t + 1 ≤ s → s ≤ l - 1 → s % 2 = 1 → s ∉ B := by
      intro s h1 h2 hodd hB
      have e := hupper s (by omega) h2
      rw [ind_pos (h.n4.clsB hB).2, hEev (s - 1) (by omega) (by omega) (by omega),
        if_pos (by omega)] at e
      omega
    have hclos : ∀ s ∈ B, 3 ≤ s → s + 2 ≤ t - 1 → s + 2 ∈ B := by
      intro s hs h3 h4
      have hT : s + 2 ∈ A + B := by rw [show s + 2 = 2 + s by ring]; exact h.n4.nb.lq.ld.mem_T hA2 hs
      exact ((hlowB (s + 2) (by omega) h4).1).2 (((hlowB (s + 2) (by omega) h4).2).1 hT)
    have hreach : ∀ s ∈ B, 3 ≤ s → s ≤ t - 1 → ∀ k : ℕ, s + 2 * k ≤ t - 1 → s + 2 * k ∈ B := by
      intro s hs h3 hst k
      induction k with
      | zero => intro _; simpa using hs
      | succ k ih =>
        intro hk
        have := hclos _ (ih (by push_cast at hk ⊢; omega)) (by omega) (by push_cast at hk ⊢; omega)
        rwa [show s + 2 * (k : ℤ) + 2 = s + 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
    have hBm : ∀ y ∈ B, 0 ≤ y ∧ y ≤ l + 1 := fun y hy => by
      have := h.n4.nb.lq.ld.hB y hy; omega
    -- two starts of the same parity in `[3, m]` coincide
    have hsame : ∀ y ∈ B, ∀ y' ∈ B, 3 ≤ y' → y' < y → y ≤ l + 1 → (y - y') % 2 = 0 → y - 2 ∈ B := by
      intro y hy y' hy' h3 hlt hyl hpar
      by_cases hyt : y - 2 ≤ t - 1
      · have hy't : y' ≤ t - 1 := by omega
        have := hreach y' hy' h3 hy't ((y - 2 - y') / 2).toNat (by omega)
        rwa [show y' + 2 * (((y - 2 - y') / 2).toNat : ℤ) = y - 2 by omega] at this
      · push Not at hyt
        by_cases hyev : y % 2 = 0
        · exact hevB (y - 2) (by omega) (by
            by_contra hc
            have : y = l + 1 := by omega
            omega) (by omega)
        · -- odd `y` beyond `t` is not in `B`
          exfalso
          by_cases hyN : y ≤ l - 1
          · exact hoddB y (by omega) hyN (by omega) hy
          · rcases (show y = l ∨ y = l + 1 by omega) with e | e
            · exact h.n4.nb.hm1B (by rw [show m - 1 = y by omega]; exact hy)
            · omega
    apply hnf
    refine ⟨2, by norm_num, by omega, Or.inr ?_⟩
    set Oo := B.filter (fun y => 3 ≤ y ∧ y % 2 = 1)
    set Oe := B.filter (fun y => 3 ≤ y ∧ y % 2 = 0)
    have hkey : ∀ y ∈ B, y - 2 ∉ B → y = 0 ∨ (y ∈ Oo ∧ ∀ y' ∈ Oo, y ≤ y') ∨ (y ∈ Oe ∧ ∀ y' ∈ Oe, y ≤ y') := by
      intro y hy hy2
      have hyb := hBm y hy
      by_cases hy0 : y = 0
      · left; exact hy0
      by_cases hy12 : y ≤ 2
      · exfalso
        rcases (show y = 1 ∨ y = 2 by omega) with rfl | rfl
        · exact h.n4.nb.h1B hy
        · exact h.h2B hy
      right
      by_cases hpar : y % 2 = 1
      · left
        refine ⟨mem_filter.2 ⟨hy, by omega, hpar⟩, fun y' hy' => ?_⟩
        obtain ⟨hy'B, hy'3, hy'p⟩ := mem_filter.1 hy'
        by_contra hlt; push Not at hlt
        exact hy2 (hsame y hy y' hy'B hy'3 hlt hyb.2 (by omega))
      · right
        refine ⟨mem_filter.2 ⟨hy, by omega, by omega⟩, fun y' hy' => ?_⟩
        obtain ⟨hy'B, hy'3, hy'p⟩ := mem_filter.1 hy'
        by_contra hlt; push Not at hlt
        exact hy2 (hsame y hy y' hy'B hy'3 hlt hyb.2 (by omega))
    have pick : ∀ O : Finset ℤ, ∃ c, ∀ y ∈ O, (∀ y' ∈ O, y ≤ y') → y = c := by
      intro O
      by_cases hO : O.Nonempty
      · exact ⟨O.min' hO, fun y hy hmin => le_antisymm (hmin _ (O.min'_mem hO)) (O.min'_le y hy)⟩
      · exact ⟨0, fun y hy _ => absurd ⟨y, hy⟩ hO⟩
    obtain ⟨co, hco⟩ := pick Oo
    obtain ⟨ce, hce⟩ := pick Oe
    apply zruns_le_three' B 2 0 co ce
    intro y hy hy2
    rcases hkey y hy hy2 with e | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact e
    · right; left; exact hco y h1 h2
    · right; right; exact hce y h1 h2
  · -- `D'` misses `w`
    obtain ⟨hw3, hwl2, hiff⟩ := h.n4.nb.w_facts h.n4.hbig hw0 hwl hw
    have hwT : w ∉ A + B := fun hT => hw (mem_resid.2 ⟨w, hT, Int.emod_eq_of_lt hw0 hwl⟩)
    have hwlT : w + l ∉ A + B := fun hT => hw (mem_resid.2 ⟨w + l, hT, by
      rw [Int.add_emod_right, Int.emod_eq_of_lt hw0 hwl]⟩)
    have e := U w (by omega) (by omega)
    rw [ind_neg hwlT, if_neg (by omega)] at e
    have hEw1 : ind (A + B) (w - 1) - ind A (w - 1) = 1 := by linarith
    have hwodd : w % 2 = 1 := by
      by_contra hc
      rw [hEodd (w - 1) (by omega) (by omega) (by omega)] at hEw1; omega
    have hA1' : (1 : ℤ) ∉ resid A l := by
      intro h1
      obtain ⟨x, hx, ex⟩ := mem_resid.1 h1
      have := h.n4.nb.lq.ld.hA x hx
      by_cases hxl : x = l
      · rw [hxl, Int.emod_self] at ex; omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at ex
        exact h.n4.A1 (ex ▸ hx)
    have hw1B' : w - 1 ∈ resid B l := by
      rw [hiff (w - 1) (by omega) (by omega), show w - (w - 1) = 1 by ring,
        Int.emod_eq_of_lt (by norm_num) (by omega)]
      exact hA1'
    have hw5 : 5 ≤ w := by
      by_contra hc
      have hw3' : w = 3 := by omega
      rw [hw3'] at hw1B'
      rcases (h.n4.nb.mem_B' (by norm_num) (by omega)).1 hw1B' with hb | hb
      · exact h.h2B (by simpa using hb)
      · norm_num at hb
    have hw1B : w - 1 ∈ B := by
      rcases (h.n4.nb.mem_B' (by omega) (by omega)).1 hw1B' with hb | hb
      · exact hb
      · omega
    -- `z = 3`
    obtain ⟨z, hzF, hzB, hz0, hzu⟩ := hq.exists_z
    have h3A : (3 : ℤ) ∉ A := by
      intro h3
      apply hqmT
      rw [hq1, show (1 : ℤ) + m = 3 + (l - 1) by omega]
      exact h.n4.nb.lq.ld.mem_T h3 h.hNB
    have h3T : (3 : ℤ) ∉ A + B := by
      have := hEodd 3 (by norm_num) (by omega) (by norm_num)
      rw [ind_neg h3A] at this
      intro hT; rw [ind_pos hT] at this; omega
    have h3B : (3 : ℤ) ∉ B := fun hB => h3T (h.n4.clsB hB).1
    have h3F : inF q m A 3 := by
      refine ⟨by norm_num, by omega, ?_⟩
      rw [hq1, show (1 : ℤ) - 3 = (l - 1) + m * (-1) by omega, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      exact h.n4.Al1
    have hz3 : z = 3 := (hzu 3 h3F h3B).symm
    -- `x = m + 2 − w`
    set x := m + 2 - w with hx
    have hxF : inF q m A x := by
      refine ⟨by omega, by omega, ?_⟩
      rw [hq1, show 1 - x = (w - 1) + m * (-1) by omega, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      intro hA
      apply hw
      refine mem_resid.2 ⟨(w - 1) + m, h.n4.nb.lq.ld.mem_T hA h.n4.nb.lq.ld.hmB, ?_⟩
      rw [show w - 1 + m = w + l by omega, Int.add_emod_right, Int.emod_eq_of_lt hw0 hwl]
    have hxB : x ∈ B := by
      by_contra hxB
      have := hzu x hxF hxB
      omega
    have hxA : x ∈ A := by
      have := hEodd x (by omega) (by omega) (by omega)
      rw [ind_pos (h.n4.clsB hxB).1] at this
      by_contra hA; rw [ind_neg hA] at this; omega
    apply hqmT
    rw [hq1, show (1 : ℤ) + m = x + (w - 1) by omega]
    exact h.n4.nb.lq.ld.mem_T hxA hw1B

end N42

end BridgePlan.Finite
