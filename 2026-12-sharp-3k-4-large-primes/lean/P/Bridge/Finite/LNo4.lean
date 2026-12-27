import P.Bridge.Finite.LNoBasic
import P.Bridge.Finite.LReflB

/-!
# Lemma L, no neighbour, `l = m − 1`, step (iv): data and first facts (w4b l.1152–1166)

`D'` full, or missing one class `w` with an interior duplication. Then `b = a`, `1, 2l ∉ T`, at most
one interior duplication, `1, l − 1 ∉ A`; every class `s ∈ [2, l − 1]` of `B` has both
representatives `s`, `s + l` in `T`. At `s = 2` (resp. `s = N = l − 1`) exactly one of
`s ∈ B`, `q = s − 1` (resp. `q = N`), "interior duplication at `s`" holds.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open E1P

set_option linter.unusedSectionVars false

/-- Indicator. -/
def ind (S : Finset ℤ) (s : ℤ) : ℤ := if s ∈ S then 1 else 0

theorem ind_nonneg (S : Finset ℤ) (s : ℤ) : 0 ≤ ind S s := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (S : Finset ℤ) (s : ℤ) : ind S s ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {S : Finset ℤ} {s : ℤ} (h : s ∈ S) : ind S s = 1 := by unfold ind; rw [if_pos h]
theorem ind_neg {S : Finset ℤ} {s : ℤ} (h : s ∉ S) : ind S s = 0 := by unfold ind; rw [if_neg h]
theorem ind_eq_one {S : Finset ℤ} {s : ℤ} : ind S s = 1 ↔ s ∈ S := by
  unfold ind; split_ifs with h <;> simp [h]

/-- Data of step (iv). -/
structure N4 (l m a b p q : ℤ) (A B : Finset ℤ) : Prop where
  nb : NB l m a b p q A B
  hbig : l - 1 ≤ ((resid (A + B) l).card : ℤ)
  hcase : ((resid (A + B) l).card : ℤ) = l ∨
    ∃ w, 0 ≤ w ∧ w < l ∧ w ∉ resid (A + B) l ∧ betaR (A + B) l (resid B l) ≠ 0

namespace N4

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : N4 l m a b p q A B)
include h

theorem lpos : 25 ≤ l := h.nb.lpos

theorem facts : b = a ∧ (1 : ℤ) ∉ A + B ∧ 2 * l ∉ A + B ∧ betaR (A + B) l (resid B l) ≤ 1 := by
  have hc := h.nb.count; have hb := h.nb.beta_nonneg
  have hm := h.nb.lq.ld.hm; have hlm := h.nb.hl; have hab := h.nb.lq.ld.hab
  have hl := h.lpos; have hbig := h.hbig
  rcases h.hcase with hfull | ⟨w, hw0, hwl, hw, hβ⟩
  · split_ifs at hc with h1 h2 h2 <;> refine ⟨by omega, ?_, ?_, by omega⟩ <;> first | assumption | omega
  · have hDle : ((resid (A + B) l).card : ℤ) ≤ l - 1 := by
      have hsub : resid (A + B) l ⊆ (Ico 0 l).erase w := fun t ht =>
        mem_erase.2 ⟨fun e => hw (e ▸ ht), mem_Ico.2 (resid_bd (by omega) ht)⟩
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_Ico.2 ⟨hw0, hwl⟩), Int.card_Ico] at this
      omega
    have hβ1 : 1 ≤ betaR (A + B) l (resid B l) := by omega
    split_ifs at hc with h1 h2 h2 <;> refine ⟨by omega, ?_, ?_, by omega⟩ <;> first | assumption | omega

theorem ba : b = a := h.facts.1
theorem T1 : (1 : ℤ) ∉ A + B := h.facts.2.1
theorem T2l : 2 * l ∉ A + B := h.facts.2.2.1

theorem A1 : (1 : ℤ) ∉ A := fun h1 => h.T1 (by simpa using h.nb.lq.ld.mem_T h1 h.nb.lq.ld.h0B)

theorem Al1 : l - 1 ∉ A := fun h1 => h.T2l (by
  rw [show 2 * l = (l - 1) + m by have := h.nb.hl; omega]; exact h.nb.lq.ld.mem_T h1 h.nb.lq.ld.hmB)

theorem clsB {s : ℤ} (hs : s ∈ B) : s ∈ A + B ∧ s + l ∈ A + B :=
  ⟨by simpa using h.nb.lq.ld.mem_T h.nb.lq.ld.h0A hs,
    by rw [show s + l = l + s by ring]; exact h.nb.lq.ld.mem_T h.nb.lq.ld.hlA hs⟩

/-- At most one interior duplication. -/
theorem dup_unique {s s' : ℤ} (h2 : 2 ≤ s) (h3 : s ≤ l - 1) (hsB : s ∉ B) (hs : s ∈ A + B)
    (hsl : s + l ∈ A + B) (h2' : 2 ≤ s') (h3' : s' ≤ l - 1) (hsB' : s' ∉ B) (hs' : s' ∈ A + B)
    (hsl' : s' + l ∈ A + B) : s = s' := by
  have hl := h.lpos
  have hcnt := card_double_le (A + B) l (resid B l)
  have hβ := h.facts.2.2.2
  have mem : ∀ t, 2 ≤ t → t ≤ l - 1 → t ∉ B → t ∈ A + B → t + l ∈ A + B →
      t ∈ ((resid (A + B) l) \ resid B l).filter (fun s => 2 ≤ (fib (A + B) l s).card) := by
    intro t h2 h3 htB ht htl
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨t, ht, Int.emod_eq_of_lt (by omega) (by omega)⟩,
      fun hb => ?_⟩, ?_⟩
    · rcases (h.nb.mem_B' (by omega) (by omega)).1 hb with hb | hb
      · exact htB hb
      · omega
    · have hsub : ({t, t + l} : Finset ℤ) ⊆ fib (A + B) l t := by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact mem_filter.2 ⟨ht, Int.emod_eq_of_lt (by omega) (by omega)⟩
        · rw [mem_singleton.1 hv]
          exact mem_filter.2 ⟨htl, by rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]⟩
      have := card_le_card hsub
      rwa [card_pair (by omega)] at this
  by_contra hne
  have hsub : ({s, s'} : Finset ℤ) ⊆ ((resid (A + B) l) \ resid B l).filter
      (fun s => 2 ≤ (fib (A + B) l s).card) := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact mem _ h2 h3 hsB hs hsl
    · rw [mem_singleton.1 hv]; exact mem _ h2' h3' hsB' hs' hsl'
  have := card_le_card hsub
  rw [card_pair hne] at this
  omega

/-- A class `s ∈ [2, l − 1]` present in `D'` has a representative `s` or `s + l` in `T`. -/
theorem cls_rep {s : ℤ} (h2 : 2 ≤ s) (h3 : s ≤ l - 1) (hs : s ∈ resid (A + B) l) :
    s ∈ A + B ∨ s + l ∈ A + B := by
  have hl := h.lpos
  obtain ⟨t, ht, e⟩ := mem_resid.1 hs
  have := h.nb.lq.ld.T_bd ht; have := h.nb.hl
  have hd : l ∣ t - s := by rw [← e]; exact dvd_sub_emod l t
  obtain ⟨k, hk⟩ := hd
  have : k = 0 ∨ k = 1 := by
    have : 0 ≤ k := by by_contra hc; push Not at hc; nlinarith
    have : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith
    omega
  rcases this with rfl | rfl
  · left; rwa [show s = t by linarith]
  · right; rwa [show s + l = t by linarith]

/-- Exactly one of `2 ∈ B`, `q = 1`, "duplication at `2`". -/
theorem at2 : (2 ∈ B ∧ q ≠ 1) ∨ (2 ∉ B ∧ q = 1 ∧ 2 + l ∉ A + B) ∨
    (2 ∉ B ∧ q ≠ 1 ∧ 2 + l ∈ A + B) := by
  have hl := h.lpos; have hlm := h.nb.hl
  have hq := h.nb.lq
  by_cases h2B : (2 : ℤ) ∈ B
  · left
    refine ⟨h2B, fun hq1 => ?_⟩
    apply hq.hqmT
    rw [hq1, show 1 + m = l + 2 by omega]; exact h.nb.lq.ld.mem_T h.nb.lq.ld.hlA h2B
  · right
    by_cases hq1 : q = 1
    · left; refine ⟨h2B, hq1, ?_⟩
      have := hq.hqmT; rwa [hq1, show 1 + m = 2 + l by omega] at this
    · right; refine ⟨h2B, hq1, ?_⟩
      have := (hq.one_rep (by norm_num) (by omega) h.A1 (Ne.symm hq1)).1
      rw [show (1 : ℤ) + m = 2 + l by omega] at this
      by_contra hc
      exact h.T1 ((hq.one_rep (by norm_num) (by omega) h.A1 (Ne.symm hq1)).2 (by
        rwa [show (1 : ℤ) + m = 2 + l by omega]))

/-- Exactly one of `N ∈ B`, `q = N`, "duplication at `N`" (`N = l − 1`; `2l − 1 ∈ T`). -/
theorem atN : (l - 1 ∈ B ∧ q ≠ l - 1) ∨ (l - 1 ∉ B ∧ q = l - 1 ∧ l - 1 ∉ A + B) ∨
    (l - 1 ∉ B ∧ q ≠ l - 1 ∧ l - 1 ∈ A + B) := by
  have hl := h.lpos; have hlm := h.nb.hl
  have hq := h.nb.lq
  by_cases hNB : l - 1 ∈ B
  · left
    refine ⟨hNB, fun hqN => ?_⟩
    apply hq.hqT; rw [hqN]; exact (h.clsB hNB).1
  · right
    by_cases hqN : q = l - 1
    · left; refine ⟨hNB, hqN, ?_⟩
      have := hq.hqT; rwa [hqN] at this
    · right; refine ⟨hNB, hqN, ?_⟩
      exact (hq.one_rep (by omega) (by omega) h.Al1 (Ne.symm hqN)).2 (by
        rw [show l - 1 + m = 2 * l by omega]; exact h.T2l)
/-- The identity `eq:w4b-modm` in indicator form. -/
theorem modm {u : ℤ} (h0 : 0 ≤ u) (h1 : u < m) :
    ind (A + B) u + ind (A + B) (u + m) = 1 + ind A u - (if u = q then 1 else 0) := by
  have hq := h.nb.lq
  by_cases huA : u ∈ A
  · have huq : u ≠ q := fun e => hq.q_notA (e ▸ huA)
    rw [ind_pos (h.nb.lq.ld.inA huA).1, ind_pos (h.nb.lq.ld.inA huA).2, ind_pos huA, if_neg huq]
    ring
  · by_cases huq : u = q
    · rw [huq, ind_neg hq.hqT, ind_neg hq.hqmT, ind_neg hq.q_notA, if_pos rfl]; ring
    · rw [ind_neg huA, if_neg huq]
      by_cases hu : u ∈ A + B
      · rw [ind_pos hu, ind_neg ((hq.one_rep h0 h1 huA huq).1 hu)]; ring
      · rw [ind_neg hu, ind_pos (by by_contra hc; exact hu ((hq.one_rep h0 h1 huA huq).2 hc))]; ring

/-- `E s = [s ∈ T] − [s ∈ A]` is `0` or `1`. -/
theorem E_bd (s : ℤ) : 0 ≤ ind (A + B) s - ind A s ∧ ind (A + B) s - ind A s ≤ 1 := by
  by_cases hs : s ∈ A
  · rw [ind_pos hs, ind_pos (h.nb.lq.ld.inA hs).1]; omega
  · rw [ind_neg hs]; have := ind_nonneg (A + B) s; have := ind_le_one (A + B) s; omega

/-- The upper representative of the class `s` modulo `l`: `[s + l ∈ T] = 1 − E(s − 1) − [q = s − 1]`. -/
theorem upper {s : ℤ} (h2 : 2 ≤ s) (hs : s ≤ l - 1) :
    ind (A + B) (s + l) = 1 - (ind (A + B) (s - 1) - ind A (s - 1)) -
      (if s - 1 = q then 1 else 0) := by
  have hl := h.lpos; have hlm := h.nb.hl
  have := h.modm (u := s - 1) (by omega) (by omega)
  rw [show s - 1 + m = s + l by omega] at this
  omega


/-- The reflection preserves the data of step (iv) (with `q ↦ l − q`). -/
theorem rf : N4 l m a b p (l - q) (E1P.rf l A) (E1P.rf m B) := by
  have hl := h.lpos; have hlm := h.nb.hl
  have hql : q ≤ l - 1 := by
    have := h.nb.lq.hq2; have := h.nb.lq.q_ne_l; omega
  have hT' := rf_add l m A B
  have hB'' : resid (E1P.rf m B) l = (resid B l).image (fun r => (l + m - r) % l) := by
    rw [resid_rf_eq]
    apply image_congr
    intro r _
    simp only
    rw [show l + m - r = (m - r) + l * 1 by ring, Int.add_mul_emod_self_left]
  refine ⟨⟨h.nb.lq.rf hql, ?_, ?_, hlm⟩, ?_, ?_⟩
  · rw [mem_rf]; simpa [hlm] using h.nb.hm1B
  · rw [mem_rf, show m - (m - 1) = 1 by ring]; exact h.nb.h1B
  · rw [hT', card_resid_rf _ _ (by omega)]; exact h.hbig
  · rcases h.hcase with hfull | ⟨w, hw0, hwl, hw, hβ⟩
    · left; rw [hT', card_resid_rf _ _ (by omega)]; exact hfull
    · right
      obtain ⟨hw3, hwl2, -⟩ := h.nb.w_facts h.hbig hw0 hwl hw
      refine ⟨l + 1 - w, by omega, by omega, ?_, ?_⟩
      · intro hw'
        rw [hT'] at hw'
        obtain ⟨t, ht, e⟩ := mem_resid.1 hw'
        apply hw
        refine mem_resid.2 ⟨l + m - t, mem_rf.1 ht, ?_⟩
        have hd : l ∣ t - (l + 1 - w) := by rw [← e]; exact dvd_sub_emod l t
        exact emod_eq_of_dvd hw0 hwl (by
          rw [show l + m - t - w = -(t - (l + 1 - w)) + l * 1 by omega]
          exact dvd_add (dvd_neg.2 hd) (dvd_mul_right l 1))
      · rw [hT', hB'', betaR_rf (l + m) l (by omega) (A + B) (resid B l)
          (fun r hr => resid_bd (by omega) hr)]
        exact hβ

end N4

end BridgePlan.Finite
