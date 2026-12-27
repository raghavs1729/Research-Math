import P.Bridge.Finite.LNo42a
import P.Bridge.Finite.LKneser
import P.Bridge.Finite.LCase3

/-!
# Lemma L, no neighbour, step (iv.3): `2, N ∉ B`, `q = N` (w4b l.1221–1229)

The duplication is at `2`; `2 ∈ A`, `n = m − 3 ∈ A`, and `n ∈ B` (else `z = n` and a second
duplication at `n`). Modulo `n`: `|A mod n| = a − 2`; the pairs from `B ∪ (B + 2)` make the reduced
sum lose `b + ρ₂(B) ≥ a + 4`, so it has at most `n − 2` elements; `3 ∈ B` (else Kneser gives a
period dividing `a − 2` and `a − 1`); a period would make the sum full (both reductions have
`(n − 1)/2` elements); so `ρ₂(B) = 4`, which the odd numbers of `[3, n]` do not allow.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The odd numbers of `[3, 2k + 1]`. -/
theorem card_odd_Icc (k : ℤ) (hk : 1 ≤ k) :
    (((Icc 3 (2 * k + 1)).filter (fun s => s % 2 = 1)).card : ℤ) = k := by
  have e : (Icc 3 (2 * k + 1)).filter (fun s => s % 2 = 1) =
      (range k.toNat).image (fun i : ℕ => 3 + 2 * (i : ℤ)) := by
    ext s
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨((s - 3) / 2).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [e, card_image_of_injective _ (fun i j e' => by simp at e'; exact_mod_cast e')]
  simp; omega

namespace N4

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : N4 l m a b p q A B)
include h

set_option maxHeartbeats 1600000 in
theorem case43 (hK : KneserRes) (h2B : (2 : ℤ) ∉ B) (hNB : l - 1 ∉ B) (hqN : q = l - 1)
    (hnf : ¬ FewRuns A B m) : False := by
  have hl := h.lpos; have hlm := h.nb.hl; have hm := h.nb.lq.ld.hm; have hba := h.ba
  have ha := h.nb.lq.ld.ha
  have hq := h.nb.lq
  have hAb : ∀ x ∈ A, 0 ≤ x ∧ x ≤ l := fun x hx => h.nb.lq.ld.hA x hx
  have hBb : ∀ y ∈ B, 0 ≤ y ∧ y ≤ m := fun y hy => h.nb.lq.ld.hB y hy
  have hm1B := h.nb.hm1B; have h1B := h.nb.h1B
  have hA1 := h.A1; have hAl1 := h.Al1
  set n := m - 3 with hn
  have hT2 := (h.nb.two_mem h.hbig).1
  have hTp := (h.nb.two_mem h.hbig).2
  -- duplication at `2`
  have hdup2 : (2 : ℤ) + l ∈ A + B := by
    rcases h.at2 with ⟨h2B', -⟩ | ⟨-, hq', -⟩ | ⟨-, -, hd⟩
    · exact absurd h2B' h2B
    · omega
    · exact hd
  -- `2 ∈ A`, `n ∈ A`
  have hA2 : (2 : ℤ) ∈ A := by
    obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 hT2
    have := hAb x hx; have := hBb y hy
    rcases (show (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0) by omega) with
      ⟨-, e2⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
    · exact absurd (e2 ▸ hy) h2B
    · exact absurd (e1 ▸ hx) hA1
    · rwa [← e1]
  have hnA : n ∈ A := by
    obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 hTp
    have := hAb x hx; have := hBb y hy
    rcases (show (x = n ∧ y = m) ∨ (x = m - 2 ∧ y = m - 1) ∨ (x = m - 1 ∧ y = m - 2) by omega) with
      ⟨e1, -⟩ | ⟨-, e2⟩ | ⟨-, e2⟩
    · rwa [← e1]
    · exact absurd (e2 ▸ hy) hm1B
    · exact absurd (e2 ▸ hy) (by rw [show m - 2 = l - 1 by omega]; exact hNB)
  -- `n ∈ B`
  have hnB : n ∈ B := by
    by_contra hnB
    obtain ⟨z, hzF, hzB, hz0, hzu⟩ := hq.exists_z
    have hnF : inF q m A n := by
      refine ⟨by omega, by omega, ?_⟩
      rw [hqN, show l - 1 - n = 1 by omega, Int.emod_eq_of_lt (by norm_num) (by omega)]; exact hA1
    have hzn : z = n := (hzu n hnF hnB).symm
    have hn1A : n - 1 ∈ A := by
      by_contra hc
      have h2F : inF q m A 2 := by
        refine ⟨by norm_num, by omega, ?_⟩
        rw [hqN, Int.emod_eq_of_lt (by omega) (by omega), show l - 1 - 2 = n - 1 by omega]; exact hc
      have := hzu 2 h2F h2B
      omega
    have e := h.upper (s := n) (by omega) (by omega)
    rw [ind_pos (h.nb.lq.ld.inA hn1A).1, ind_pos hn1A, if_neg (by omega)] at e
    have hnl : n + l ∈ A + B := ind_eq_one.1 (by omega)
    have := h.dup_unique (s := n) (s' := 2) (by omega) (by omega) hnB (h.nb.lq.ld.inA hnA).1 hnl
      le_rfl (by omega) h2B hT2 hdup2
    omega
  have hnpos : 0 < n := by omega
  -- `|A mod n| = a − 2`
  have hcA : ((resid A n).card : ℤ) = a - 2 := by
    have hres : resid A n = (A.filter (· < n)).image (· % n) := by
      ext s; simp only [resid, mem_image, mem_filter]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have := hAb x hx
        by_cases hxn : x < n
        · exact ⟨x, ⟨hx, hxn⟩, rfl⟩
        · rcases (show x = n ∨ x = n + 1 ∨ x = n + 2 by omega) with e | e | e
          · exact ⟨0, ⟨h.nb.lq.ld.h0A, by omega⟩, by rw [e, Int.emod_self]; simp⟩
          · exact absurd (e ▸ hx) (by rw [show n + 1 = l - 1 by omega]; exact hAl1)
          · exact ⟨2, ⟨hA2, by omega⟩, by rw [e, show n + 2 = 2 + n * 1 by ring,
              Int.add_mul_emod_self_left]⟩
      · rintro ⟨x, ⟨hx, -⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    have hfc : ((A.filter (· < n)).card : ℤ) = a - 2 := by
      have : A.filter (· < n) = (A.erase n).erase l := by
        ext x; simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hx, hxn⟩; exact ⟨by omega, by omega, hx⟩
        · rintro ⟨hxl, hxn, hx⟩
          refine ⟨hx, ?_⟩
          have := hAb x hx
          by_contra hc
          have : x = n + 1 := by omega
          exact hAl1 (by rw [show l - 1 = x by omega]; exact hx)
      rw [this, card_erase_of_mem (mem_erase.2 ⟨by omega, h.nb.lq.ld.hlA⟩), card_erase_of_mem hnA]
      have := h.nb.lq.ld.hcA
      have : 2 ≤ A.card := by
        have := card_le_card (show ({n, l} : Finset ℤ) ⊆ A by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hnA
          · exact h.nb.lq.ld.hlA)
        rwa [card_pair (by omega)] at this
      omega
    rw [hres, card_image_of_injOn, hfc]
    intro x hx y hy e
    have hx' := hAb x (mem_filter.1 hx).1; have hy' := hAb y (mem_filter.1 hy).1
    simp only at e
    rwa [Int.emod_eq_of_lt hx'.1 (mem_filter.1 hx).2, Int.emod_eq_of_lt hy'.1 (mem_filter.1 hy).2] at e
  -- the shift loss
  have hT : ((A + B).card : ℤ) = 3 * a - 1 := by rw [h.nb.lq.ld.hT, hm, hba]; ring
  have hF := shift_loss (A + B) (B ∪ B.image (· + 2)) n hnpos
    (union_subset (fun y hy => by simpa using h.nb.lq.ld.mem_T h.nb.lq.ld.h0A hy) (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; rw [show y + 2 = 2 + y by ring]
      exact h.nb.lq.ld.mem_T hA2 hy))
    (fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · rw [show z + n = n + z by ring]; exact h.nb.lq.ld.mem_T hnA hz
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        rw [show y + 2 + n = l + y by omega]; exact h.nb.lq.ld.mem_T h.nb.lq.ld.hlA hy)
  rw [card_union_shift] at hF
  have hr2 : 4 ≤ zruns B 2 := by
    by_contra hc
    exact hnf ⟨2, by norm_num, by omega, Or.inr (by omega)⟩
  have hcB0 := h.nb.lq.ld.hcB
  have hS : ((resid (A + B) n).card : ℤ) ≤ n - 2 := by push_cast at hF; omega
  -- `3 ∈ B`
  have h3B : (3 : ℤ) ∈ B := by
    by_contra h3B
    have hcB : ((resid B n).card : ℤ) = a - 1 := by
      have hres : resid B n = (B.erase n).image (· % n) := by
        ext s; simp only [resid, mem_image, mem_erase]
        constructor
        · rintro ⟨y, hy, rfl⟩
          by_cases hyn : y = n
          · exact ⟨0, ⟨by omega, h.nb.lq.ld.h0B⟩, by rw [hyn, Int.emod_self]; simp⟩
          · exact ⟨y, ⟨hyn, hy⟩, rfl⟩
        · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      rw [hres, card_image_of_injOn, card_erase_of_mem hnB]
      · have : 1 ≤ B.card := card_pos.2 ⟨0, h.nb.lq.ld.h0B⟩
        omega
      · intro x hx y hy e
        simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
        have hx' := hBb x hx.1; have hy' := hBb y hy.1
        simp only at e
        have hd : n ∣ x - y := Int.ModEq.dvd e.symm
        obtain ⟨k, hk⟩ := hd
        have : k = 0 ∨ k = 1 ∨ k = -1 := by
          have : -1 ≤ k := by by_contra hc; push Not at hc; nlinarith
          have : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith
          omega
        rcases this with rfl | rfl | rfl
        · linarith
        · exfalso
          have hxy : x = y + n := by linarith
          have hy3 : y ≤ 3 := by omega
          rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 by omega) with e1 | e1 | e1 | e1
          · exact hx.2 (by omega)
          · exact h1B (e1 ▸ hy.1)
          · exact h2B (e1 ▸ hy.1)
          · exact h3B (e1 ▸ hy.1)
        · exfalso
          have hxy : y = x + n := by linarith
          have hx3 : x ≤ 3 := by omega
          rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with e1 | e1 | e1 | e1
          · exact hy.2 (by omega)
          · exact h1B (e1 ▸ hx.1)
          · exact h2B (e1 ▸ hx.1)
          · exact h3B (e1 ▸ hx.1)
    rcases kneser_struct hK hnpos h.nb.lq.ld.h0A h.nb.lq.ld.h0B (by rw [hcA, hcB]; omega) with
      hbig | ⟨hk, K, hk2, hK0, hnK, -, hAeq, hBeq, -⟩
    · omega
    have h1 : hk ∣ a - 2 := ⟨_, by rw [← hcA]; exact hAeq⟩
    have h2 : hk ∣ a - 1 := ⟨_, by rw [← hcB]; exact hBeq⟩
    have := Int.le_of_dvd one_pos (by have := dvd_sub h2 h1; simpa using this)
    omega
  -- `|B mod n| = a − 2`
  have hcB : ((resid B n).card : ℤ) = a - 2 := by
    have hres : resid B n = ((B.erase n).erase m).image (· % n) := by
      ext s; simp only [resid, mem_image, mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hyn : y = n
        · exact ⟨0, ⟨by omega, by omega, h.nb.lq.ld.h0B⟩, by rw [hyn, Int.emod_self]; simp⟩
        · by_cases hym : y = m
          · exact ⟨3, ⟨by omega, by omega, h3B⟩, by
              rw [hym, show m = 3 + n * 1 by omega, Int.add_mul_emod_self_left]⟩
          · exact ⟨y, ⟨hym, hyn, hy⟩, rfl⟩
      · rintro ⟨y, ⟨-, -, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    rw [hres, card_image_of_injOn, card_erase_of_mem (mem_erase.2 ⟨by omega, h.nb.lq.ld.hmB⟩),
      card_erase_of_mem hnB]
    · have : 2 ≤ B.card := by
        have := card_le_card (show ({n, m} : Finset ℤ) ⊆ B by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hnB
          · exact h.nb.lq.ld.hmB)
        rwa [card_pair (by omega)] at this
      omega
    · intro x hx y hy e
      simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
      have hx' := hBb x hx.1.1; have hy' := hBb y hy.1.1
      have hxlt : x < n := by
        by_contra hc
        rcases (show x = n ∨ x = n + 1 ∨ x = n + 2 ∨ x = n + 3 by omega) with e1 | e1 | e1 | e1
        · exact hx.1.2 e1
        · exact hNB (by rw [show l - 1 = x by omega]; exact hx.1.1)
        · exact hm1B (by rw [show m - 1 = x by omega]; exact hx.1.1)
        · exact hx.2 (by omega)
      have hylt : y < n := by
        by_contra hc
        rcases (show y = n ∨ y = n + 1 ∨ y = n + 2 ∨ y = n + 3 by omega) with e1 | e1 | e1 | e1
        · exact hy.1.2 e1
        · exact hNB (by rw [show l - 1 = y by omega]; exact hy.1.1)
        · exact hm1B (by rw [show m - 1 = y by omega]; exact hy.1.1)
        · exact hy.2 (by omega)
      simp only at e
      rwa [Int.emod_eq_of_lt hx'.1 hxlt, Int.emod_eq_of_lt hy'.1 hylt] at e
  -- no period: `|S| = n − 2`
  have hSeq : ((resid (A + B) n).card : ℤ) = n - 2 := by
    have hD : resid (resid A n + resid B n) n = resid (A + B) n := resid_add A B n
    have h0A' : (0 : ℤ) ∈ resid A n := mem_resid.2 ⟨0, h.nb.lq.ld.h0A, by simp⟩
    have h0B' : (0 : ℤ) ∈ resid B n := mem_resid.2 ⟨0, h.nb.lq.ld.h0B, by simp⟩
    obtain ⟨hk, hk0, hkn, -, hkcl0, hkK0⟩ := hK n (resid A n) (resid B n) hnpos ⟨0, h0A'⟩ ⟨0, h0B'⟩
      (fun x hx => resid_bd hnpos hx) (fun x hx => resid_bd hnpos hx)
    have hkcl : ∀ z ∈ resid (A + B) n, (z + n / hk) % n ∈ resid (A + B) n := by rw [← hD]; exact hkcl0
    have hkK : ((resid A n).card : ℤ) + (resid B n).card ≤ (resid (A + B) n).card + hk := by
      rw [← hD]; exact hkK0
    by_cases hk1 : hk = 1
    · rw [hk1] at hkK; omega
    exfalso
    obtain ⟨K, hK⟩ := hkn
    have hKpos : 0 < K := by
      rcases lt_trichotomy K 0 with h' | h' | h'
      · nlinarith
      · rw [h'] at hK; omega
      · exact h'
    have hk3 : 3 ≤ hk := by
      have : hk ≠ 2 := by intro e; rw [e] at hK; omega
      omega
    have hKodd : K % 2 = 1 := by
      rcases Int.even_or_odd K with ⟨j, hj⟩ | ⟨j, hj⟩
      · exfalso
        have : n = 2 * (hk * j) := by rw [hK, hj]; ring
        omega
      · omega
    have hnK : n / hk = K := by rw [hK]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have hbA := card_le_hk_mul (resid A n) K hk n hKpos hk0 (by rw [hK]; ring)
      (fun x hx => resid_bd hnpos hx)
    have hbB := card_le_hk_mul (resid B n) K hk n hKpos hk0 (by rw [hK]; ring)
      (fun x hx => resid_bd hnpos hx)
    have hU : K + 1 ≤ 2 * ((resid (resid A n) K).card : ℤ) := by
      by_contra hc; push Not at hc
      have hc' : 2 * ((resid (resid A n) K).card : ℤ) ≤ K - 1 := by omega
      have : 2 * ((resid A n).card : ℤ) ≤ hk * (K - 1) := by nlinarith
      nlinarith
    have hV : K + 1 ≤ 2 * ((resid (resid B n) K).card : ℤ) := by
      by_contra hc; push Not at hc
      have hc' : 2 * ((resid (resid B n) K).card : ℤ) ≤ K - 1 := by omega
      have : 2 * ((resid B n).card : ℤ) ≤ hk * (K - 1) := by nlinarith
      nlinarith
    have hKn : K ∣ n := ⟨hk, by rw [hK]; ring⟩
    have hfull := full_sum (resid (resid A n) K) (resid (resid B n) K) K hKpos
      (fun x hx => resid_bd hKpos hx) (fun x hx => resid_bd hKpos hx) (by omega)
    have hpre := closed_preimage hKpos hnpos hKn (fun z hz => resid_bd hnpos hz) hkcl
    have hsub : Ico 0 n ⊆ resid (A + B) n := by
      intro t ht
      obtain ⟨h0, h1⟩ := mem_Ico.1 ht
      apply hpre t h0 h1
      have := hfull (t % K) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hKpos)
      rw [resid_add, ← resid_resid (resid A n + resid B n) hKn, resid_add A B n,
        resid_resid (A + B) hKn] at this
      rw [resid_resid (A + B) hKn]; exact this
    have := card_le_card hsub
    rw [Int.card_Ico] at this
    omega
  have hr2' : zruns B 2 = 4 := by push_cast at hF; omega
  -- the structure of `B`
  obtain ⟨B', hB'⟩ : ∃ B' : Finset ℤ, B' = B.filter (fun y => 3 ≤ y ∧ y ≤ n) := ⟨_, rfl⟩
  have hBsplit : ∀ y ∈ B, y = 0 ∨ y = m ∨ y ∈ B' := by
    intro y hy
    have := hBb y hy
    by_cases hy0 : y = 0
    · left; exact hy0
    by_cases hym : y = m
    · right; left; exact hym
    right; right
    rw [hB']
    refine mem_filter.2 ⟨hy, ?_, ?_⟩
    · by_contra hc
      have e : y = 1 ∨ y = 2 := by clear * - this hc hy0; omega
      rcases e with e | e
      · exact h1B (e ▸ hy)
      · exact h2B (e ▸ hy)
    · by_contra hc
      have e : y = l - 1 ∨ y = m - 1 := by clear * - this hc hym hn hlm; omega
      rcases e with e | e
      · exact hNB (e ▸ hy)
      · exact hm1B (e ▸ hy)
  have hB'c : (B'.card : ℤ) = a - 2 := by
    have : B = insert 0 (insert m B') := by
      ext y
      simp only [mem_insert]
      constructor
      · intro hy; rcases hBsplit y hy with e | e | e
        · left; exact e
        · right; left; exact e
        · right; right; exact e
      · rintro (rfl | rfl | hy)
        · exact h.nb.lq.ld.h0B
        · exact h.nb.lq.ld.hmB
        · exact (mem_filter.1 (hB' ▸ hy)).1
    have hc := congrArg card this
    have hn1 : (0 : ℤ) ∉ insert m B' := by
      rw [mem_insert]; rintro (h' | h')
      · omega
      · have := (mem_filter.1 (hB' ▸ h')).2.1; omega
    have hn2 : m ∉ B' := by
      intro h'; have := (mem_filter.1 (hB' ▸ h')).2.2; omega
    rw [card_insert_of_notMem hn1, card_insert_of_notMem hn2] at hc
    omega
  subst hB'
  obtain ⟨St, hSt⟩ : ∃ St : Finset ℤ, St = B.filter (fun y => y - 2 ∉ B) := ⟨_, rfl⟩
  have hStc : St.card = 4 := by rw [hSt]; exact hr2'
  have h0St : (0 : ℤ) ∈ St := hSt ▸ mem_filter.2 ⟨h.nb.lq.ld.h0B, fun h' => by
    have := hBb _ h'; omega⟩
  have h3St : (3 : ℤ) ∈ St := hSt ▸ mem_filter.2 ⟨h3B, by simpa using h1B⟩
  have hmSt : m ∈ St := hSt ▸ mem_filter.2 ⟨h.nb.lq.ld.hmB, by rw [show m - 2 = l - 1 by omega]; exact hNB⟩
  have hodd := card_odd_Icc (a - 2) (by omega)
  rw [show 2 * (a - 2) + 1 = n by omega] at hodd
  by_cases hev : ∃ e ∈ (B.filter (fun y => 3 ≤ y ∧ y ≤ n)), e % 2 = 0
  · -- an even point: the odd numbers of `[3, n]` and the even point overfill `(B.filter (fun y => 3 ≤ y ∧ y ≤ n))`
    have hEv : ((B.filter (fun y => 3 ≤ y ∧ y ≤ n)).filter (fun y => y % 2 = 0)).Nonempty := by
      obtain ⟨e, he, hep⟩ := hev; exact ⟨e, mem_filter.2 ⟨he, hep⟩⟩
    set e0 := ((B.filter (fun y => 3 ≤ y ∧ y ≤ n)).filter (fun y => y % 2 = 0)).min' hEv
    have he0 := ((B.filter (fun y => 3 ≤ y ∧ y ≤ n)).filter (fun y => y % 2 = 0)).min'_mem hEv
    obtain ⟨he0B', he0p⟩ := mem_filter.1 he0
    obtain ⟨he0B, he03, he0n⟩ := mem_filter.1 he0B'
    have he0St : e0 ∈ St := hSt ▸ mem_filter.2 ⟨he0B, fun h' => by
      by_cases h3 : 3 ≤ e0 - 2
      · have := ((B.filter (fun y => 3 ≤ y ∧ y ≤ n)).filter (fun y => y % 2 = 0)).min'_le (e0 - 2)
          (mem_filter.2 ⟨mem_filter.2 ⟨h', h3, by omega⟩, by omega⟩)
        omega
      · rcases (show e0 - 2 = 1 ∨ e0 - 2 = 2 by omega) with e | e
        · omega
        · exact h2B (e ▸ h')⟩
    have hSt4 : St = {0, 3, m, e0} := by
      symm
      apply eq_of_subset_of_card_le
      · intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact h0St
        · exact h3St
        · exact hmSt
        · exact he0St
      · rw [hStc]
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
          card_pair (by omega)]
    -- every odd `s ∈ [5, n]` of `B` has `s − 2 ∈ B`
    have hstep : ∀ s ∈ B, 5 ≤ s → s ≤ n → s % 2 = 1 → s - 2 ∈ B := by
      intro s hs h5 hsn hsp
      by_contra h'
      have : s ∈ St := hSt ▸ mem_filter.2 ⟨hs, h'⟩
      rw [hSt4] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with e | e | e | e <;> omega
    have hall : ∀ k : ℕ, n - 2 * k ≥ 3 → n - 2 * k ∈ B := by
      intro k
      induction k with
      | zero => intro _; simpa using hnB
      | succ k ih =>
        intro hk
        have := hstep _ (ih (by push_cast at hk ⊢; omega)) (by push_cast at hk ⊢; omega)
          (by push_cast at hk ⊢; omega) (by push_cast at hk ⊢; omega)
        rwa [show n - 2 * (k : ℤ) - 2 = n - 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
    have hsub : insert e0 ((Icc 3 n).filter (fun s => s % 2 = 1)) ⊆ (B.filter (fun y => 3 ≤ y ∧ y ≤ n)) := by
      intro s hs
      rcases mem_insert.1 hs with rfl | hs
      · exact he0B'
      · obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
        obtain ⟨h3, hsn⟩ := mem_Icc.1 hs1
        refine mem_filter.2 ⟨?_, h3, hsn⟩
        have := hall ((n - s) / 2).toNat (by omega)
        rwa [show n - 2 * (((n - s) / 2).toNat : ℤ) = s by omega] at this
    have := card_le_card hsub
    rw [card_insert_of_notMem (by
      intro h'; have := (mem_filter.1 h').2; omega)] at this
    omega
  · -- only odd points: `(B.filter (fun y => 3 ≤ y ∧ y ≤ n))` is all the odd numbers of `[3, n]`, one run
    push Not at hev
    have hsub : (B.filter (fun y => 3 ≤ y ∧ y ≤ n)) ⊆ (Icc 3 n).filter (fun s => s % 2 = 1) := by
      intro s hs
      obtain ⟨-, h3, hsn⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨mem_Icc.2 ⟨h3, hsn⟩, by have := hev s hs; omega⟩
    have heq := eq_of_subset_of_card_le hsub (by omega)
    have hSt3 : St ⊆ {0, 3, m} := by
      intro y hy
      obtain ⟨hyB, hy2⟩ := mem_filter.1 (hSt ▸ hy)
      simp only [mem_insert, mem_singleton]
      rcases hBsplit y hyB with e | e | e
      · left; exact e
      · right; right; exact e
      · right; left
        obtain ⟨-, h3, hyn⟩ := mem_filter.1 e
        by_contra hy3
        have hyodd : y % 2 = 1 := by
          have := hev y e; omega
        apply hy2
        have : y - 2 ∈ (B.filter (fun y => 3 ≤ y ∧ y ≤ n)) := by
          rw [heq]; exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        exact (mem_filter.1 this).1
    have := card_le_card hSt3
    have := card_le_three (a := (0 : ℤ)) (b := 3) (c := m)
    omega

end N4

end BridgePlan.Finite
