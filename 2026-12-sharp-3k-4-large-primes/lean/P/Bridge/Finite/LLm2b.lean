import P.Bridge.Finite.LLm2a

/-!
# Lemma L, the case `l = m − 2`: a period of the reduced sum (w4b l.1238–1245)

If the reduced sum `S = T mod n` (`n = m − 3`) has a period of order `h ≥ 2` (Kneser), then
`|S| = n − h`, both reductions fill complementary numbers of classes modulo `K = n/h` up to one missing
point of `A` (`i = 1`, `j = 0`), `ε = 2` and `b = a + 1`. The data are collected in `P2`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The data of a periodic reduced sum in the case `l = m − 2`. -/
structure P2 (l m a b p : ℤ) (A B : Finset ℤ) (h K t : ℤ) : Prop where
  m2 : M2 l m a b p A B
  hh : 3 ≤ h
  hK : 0 < K
  hn : m - 3 = h * K
  hKt : K = 2 * t
  hba : b = a + 1
  h3B : (3 : ℤ) ∈ B
  hnB : m - 3 ∈ B
  hS : ((resid (A + B) (m - 3)).card : ℤ) = m - 3 - h
  hSK : ((resid (A + B) K).card : ℤ) = K - 1
  hV : ((resid B K).card : ℤ) = t
  hU : ((resid A K).card : ℤ) = t
  hA'' : ((resid A (m - 3)).card : ℤ) = h * t - 1
  hB'' : ((resid B (m - 3)).card : ℤ) = h * t
  hBfull : ∀ r, 0 ≤ r → r < m - 3 → r % K ∈ resid B K → r ∈ resid B (m - 3)

namespace M2

variable {l m a b p : ℤ} {A B : Finset ℤ} (h : M2 l m a b p A B)
include h

set_option maxHeartbeats 1600000 in
/-- Kneser on the reductions modulo `n`: aperiodic bound, or the periodic data `P2`. -/
theorem kneser_case (hK : KneserRes) :
    ((resid A (m - 3)).card : ℤ) + (resid B (m - 3)).card ≤ (resid (A + B) (m - 3)).card + 1 ∨
    ∃ hk K t, P2 l m a b p A B hk K t := by
  obtain ⟨ha, hab, hm, hl, hm26⟩ := h.basics
  obtain ⟨n, hn⟩ : ∃ n, n = m - 3 := ⟨_, rfl⟩
  have hA := h.cardA; have hB := h.cardB; have hSle := h.S_le; have hε := h.eps_pos
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ,
      ε = ((({0, 3} : Finset ℤ)).filter (fun y => y ∈ B ∧ y + (m - 3) ∈ B)).card := ⟨_, rfl⟩
  rw [← hεdef] at hB hε
  have hε2 : ε ≤ 2 := by
    have := card_filter_le ({0, 3} : Finset ℤ) (fun y => y ∈ B ∧ y + (m - 3) ∈ B)
    rw [card_pair (by norm_num)] at this; omega
  rw [← hn] at hA hB hSle ⊢
  have hnpos : 0 < n := by omega
  have hD : resid (resid A n + resid B n) n = resid (A + B) n := resid_add A B n
  have h0A' : (0 : ℤ) ∈ resid A n := mem_resid.2 ⟨0, h.ld.h0A, by simp⟩
  have h0B' : (0 : ℤ) ∈ resid B n := mem_resid.2 ⟨0, h.ld.h0B, by simp⟩
  obtain ⟨hk, hk0, hkn, hkS0, hkcl0, hkK0⟩ := hK n (resid A n) (resid B n) hnpos ⟨0, h0A'⟩
    ⟨0, h0B'⟩ (fun x hx => resid_bd hnpos hx) (fun x hx => resid_bd hnpos hx)
  have hkcl : ∀ z ∈ resid (A + B) n, (z + n / hk) % n ∈ resid (A + B) n := by
    rw [← hD]; exact hkcl0
  have hkK : ((resid A n).card : ℤ) + (resid B n).card ≤ (resid (A + B) n).card + hk := by
    rw [← hD]; exact hkK0
  have hkS : hk ∣ ((resid (A + B) n).card : ℤ) := by rw [← hD]; exact_mod_cast hkS0
  by_cases hk1 : hk = 1
  · left; rw [hk1] at hkK; exact hkK
  right
  obtain ⟨K, hKdef⟩ := hkn
  have hKpos : 0 < K := by
    rcases lt_trichotomy K 0 with h' | h' | h'
    · nlinarith
    · rw [h'] at hKdef; omega
    · exact h'
  have hk2 : 2 ≤ hk := by omega
  have hnK : n / hk = K := by rw [hKdef]; exact Int.mul_ediv_cancel_left _ (by omega)
  rw [hnK] at hkcl
  have hKn : K ∣ n := ⟨hk, by rw [hKdef]; ring⟩
  -- `|S| = n − hk`
  obtain ⟨s', hs'⟩ := hkS
  have hSeq : ((resid (A + B) n).card : ℤ) = n - hk := by
    have h1 : hk * s' ≤ hk * K - 2 := by rw [← hs', ← hKdef]; omega
    have h2 : hk * K - hk - 1 ≤ hk * s' := by rw [← hs', ← hKdef]; push_cast at hA hB; omega
    have : s' = K - 1 := by
      have : s' < K := by by_contra hc; push Not at hc; nlinarith
      have : K - 2 < s' := by by_contra hc; push Not at hc; nlinarith
      omega
    rw [hs', this, hKdef]; ring
  have hhb : b - a + 2 ≤ hk := by omega
  have hSb : ∀ z ∈ resid (A + B) n, 0 ≤ z ∧ z < n := fun z hz => resid_bd hnpos hz
  have hpre := closed_preimage hKpos hnpos hKn hSb hkcl
  -- the classes of `S`
  have hSK : ((resid (A + B) K).card : ℤ) = K - 1 := by
    have hle : ((resid (A + B) n).card : ℤ) ≤ hk * (resid (resid (A + B) n) K).card :=
      card_le_hk_mul _ K hk n hKpos hk0 (by rw [hKdef]; ring) hSb
    rw [resid_resid _ hKn] at hle
    have hlt : ((resid (A + B) K).card : ℤ) < K := by
      by_contra hc; push Not at hc
      have hall : ∀ c, 0 ≤ c → c < K → c ∈ resid (A + B) K := by
        intro c h0 h1
        by_contra hcn
        have hsub : resid (A + B) K ⊆ (Ico 0 K).erase c := fun z hz => by
          have := resid_bd hKpos hz
          exact mem_erase.2 ⟨fun e => hcn (e ▸ hz), mem_Ico.2 this⟩
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_Ico.2 ⟨h0, h1⟩), Int.card_Ico] at this
        omega
      have hsub : Ico 0 n ⊆ resid (A + B) n := fun r hr => by
        obtain ⟨h0, h1⟩ := mem_Ico.1 hr
        apply hpre r h0 h1
        rw [resid_resid _ hKn]
        exact hall _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hKpos)
      have := card_le_card hsub
      rw [Int.card_Ico] at this; omega
    rw [hSeq, hKdef] at hle
    have : K - 1 ≤ ((resid (A + B) K).card : ℤ) := by
      by_contra hc; push Not at hc
      have : hk * ((resid (A + B) K).card : ℤ) ≤ hk * (K - 2) := by
        apply mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
    omega
  -- the reductions modulo `K`
  set U := resid A K with hUdef
  set V := resid B K with hVdef
  have hAb : ∀ x ∈ resid A n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hnpos hx
  have hBb : ∀ x ∈ resid B n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hnpos hx
  have hAU : ((resid A n).card : ℤ) ≤ hk * U.card := by
    have := card_le_hk_mul (resid A n) K hk n hKpos hk0 (by rw [hKdef]; ring) hAb
    rwa [resid_resid _ hKn] at this
  have hBV : ((resid B n).card : ℤ) ≤ hk * V.card := by
    have := card_le_hk_mul (resid B n) K hk n hKpos hk0 (by rw [hKdef]; ring) hBb
    rwa [resid_resid _ hKn] at this
  have hUV : (U.card : ℤ) + V.card ≤ K := by
    by_contra hc; push Not at hc
    have hfull := full_sum U V K hKpos (fun x hx => resid_bd hKpos hx)
      (fun x hx => resid_bd hKpos hx) hc
    rw [resid_add] at hfull
    have hsub : Ico 0 K ⊆ resid (A + B) K := fun r hr => by
      obtain ⟨h0, h1⟩ := mem_Ico.1 hr; exact hfull r h0 h1
    have := card_le_card hsub
    rw [Int.card_Ico] at this; omega
  -- deficits
  have hsumle : hk * (U.card : ℤ) + hk * V.card ≤ n := by
    rw [← mul_add, hKdef]; exact mul_le_mul_of_nonneg_left hUV (by omega)
  have hVU : (V.card : ℤ) = U.card := by
    have hup : hk * ((V.card : ℤ) - U.card) < hk := by
      rw [mul_sub]; push_cast at hA hB; omega
    have hlo : -hk < hk * ((V.card : ℤ) - U.card) := by
      rw [mul_sub]; push_cast at hA hB; omega
    have h1 : (V.card : ℤ) - U.card < 1 := by by_contra hc; push Not at hc; nlinarith
    have h2 : -1 < (V.card : ℤ) - U.card := by by_contra hc; push Not at hc; nlinarith
    omega
  have hkV : hk * (V.card : ℤ) = hk * U.card := by rw [hVU]
  have hε2' : ε = 2 := by
    by_contra hc
    have hε1 : ε = 1 := by omega
    rw [hε1] at hB; push_cast at hA hB; omega
  rw [hε2'] at hB; push_cast at hA hB
  have hba : b = a + 1 := by
    by_contra hc
    have hba : b = a := by omega
    have e2 : hk * (K - U.card - V.card) = 1 := by
      have : hk * (U.card : ℤ) + hk * V.card = n - 1 := by omega
      rw [mul_sub, mul_sub, ← hKdef]; omega
    have : 0 < K - (U.card : ℤ) - V.card := by
      by_contra hc'; push Not at hc'; nlinarith
    nlinarith
  have hUt : K = 2 * (U.card : ℤ) := by
    have e : hk * ((U.card : ℤ) + V.card) = hk * K := by rw [mul_add, ← hKdef]; omega
    have := mul_left_cancel₀ (show hk ≠ 0 by omega) e
    omega
  -- `3, n ∈ B`
  have hmem : ∀ y ∈ ({0, 3} : Finset ℤ), y ∈ B ∧ y + (m - 3) ∈ B := by
    have heq := eq_of_subset_of_card_le (filter_subset (fun y => y ∈ B ∧ y + (m - 3) ∈ B)
      ({0, 3} : Finset ℤ)) (by rw [card_pair (by norm_num)]; omega)
    intro y hy
    rw [← heq] at hy; exact (mem_filter.1 hy).2
  have h3B := (hmem 3 (by simp)).1
  have hnB : m - 3 ∈ B := by simpa using (hmem 0 (by simp)).2
  have e1 : m - 3 = hk * K := by rw [← hn]; exact hKdef
  have e2 : ((resid (A + B) (m - 3)).card : ℤ) = m - 3 - hk := by rw [← hn]; exact hSeq
  have e3 : ((resid A (m - 3)).card : ℤ) = hk * U.card - 1 := by rw [← hn]; omega
  have e4 : ((resid B (m - 3)).card : ℤ) = hk * U.card := by rw [← hn, ← hVU]; omega
  refine ⟨hk, K, U.card, ⟨h, by omega, hKpos, e1, hUt, hba, h3B, hnB, e2, hSK, by rw [hVU], rfl,
    e3, e4, ?_⟩⟩
  rw [← hn]
  have e4' : ((resid B n).card : ℤ) = hk * V.card := by rw [hkV]; omega
  have := full_classes (X := resid B n) hKpos hk0 (by rw [hKdef]; ring) hBb (by
    rw [resid_resid _ hKn]; exact e4')
  intro r h0 h1 hr
  exact this r h0 h1 (by rwa [resid_resid _ hKn])

end M2

end BridgePlan.Finite
