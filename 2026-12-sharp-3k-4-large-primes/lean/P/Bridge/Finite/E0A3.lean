import P.Bridge.Finite.E0A2

/-!
# Prop E0 (a): the aperiodic sum (w4b l.760–780), assembly

Kemperman on `(P, Q)`: an elementary pair gives a height; a quasi-period of order `≥ 3` goes to the
quotient test (`ED.quasi_big`); a quasi-period of order two (`n = 2K`): Kemperman again on the
quotient pair `(U, V)` modulo `K`, critical with `x₀ + y₀` uniquely represented. An elementary quotient
pair gives a height (its sum is not full by `full_quot`, and type (IV) has no unique representation);
a quasi-period `k₂ ∣ K` gives the quotient test modulo `k₂` with at most one missing point (`defic`,
`not_both`), as `n/k₂ ≥ 4 > 1 + β + η` and `n/k₂ − η ≥ 3 > k`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace ED

variable {n : ℤ} {A B : Finset ℤ} (h : ED n A B)
include h

set_option maxHeartbeats 1600000 in
/-- **The aperiodic case** of Prop E0 (a). -/
theorem aper (hK : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp)
    (hap : Aper n (resid (A + B) n)) : ∃ k' : ℕ, (k' : ℤ) ∣ n ∧ HasHeightMod A B k' := by
  have hn := h.npos
  obtain ⟨hcrit, hβk⟩ := h.aper_sizes hK hap
  have hβ0 := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  have hu := h.hu; have huv := h.huv; have hkk := h.hk; have hc := h.hc
  rcases hKem n (resid A n) (resid B n) hn h.Pb h.Qb ⟨0, h.h0P⟩ ⟨0, h.h0Q⟩
      (by rw [h.sumD]; omega) (Or.inl (by rw [h.sumD]; exact hap)) with
    hE | ⟨K, hK2, hKn, hKd, x0, hx0, y0, hy0, hfP, hfQ, hcr, huq⟩
  · refine res_goal hn (dvd_refl n) ?_
    refine elem_gen hn h.Pb h.Qb h.h0P h.h0Q (by omega) (by omega) h.sub (by rw [h.sumD]; omega)
      (by rw [h.sumD]; omega) (fun h' => by rw [h.sumD] at h'; omega) hE
  have hK0 : 0 < K := by omega
  obtain ⟨q, hq⟩ := hKd
  have hq0 : 0 < q := by
    rcases lt_trichotomy q 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hq; omega
    · exact h'
  have hnK : n / K = q := by rw [hq]; exact Int.mul_ediv_cancel_left _ (by omega)
  have hq2 : 2 ≤ q := by
    by_contra hc'; have : q = 1 := by omega
    rw [this, mul_one] at hq; omega
  by_cases h3 : 3 ≤ q
  · exact h.quasi_big hK hQL hTS hap hK2 ⟨q, hq⟩ (by omega) hx0 hy0 hfP hfQ hcr huq
  have hq2' : q = 2 := by omega
  have hn2 : n = 2 * K := by rw [hq, hq2']; ring
  have hKd : K ∣ n := ⟨2, by omega⟩
  rw [resid_resid A hKd, resid_resid B hKd] at hcr
  have hcr' : ((resid (resid A K + resid B K) K).card : ℤ) + 1 =
      (resid A K).card + (resid B K).card := hcr
  have hWe : resid (resid A K + resid B K) K = resid (A + B) K := resid_add A B K
  have hα : x0 % K ∈ resid A K := by rw [← resid_resid A hKd]; exact mem_resid.2 ⟨x0, hx0, rfl⟩
  have hβ : y0 % K ∈ resid B K := by rw [← resid_resid B hKd]; exact mem_resid.2 ⟨y0, hy0, rfl⟩
  have hUq := huqK hKd huq
  have hWK : ((resid (A + B) K).card : ℤ) < K := by
    have hle : ((resid (A + B) K).card : ℤ) ≤ K := by
      have := card_le_card (show resid (A + B) K ⊆ Ico 0 K from fun z hz =>
        mem_Ico.2 (resid_bd hK0 hz))
      rw [Int.card_Ico] at this; omega
    rcases lt_or_eq_of_le hle with h' | h'
    · exact h'
    · have := full_quot hK0 hn2 hx0 hy0 hfP hfQ huq h'; omega
  rcases hKem K (resid A K) (resid B K) hK0 (fun x hx => resid_bd hK0 hx)
      (fun x hx => resid_bd hK0 hx) ⟨_, hα⟩ ⟨_, hβ⟩ hcr' (Or.inr ⟨_, hα, _, hβ, hUq⟩) with
    hE | ⟨k2, hk22, hk2K, hk2d, x0', hx0', y0', hy0', fU, fV, hcr2, huq2⟩
  · -- an elementary quotient pair
    have hU2 : 2 ≤ (resid A K).card := by
      have := card_le_hk_mul (resid A n) K 2 n hK0 two_pos (by rw [hn2]; ring) h.Pb
      rw [resid_resid A hKd] at this; omega
    have hV2 : 2 ≤ (resid B K).card := by
      have := card_le_hk_mul (resid B n) K 2 n hK0 two_pos (by rw [hn2]; ring) h.Qb
      rw [resid_resid B hKd] at this; omega
    have hR := elem_gen hK0 (fun x hx => resid_bd hK0 hx) (fun x hx => resid_bd hK0 hx)
      (by rw [← resid_resid A hKd]; exact mem_resid.2 ⟨0, h.h0P, by simp⟩)
      (by rw [← resid_resid B hKd]; exact mem_resid.2 ⟨0, h.h0Q, by simp⟩) hU2 hV2
      (fun g hg hgK hall => h.sub g hg (dvd_trans hgK hKd) (fun x hx => by
        rcases mem_union.1 hx with hx | hx
        · have := hall (x % K) (mem_union.2 (Or.inl (by
            rw [← resid_resid A hKd]; exact mem_resid.2 ⟨x, hx, rfl⟩)))
          rwa [Int.emod_emod_of_dvd _ hgK] at this
        · have := hall (x % K) (mem_union.2 (Or.inr (by
            rw [← resid_resid B hKd]; exact mem_resid.2 ⟨x, hx, rfl⟩)))
          rwa [Int.emod_emod_of_dvd _ hgK] at this))
      hcr' (by rw [hWe]; exact hWK)
      (fun ⟨_, h'⟩ => by
        obtain ⟨X', hX', Y', hY', hne, e⟩ := h' _ hα _ hβ
        exact hne (hUq X' hX' Y' hY' e).1) hE
    exact res_goal hK0 hKd hR
  -- a quasi-period `k₂` of the quotient pair
  have hk20 : 0 < k2 := by omega
  have hk2n : k2 ∣ n := dvd_trans hk2d hKd
  obtain ⟨q2, hq2e⟩ := hk2d
  have hq20 : 2 ≤ q2 := by
    by_contra hc'; push Not at hc'
    have : K ≤ k2 := by
      rcases lt_trichotomy q2 1 with h' | h' | h'
      · have : q2 ≤ 0 := by omega
        nlinarith
      · rw [hq2e, h', mul_one]
      · omega
    omega
  have hnk2 : n / k2 = 2 * q2 := by
    rw [hn2, hq2e, show 2 * (k2 * q2) = k2 * (2 * q2) by ring]
    exact Int.mul_ediv_cancel_left _ (by omega)
  have hk2d : k2 ∣ K := ⟨q2, hq2e⟩
  have hnb := not_both hK0 hKd hk20 hk2K hk2d hx0 hy0 huq fU fV
  rw [resid_resid A hk2d, resid_resid B hk2d, resid_add] at hcr2
  have hR := qtest (A := A) (B := B) (K := k2) (α := x0' % k2) (β' := y0' % k2)
    (ηA := if x0 % k2 = x0' % k2 then 0 else 1) (ηB := if y0 % k2 = y0' % k2 then 0 else 1)
    (k := ((resid A n ∪ resid B n).card : ℤ) - (resid A n).card) hQL hTS hn hk22 hk2n h.h0P h.h0Q
    h.hgen (by rw [← resid_resid A hk2d]; exact mem_resid.2 ⟨x0', hx0', rfl⟩)
    (by rw [← resid_resid B hk2d]; exact mem_resid.2 ⟨y0', hy0', rfl⟩)
    (fun X hX hXα => defic hK0 hn2 hk20 hk2d hx0 hfP fU hX hXα)
    (fun Y hY hYβ => defic hK0 hn2 hk20 hk2d hy0 hfQ fV hY hYβ)
    hcr2
    (by
      intro X hX Y hY e
      rw [← resid_resid A hk2d] at hX; rw [← resid_resid B hk2d] at hY
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      exact huq2 x hx y hy (by rw [Int.add_emod, e, ← Int.add_emod]))
    (by rw [hnk2]; split_ifs <;> omega) (by rw [hnk2]; split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) (by omega)
  exact res_goal hk20 hk2n hR

end ED

end BridgePlan.Finite
