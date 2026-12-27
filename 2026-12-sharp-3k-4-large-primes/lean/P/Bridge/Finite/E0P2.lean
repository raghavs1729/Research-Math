import P.Bridge.Finite.E0P1

/-!
# Prop E0 (a): the periodic sum, Kemperman on the images (w4b l.786–795)

With `u', v' ≥ 3`, Kemperman's theorem on the critical pair `(U, V)` modulo `K` (aperiodic sum `W`):
a proper quasi-period `k' ∣ K` lifts to `H'` of order `n/k' ≥ 2h`, and `P, Q` are unions of
`H'`-classes up to `i`, `j` missing points apart from one class each (`miss_le`), so the quotient test
applies (`EP.quasi`). An elementary pair gives a height unless it is of type (IV) (`EP.kem`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Missing points in a class modulo `k' ∣ K` that is full in `U = P mod K`. -/
theorem miss_le {A : Finset ℤ} {n K k' x0' Z : ℤ} (hn : 0 < n) (hK : 0 < K) (hKd : K ∣ n)
    (hk' : 0 < k') (hk'd : k' ∣ K)
    (fU : ∀ x ∈ resid A K, x % k' ≠ x0' % k' → ∀ x', 0 ≤ x' → x' < K → x' % k' = x % k' →
      x' ∈ resid A K)
    (hZ : Z ∈ resid A k') (hZx : Z ≠ x0' % k') :
    n / k' - (((resid A n).filter (fun x => x % k' = Z)).card : ℤ) ≤
      (n / K) * (resid A K).card - (resid A n).card := by
  have hk'n : k' ∣ n := dvd_trans hk'd hKd
  set SU := (Ico 0 n).filter (fun r => r % K ∈ resid A K)
  have hPS : resid A n ⊆ SU := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_resid.1 hx
    refine mem_filter.2 ⟨mem_Ico.2 (resid_bd hn hx), ?_⟩
    rw [Int.emod_emod_of_dvd _ hKd]; exact mem_resid.2 ⟨a, ha, rfl⟩
  have hSU : (SU.card : ℤ) ≤ (n / K) * (resid A K).card := by
    have := card_le_hk_mul SU K (n / K) n hK (Int.ediv_pos_of_pos_of_dvd hn hK.le hKd)
      (by rw [mul_comm]; exact (Int.ediv_mul_cancel hKd).symm)
      (fun x hx => mem_Ico.1 (mem_filter.1 hx).1)
    have hsub : resid SU K ⊆ resid A K := by
      intro c hc
      obtain ⟨r, hr, rfl⟩ := mem_resid.1 hc
      exact (mem_filter.1 hr).2
    have := card_le_card hsub
    have : (n / K) * ((resid SU K).card : ℤ) ≤ (n / K) * (resid A K).card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast this)
        (Int.ediv_pos_of_pos_of_dvd hn hK.le hKd).le
    linarith
  have hcls : (Ico 0 n).filter (fun r => r % k' = Z) ⊆
      (resid A n).filter (fun x => x % k' = Z) ∪ (SU \ resid A n) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    by_cases hrP : r ∈ resid A n
    · exact mem_union.2 (Or.inl (mem_filter.2 ⟨hrP, hr2⟩))
    · refine mem_union.2 (Or.inr (mem_sdiff.2 ⟨mem_filter.2 ⟨hr1, ?_⟩, hrP⟩))
      obtain ⟨z, hz, rfl⟩ := mem_resid.1 hZ
      have hzK : z % K ∈ resid A K := mem_resid.2 ⟨z, hz, rfl⟩
      exact fU _ hzK (by rw [Int.emod_emod_of_dvd _ hk'd]; exact hZx) (r % K)
        (Int.emod_nonneg _ hK.ne') (Int.emod_lt_of_pos _ hK)
        (by rw [Int.emod_emod_of_dvd _ hk'd, Int.emod_emod_of_dvd _ hk'd, hr2])
  have hcl := card_class (l := n) hk' (Int.ediv_pos_of_pos_of_dvd hn hk'.le hk'n)
    (Int.mul_ediv_cancel' hk'n).symm (resid_bd hk' hZ).1 (resid_bd hk' hZ).2
  have h1 := (card_le_card hcls).trans (card_union_le _ _)
  have h2 := card_sdiff_add_card_eq_card hPS
  push_cast at *
  omega

namespace EP

variable {n K : ℤ} {A B : Finset ℤ} (h : EP n A B K)
include h

set_option maxHeartbeats 1600000 in
/-- A proper quasi-period of the quotient pair: the quotient test. -/
theorem quasi (hK : KneserRes) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp) {k' x0' y0' : ℤ}
    (hk'2 : 2 ≤ k') (hk'K : k' < K) (hk'd : k' ∣ K) (hx0' : x0' ∈ resid A K)
    (hy0' : y0' ∈ resid B K)
    (fU : ∀ x ∈ resid A K, x % k' ≠ x0' % k' → ∀ x', 0 ≤ x' → x' < K → x' % k' = x % k' →
      x' ∈ resid A K)
    (fV : ∀ y ∈ resid B K, y % k' ≠ y0' % k' → ∀ y', 0 ≤ y' → y' < K → y' % k' = y % k' →
      y' ∈ resid B K)
    (hcr : ((resid (resid (resid A K) k' + resid (resid B K) k') k').card : ℤ) + 1 =
      (resid (resid A K) k').card + (resid (resid B K) k').card)
    (huq : ∀ x ∈ resid A K, ∀ y ∈ resid B K, (x + y) % k' = (x0' + y0') % k' →
      x % k' = x0' % k' ∧ y % k' = y0' % k') :
    ∃ k'' : ℕ, (k'' : ℤ) ∣ n ∧ HasHeightMod A B k'' := by
  have hn := h.npos; have hK0 := h.Kpos; have hKd := h.hKd
  have hk'0 : 0 < k' := by omega
  have hk'n : k' ∣ n := dvd_trans hk'd hKd
  obtain ⟨-, hij, hbud⟩ := h.sizes hK
  have hAU := h.AU; have hBV := h.BV; have hh2 := h.h2
  have hβ0 := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  have hkk := h.ed.hk; have huv := h.ed.huv
  obtain ⟨q, hq⟩ := hk'd
  have hq2 : 2 ≤ q := by
    by_contra hc; push Not at hc
    have : K ≤ k' := by
      rcases lt_trichotomy q 1 with h' | h' | h'
      · have : q ≤ 0 := by omega
        nlinarith
      · rw [hq, h', mul_one]
      · omega
    omega
  have hnk' : n / k' = (n / K) * q := by
    have e : n = k' * ((n / K) * q) := by
      calc n = n / K * K := h.nK
        _ = n / K * (k' * q) := by rw [← hq]
        _ = k' * (n / K * q) := by ring
    calc n / k' = (k' * ((n / K) * q)) / k' := by rw [← e]
      _ = (n / K) * q := Int.mul_ediv_cancel_left _ (by omega)
  have hnk'2 : 2 * (n / K) ≤ n / k' := by rw [hnk']; nlinarith
  have hk'd : k' ∣ K := ⟨q, hq⟩
  rw [resid_resid A hk'd, resid_resid B hk'd, resid_add] at hcr
  have hR := qtest (A := A) (B := B) (K := k') (α := x0' % k') (β' := y0' % k')
    (ηA := (n / K) * (resid A K).card - (resid A n).card)
    (ηB := (n / K) * (resid B K).card - (resid B n).card)
    (k := ((resid A n ∪ resid B n).card : ℤ) - (resid A n).card) hQL hTS hn hk'2 hk'n
    h.ed.h0P h.ed.h0Q h.ed.hgen
    (by rw [← resid_resid A hk'd]; exact mem_resid.2 ⟨x0', hx0', rfl⟩)
    (by rw [← resid_resid B hk'd]; exact mem_resid.2 ⟨y0', hy0', rfl⟩)
    (fun X hX hXα => miss_le hn hK0 hKd hk'0 hk'd fU hX hXα)
    (fun Y hY hYβ => miss_le hn hK0 hKd hk'0 hk'd fV hY hYβ)
    hcr
    (by
      intro X hX Y hY e
      rw [← resid_resid A hk'd] at hX; rw [← resid_resid B hk'd] at hY
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      exact huq x hx y hy (by rw [Int.add_emod, e, ← Int.add_emod]))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact res_goal hk'0 hk'n hR

/-- Kemperman on the images: a height, or type (IV). -/
theorem kem (hK : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp)
    (hu3 : 3 ≤ (resid A K).card) (hv3 : 3 ≤ (resid B K).card) :
    (∃ k'' : ℕ, (k'' : ℤ) ∣ n ∧ HasHeightMod A B k'') ∨
    (((resid (A + B) K).card : ℤ) + 1 = K ∧ ∀ x ∈ resid A K, ∀ y ∈ resid B K,
      ∃ x' ∈ resid A K, ∃ y' ∈ resid B K, x' ≠ x ∧ (x' + y') % K = (x + y) % K) := by
  have hn := h.npos; have hK0 := h.Kpos; have hKd := h.hKd
  obtain ⟨hW, -, -⟩ := h.sizes hK
  have hWe : resid (resid A K + resid B K) K = resid (A + B) K := resid_add A B K
  have hUb : ∀ x ∈ resid A K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hVb : ∀ x ∈ resid B K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  rcases hKem K (resid A K) (resid B K) hK0 hUb hVb ⟨0, h.h0U⟩ ⟨0, h.h0V⟩ (by rw [hWe]; omega)
      (Or.inl (by rw [hWe]; exact h.hWaper)) with
    hE | ⟨k', hk'2, hk'K, hk'd, x0', hx0', y0', hy0', fU, fV, hcr, huq⟩
  · by_cases hIV : ((resid (resid A K + resid B K) K).card : ℤ) + 1 = K ∧
        ∀ x ∈ resid A K, ∀ y ∈ resid B K, ∃ x' ∈ resid A K, ∃ y' ∈ resid B K,
          x' ≠ x ∧ (x' + y') % K = (x + y) % K
    · right; rw [hWe] at hIV; exact hIV
    · left
      have hWK : ((resid (A + B) K).card : ℤ) < K := by
        by_contra hc; push Not at hc
        have hfull : ∀ c, 0 ≤ c → c < K → c ∈ resid (A + B) K := by
          intro c h0 h1
          by_contra hc'
          have := card_le_card (show resid (A + B) K ⊆ (Ico 0 K).erase c by
            intro z hz; exact mem_erase.2 ⟨fun e => hc' (e ▸ hz), mem_Ico.2 (resid_bd hK0 hz)⟩)
          rw [card_erase_of_mem (mem_Ico.2 ⟨h0, h1⟩), Int.card_Ico] at this
          omega
        have hsub : Ico 0 n ⊆ resid (A + B) n := fun r hr => by
          obtain ⟨h0, h1⟩ := mem_Ico.1 hr
          exact h.hfullD r h0 h1 (hfull _ (Int.emod_nonneg _ hK0.ne') (Int.emod_lt_of_pos _ hK0))
        have := card_le_card hsub
        rw [Int.card_Ico] at this
        have := h.ed.hc; omega
      have hR := elem_gen hK0 hUb hVb h.h0U h.h0V (by omega) (by omega)
        (fun g hg hgK hall => h.ed.sub g hg (dvd_trans hgK hKd) (fun x hx => by
          rcases mem_union.1 hx with hx | hx
          · have := hall (x % K) (mem_union.2 (Or.inl (by
              rw [← h.residAK]; exact mem_resid.2 ⟨x, hx, rfl⟩)))
            rwa [Int.emod_emod_of_dvd _ hgK] at this
          · have := hall (x % K) (mem_union.2 (Or.inr (by
              rw [← h.residBK]; exact mem_resid.2 ⟨x, hx, rfl⟩)))
            rwa [Int.emod_emod_of_dvd _ hgK] at this))
        (by rw [hWe]; omega) (by rw [hWe]; exact hWK) hIV hE
      exact res_goal hK0 hKd hR
  · exact Or.inl (h.quasi hK hQL hTS hk'2 hk'K hk'd hx0' hy0' fU fV hcr huq)

end EP

end BridgePlan.Finite
