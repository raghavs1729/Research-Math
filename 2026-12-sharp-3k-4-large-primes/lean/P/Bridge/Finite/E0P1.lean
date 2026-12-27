import P.Bridge.Finite.E0A1

/-!
# Prop E0 (a): the periodic sum, data, sizes, small images (w4b l.780–786)

`EP n A B K`: `ED` with `K` the least period of `D` (so `D` is a union of `K`-classes, `h = n/K`, and
`W = D mod K` is aperiodic). `EP.sizes`: Kneser on the images `U, V` modulo `K` gives
`|W| = u' + v' − 1`; with `i = hu' − u`, `j = hv' − v`: `i + j ≤ h − 1` and `β + k + i + j ≤ h + 1`.
`EP.small`: if `min(u', v') ≤ 2`, the quotient lemma (or a single class) gives a height.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The periodic data. -/
structure EP (n : ℤ) (A B : Finset ℤ) (K : ℤ) : Prop where
  ed : ED n A B
  hK2 : 2 ≤ K
  hKn : K < n
  hKd : K ∣ n
  hfullD : ∀ r, 0 ≤ r → r < n → r % K ∈ resid (A + B) K → r ∈ resid (A + B) n
  hDcard : ((resid (A + B) n).card : ℤ) = (n / K) * (resid (A + B) K).card
  hWaper : ∀ g, 0 < g → g < K → ∃ c ∈ resid (A + B) K, (c + g) % K ∉ resid (A + B) K

namespace ED

variable {n : ℤ} {A B : Finset ℤ} (h : ED n A B)
include h

/-- A periodic sum has the data `EP`. -/
theorem per (hap : ¬ Aper n (resid (A + B) n)) : ∃ K, EP n A B K := by
  have hn := h.npos
  have hDb : ∀ z ∈ resid (A + B) n, 0 ≤ z ∧ z < n := fun z hz => resid_bd hn hz
  unfold Aper at hap
  push Not at hap
  obtain ⟨K, hK0, hKn, hKd, hcl, hmin⟩ := min_period hn hDb hap
  obtain ⟨hpre, hcard, haper⟩ := period_quot hn hDb hK0 hKd hcl hmin
  rw [show resid (resid (A + B) n) K = resid (A + B) K from resid_resid _ hKd] at hpre hcard haper
  have hK2 : 2 ≤ K := by
    by_contra hc
    have hK1 : K = 1 := by omega
    have h0 : (0 : ℤ) ∈ resid (A + B) K := by
      obtain ⟨x, hx, -⟩ := mem_resid.1 h.h0P
      obtain ⟨y, hy, -⟩ := mem_resid.1 h.h0Q
      exact mem_resid.2 ⟨x + y, add_mem_add hx hy, by rw [hK1]; simp⟩
    have hsub : Ico 0 n ⊆ resid (A + B) n := fun r hr => by
      obtain ⟨h0', h1'⟩ := mem_Ico.1 hr
      exact hpre r h0' h1' (by rw [hK1, Int.emod_one]; rw [hK1] at h0; exact h0)
    have := card_le_card hsub
    rw [Int.card_Ico] at this
    have := h.hc; omega
  exact ⟨K, h, hK2, hKn, hKd, hpre, hcard, haper⟩

end ED

namespace EP

variable {n K : ℤ} {A B : Finset ℤ} (h : EP n A B K)
include h

theorem Kpos : 0 < K := by have := h.hK2; omega

theorem npos : 0 < n := h.ed.npos

theorem hpos : 0 < n / K := Int.ediv_pos_of_pos_of_dvd h.npos h.Kpos.le h.hKd

theorem nK : n = (n / K) * K := (Int.ediv_mul_cancel h.hKd).symm

theorem h2 : 2 ≤ n / K := by
  by_contra hc; push Not at hc
  have : (n / K) * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by omega) h.Kpos.le
  have := h.hKn; have := h.nK; omega

theorem residAK : resid (resid A n) K = resid A K := resid_resid A h.hKd

theorem residBK : resid (resid B n) K = resid B K := resid_resid B h.hKd

theorem W_eq : resid (A + B) K = resid (resid A K + resid B K) K := (resid_add A B K).symm

theorem h0U : (0 : ℤ) ∈ resid A K := by
  rw [← h.residAK]; exact mem_resid.2 ⟨0, h.ed.h0P, by simp⟩

theorem h0V : (0 : ℤ) ∈ resid B K := by
  rw [← h.residBK]; exact mem_resid.2 ⟨0, h.ed.h0Q, by simp⟩

theorem AU : ((resid A n).card : ℤ) ≤ (n / K) * (resid A K).card := by
  have := card_le_hk_mul (resid A n) K (n / K) n h.Kpos h.hpos (by rw [mul_comm]; exact h.nK)
    (fun x hx => resid_bd h.npos hx)
  rwa [h.residAK] at this

theorem BV : ((resid B n).card : ℤ) ≤ (n / K) * (resid B K).card := by
  have := card_le_hk_mul (resid B n) K (n / K) n h.Kpos h.hpos (by rw [mul_comm]; exact h.nK)
    (fun x hx => resid_bd h.npos hx)
  rwa [h.residBK] at this

/-- Kneser on the images and the budget. -/
theorem sizes (hK : KneserRes) :
    ((resid (A + B) K).card : ℤ) = (resid A K).card + (resid B K).card - 1 ∧
    ((n / K) * (resid A K).card - (resid A n).card) +
      ((n / K) * (resid B K).card - (resid B n).card) ≤ n / K - 1 ∧
    betaR (A + B) n (resid A n ∪ resid B n) +
      (((resid A n ∪ resid B n).card : ℤ) - (resid A n).card) +
      ((n / K) * (resid A K).card - (resid A n).card) +
      ((n / K) * (resid B K).card - (resid B n).card) ≤ n / K + 1 := by
  have hK0 := h.Kpos
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK K (resid A K) (resid B K) hK0 ⟨0, h.h0U⟩ ⟨0, h.h0V⟩
    (fun x hx => resid_bd hK0 hx) (fun x hx => resid_bd hK0 hx)
  have e : (resid A K + resid B K).image (· % K) = resid (A + B) K := h.W_eq.symm
  rw [e] at hkcl hkK
  have hk1 : hk = 1 := by
    by_contra hk1
    obtain ⟨K', hK'⟩ := hkn
    have hK'pos : 0 < K' := by
      rcases lt_trichotomy K' 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hK'; omega
      · exact h'
    have hnK : K / hk = K' := by rw [hK']; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have : K' < K := by have : 2 ≤ hk := by omega
                        rw [hK']; nlinarith
    obtain ⟨c, hc, hc'⟩ := h.hWaper K' hK'pos this
    exact hc' (hkcl c hc)
  rw [hk1] at hkK
  have hAU := h.AU; have hBV := h.BV
  have hs := h.ed.hsmall; have hb := h.ed.hbud
  have hD := h.hDcard
  have hW : ((resid (A + B) K).card : ℤ) ≤ (resid A K).card + (resid B K).card - 1 := by
    by_contra hc; push Not at hc
    have : (n / K) * ((resid A K).card + (resid B K).card) ≤ (n / K) * (resid (A + B) K).card :=
      mul_le_mul_of_nonneg_left (by omega) h.hpos.le
    nlinarith
  have hWe : ((resid (A + B) K).card : ℤ) = (resid A K).card + (resid B K).card - 1 := by omega
  rw [hWe] at hD
  refine ⟨hWe, by nlinarith, by nlinarith⟩

/-- Small images: a height. -/
theorem small (hQL : QuotLemmaHyp) (hsm : (resid A K).card ≤ 2 ∨ (resid B K).card ≤ 2)
    (hW : ((resid (A + B) K).card : ℤ) = (resid A K).card + (resid B K).card - 1) :
    ∃ k' : ℕ, (k' : ℤ) ∣ n ∧ HasHeightMod A B k' := by
  have hK0 := h.Kpos
  have hUb : ∀ x ∈ resid A K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hVb : ∀ x ∈ resid B K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hWe : resid (resid A K + resid B K) K = resid (A + B) K := resid_add A B K
  refine res_goal hK0 h.hKd ?_
  by_cases hu2 : 2 ≤ (resid A K).card
  · by_cases hv2 : 2 ≤ (resid B K).card
    · rcases hsm with hsm | hsm
      · exact resHeight_swapC (hQL K (resid B K) (resid A K) hK0 hVb hUb hv2 (card_pos.2 ⟨0, h.h0U⟩) h.h0U
          (by rw [show resid B K + resid A K = resid A K + resid B K from add_comm _ _, hWe]; omega) (Or.inl hsm))
      · exact hQL K (resid A K) (resid B K) hK0 hUb hVb hu2 (card_pos.2 ⟨0, h.h0V⟩) h.h0V
          (by rw [hWe]; omega) (Or.inl hsm)
    · exact hQL K (resid A K) (resid B K) hK0 hUb hVb hu2 (card_pos.2 ⟨0, h.h0V⟩) h.h0V
        (by rw [hWe]; omega) (Or.inl (by omega))
  · by_cases hv2 : 2 ≤ (resid B K).card
    · exact resHeight_swapC (hQL K (resid B K) (resid A K) hK0 hVb hUb hv2 (card_pos.2 ⟨0, h.h0U⟩) h.h0U
        (by rw [show resid B K + resid A K = resid A K + resid B K from add_comm _ _, hWe]; omega) (Or.inl (by omega)))
    · exfalso
      have hzU := le_one_zero h.h0U (by omega)
      have hzV := le_one_zero h.h0V (by omega)
      exact h.ed.sub K h.hK2 h.hKd (fun x hx => by
        rcases mem_union.1 hx with hx | hx
        · exact hzU _ (by rw [← h.residAK]; exact mem_resid.2 ⟨x, hx, rfl⟩)
        · exact hzV _ (by rw [← h.residBK]; exact mem_resid.2 ⟨x, hx, rfl⟩))

end EP

end BridgePlan.Finite
