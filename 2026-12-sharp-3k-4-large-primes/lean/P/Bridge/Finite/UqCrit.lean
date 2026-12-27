import P.Bridge.Finite.UqKem

/-!
# UNEQUAL: Lemma `lem:uneqcrit` (`|D| ≠ a + b − 2` for an aperiodic `D`)

Kemperman's structure theorem for the critical pair `(P, Q)`: elementary pairs give heights; a
quasi-period of order `h ≥ 3` gives the quotient-lemma step (two full fibres, `β ≤ 1`); order `h = 2`
leaves single points over the exceptional classes, the images do not fill the quotient, and the second
Kemperman step applies (at most one missing point over the aligned classes).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

/-- Points of a class missing from `S ⊆ [0, m)`. -/
theorem card_miss {S : Finset ℤ} {m K X : ℤ} (hm : 0 < m) (hK : 0 < K) (hKm : K ∣ m) (hX0 : 0 ≤ X)
    (hX1 : X < K) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < m) :
    (((Ico 0 m).filter (fun r => r % K = X ∧ r ∉ S)).card : ℤ) =
      m / K - (S.filter (fun x => x % K = X)).card := by
  have hcl := card_class (l := m) hK (Int.ediv_pos_of_pos_of_dvd hm hK.le hKm)
    (Int.mul_ediv_cancel' hKm).symm hX0 hX1
  have e : (Ico 0 m).filter (fun r => r % K = X) =
      (S.filter (fun x => x % K = X)) ∪ (Ico 0 m).filter (fun r => r % K = X ∧ r ∉ S) := by
    ext r
    simp only [mem_filter, mem_union, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hr : r ∈ S
      · exact Or.inl ⟨hr, h2⟩
      · exact Or.inr ⟨h1, h2, hr⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨hS r h1, h2⟩
      · exact ⟨h1, h2⟩
  have hd : Disjoint (S.filter (fun x => x % K = X)) ((Ico 0 m).filter (fun r => r % K = X ∧ r ∉ S)) := by
    rw [disjoint_left]; intro r h1 h2
    exact (mem_filter.1 h2).2.2 (mem_filter.1 h1).1
  rw [e, card_union_of_disjoint hd] at hcl
  push_cast at hcl
  omega

namespace UD

variable {m l a b : ℤ} {A B : Finset ℤ} (h : UD m l a b A B)
include h

theorem resid_AQ : resid (A + resid B m) m = resid (A + B) m := by
  conv_lhs => rw [← h.residA]
  exact resid_add A B m

/-- **Lemma `lem:uneqcrit`.** -/
theorem crit_false (hKem : KempermanHyp) (hQL : QuotLemmaHyp)
    (hap : Aper m (resid (A + B) m)) (hD : ((resid (A + B) m).card : ℤ) = a + b - 2) : False := by
  have hm := h.mpos
  have hbud := h.budget
  have hb0 := h.beta_nonneg
  have hmge := h.m_ge
  have hcQ := h.cQ
  have hcA := h.cA
  have ha := h.ha
  have hab := h.hab
  have hcrit : ((resid (A + resid B m) m).card : ℤ) + 1 = A.card + (resid B m).card := by
    rw [h.resid_AQ]; omega
  rcases hKem m A (resid B m) hm h.Ab h.Qb ⟨0, h.h0A⟩ ⟨0, h.h0Q⟩ hcrit
      (Or.inl (by rw [h.resid_AQ]; exact hap)) with hE | ⟨k, hk2, hkm', hkm, x0, hx0, y0, hy0, fP, fQ,
        hcr, huq⟩
  · -- elementary pairs
    have hA2 : 2 ≤ A.card := by omega
    have hQ2 : 2 ≤ (resid B m).card := by omega
    refine h.noheight hm (dvd_refl m) ?_
    rw [h.residA]
    exact elem_gen hm h.Ab h.Qb h.h0A h.h0Q hA2 hQ2
      (by have := h.gen_mod hm (dvd_refl m); rwa [h.residA] at this) hcrit
      (by rw [h.resid_AQ]; omega) (by rw [h.resid_AQ]; omega) hE
  have hk : 0 < k := by omega
  have hrQ : resid (resid B m) k = resid B k := resid_resid B hkm
  have hhk : m = (m / k) * k := (Int.ediv_mul_cancel hkm).symm
  have hh2 : 2 ≤ m / k := by
    have : 1 < m / k := by
      by_contra hc
      have : m / k ≤ 1 := by omega
      have : m ≤ k := by nlinarith [Int.ediv_pos_of_pos_of_dvd hm hk.le hkm]
      omega
    omega
  have hα : x0 % k ∈ resid A k := mem_resid.2 ⟨x0, hx0, rfl⟩
  have hβ : y0 % k ∈ resid B k := by rw [← hrQ]; exact mem_resid.2 ⟨y0, hy0, rfl⟩
  have huqk : UniqRep k (resid A k) (resid B k) (x0 % k) (y0 % k) := by
    have := huqK (A := A) (B := B) (n := m) (K := k) hkm (by rw [h.residA]; exact huq)
    exact this
  have hcrk : ((resid (resid A k + resid B k) k).card : ℤ) + 1 = (resid A k).card + (resid B k).card := by
    rw [← hrQ]; exact hcr
  have fullA : ∀ x ∈ resid A k, x ≠ x0 % k → m / k ≤ ((A.filter (fun z => z % k = x)).card : ℤ) := by
    intro x hx hne
    have := full_def hm hk hkm fP hx hne; omega
  have fullQ : ∀ y ∈ resid B k, y ≠ y0 % k →
      m / k ≤ (((resid B m).filter (fun z => z % k = y)).card : ℤ) := by
    intro y hy hne
    have := full_def hm hk hkm fQ (by rw [hrQ]; exact hy) hne; omega
  rcases (show 3 ≤ m / k ∨ m / k = 2 by omega) with h3 | h2
  · -- order `h ≥ 3`
    refine h.engine hQL hk2 hkm hcrk hα hβ huqk (fun x hx hxa y hy hyb => ?_)
    have := fullA x hx hxa; have := fullQ y hy hyb
    omega
  -- order `h = 2`
  have hm2 : m = 2 * k := by rw [h2] at hhk; linarith
  have hapQ : Aper m (resid (resid B m + A) m) := by
    rw [add_comm, h.resid_AQ]; exact hap
  have hapA : Aper m (resid (A + resid B m) m) := by rw [h.resid_AQ]; exact hap
  have sA : ∀ x ∈ A, x % k = x0 % k → x = x0 := by
    have := single_of_aper (A := A) (B := resid B m) (n := m) (K := k) hk hm2 hapA
      (by rw [h.residA]; exact hx0) (by rw [h.residA]; exact fP)
    rw [h.residA] at this; exact this
  have sQ : ∀ y ∈ resid B m, y % k = y0 % k → y = y0 := by
    have := single_of_aper (A := resid B m) (B := A) (n := m) (K := k) hk hm2 hapQ
      (by rw [resid_self h.Qb]; exact hy0) (by rw [resid_self h.Qb]; exact fQ)
    rw [resid_self h.Qb] at this; exact this
  have hnf : ((resid (resid A k + resid B k) k).card : ℤ) < k := by
    rw [resid_add]
    have hle : ((resid (A + B) k).card : ℤ) ≤ k := by
      have := card_le_card (show resid (A + B) k ⊆ Ico 0 k from fun s hs => by
        rw [mem_Ico]; exact resid_bd hk hs)
      simp at this; omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have := full_quot (A := A) (B := resid B m) (n := m) (K := k) hk hm2
        (by rw [h.residA]; exact hx0) (by rw [resid_self h.Qb]; exact hy0)
        (by rw [h.residA]; exact fP) (by rw [resid_self h.Qb]; exact fQ)
        (by rw [h.residA, resid_self h.Qb]; exact huq)
        (by rw [show resid (A + resid B m) k = resid (A + B) k by
              rw [← resid_resid (A + resid B m) hkm, h.resid_AQ, resid_resid _ hkm]]; exact heq)
      rw [h.resid_AQ] at this; omega
  refine h.second hKem hQL hk2 hkm hcrk hnf hα hβ huqk ?_
  intro k2 lU lV hk22 hk2k hk2d halign fU fV X hX hXa Y hY hYb
  have hk20 : 0 < k2 := by omega
  have hk2m : k2 ∣ m := dvd_trans hk2d hkm
  have hh4 : 4 ≤ m / k2 := by
    obtain ⟨t, ht⟩ := hk2d
    have ht2 : 2 ≤ t := by
      by_contra hc
      have : t ≤ 1 := by omega
      have : k2 * t ≤ k2 * 1 := mul_le_mul_of_nonneg_left this hk20.le
      omega
    rw [hm2, ht, show 2 * (k2 * t) = k2 * (2 * t) by ring, Int.mul_ediv_cancel_left _ hk20.ne']
    omega
  have hX0 := resid_bd hk20 hX
  have hY0 := resid_bd hk20 hY
  set EA : Finset ℤ := if x0 % k % k2 = X then (Ico 0 m).filter (fun r => r % k = x0 % k ∧ r ∉ A)
    else ∅ with hEA
  set EQ : Finset ℤ := if y0 % k % k2 = Y then
    (Ico 0 m).filter (fun r => r % k = y0 % k ∧ r ∉ resid B m) else ∅ with hEQ
  have gA := h.fA_ge hk20 hk2m hX0.1 hX0.2 EA (by
    intro r h0 h1 hre hrA
    have hrU : r % k ∈ resid A k := fU X hX hXa (r % k) (Int.emod_nonneg _ hk.ne')
      (Int.emod_lt_of_pos _ hk) (by rw [Int.emod_emod_of_dvd _ hk2d]; exact hre)
    by_cases hc : r % k = x0 % k
    · have : x0 % k % k2 = X := by rw [← hc, Int.emod_emod_of_dvd _ hk2d]; exact hre
      rw [hEA, if_pos this]
      exact mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hc, hrA⟩
    · exfalso
      obtain ⟨x, hx, hxe⟩ := mem_resid.1 hrU
      exact hrA (fP x hx (by rw [hxe]; exact hc) r h0 h1 hxe.symm))
  have gQ := h.fQ_ge hk20 hk2m hY0.1 hY0.2 EQ (by
    intro r h0 h1 hre hrB
    have hrV : r % k ∈ resid B k := fV Y hY hYb (r % k) (Int.emod_nonneg _ hk.ne')
      (Int.emod_lt_of_pos _ hk) (by rw [Int.emod_emod_of_dvd _ hk2d]; exact hre)
    by_cases hc : r % k = y0 % k
    · have : y0 % k % k2 = Y := by rw [← hc, Int.emod_emod_of_dvd _ hk2d]; exact hre
      rw [hEQ, if_pos this]
      exact mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hc, hrB⟩
    · exfalso
      rw [← hrQ] at hrV
      obtain ⟨y, hy, hye⟩ := mem_resid.1 hrV
      exact hrB (fQ y hy (by rw [hye]; exact hc) r h0 h1 hye.symm))
  have cA : (EA.card : ℤ) ≤ 1 := by
    rw [hEA]; split_ifs
    · rw [card_miss hm hk hkm (Int.emod_nonneg _ hk.ne') (Int.emod_lt_of_pos _ hk) h.Ab]
      have : 1 ≤ (A.filter (fun x => x % k = x0 % k)).card :=
        card_pos.2 ⟨x0, mem_filter.2 ⟨hx0, rfl⟩⟩
      omega
    · simp
  have cQ : (EQ.card : ℤ) ≤ 1 := by
    rw [hEQ]; split_ifs
    · rw [card_miss hm hk hkm (Int.emod_nonneg _ hk.ne') (Int.emod_lt_of_pos _ hk) h.Qb]
      have : 1 ≤ ((resid B m).filter (fun x => x % k = y0 % k)).card :=
        card_pos.2 ⟨y0, mem_filter.2 ⟨hy0, rfl⟩⟩
      omega
    · simp
  have c2 : (EA.card : ℤ) + EQ.card ≤ 1 := by
    rcases halign with e | e
    · have : EA = ∅ := by rw [hEA, if_neg (by rw [e]; exact Ne.symm hXa)]
      rw [this, card_empty]; omega
    · have : EQ = ∅ := by rw [hEQ, if_neg (by rw [e]; exact Ne.symm hYb)]
      rw [this, card_empty]; omega
  omega

end UD

end Uq

end BridgePlan.Finite
