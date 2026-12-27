import P.Bridge.Finite.E0B2

/-!
# Prop E0 (b), the odd case `m = 2a + 1`: data, counting, `|2Λ| ≥ m − 2` (w4b l.848–854)

`EO`: the hypotheses of `E0OddHyp`. `Λ = W mod m = W ∖ {m}`, `|Λ| = a`. `EO.count`: every class of
`Λ` has two representatives in `2W` and `0` three, so `|2Λ| + β₂ ≤ |2W| − w ≤ m − 1`, with `β₂` the
doubled residues of `2W` outside `Λ`. `EO.big`: `2Λ` is aperiodic (a period of order `hk > 1`, which
does not divide `a`, makes the image of `Λ` more than half of the quotient, so `2Λ` would be full);
Kneser gives `|2Λ| ≥ m − 2`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The odd case. -/
structure EO (m a b : ℤ) (A B : Finset ℤ) : Prop where
  ha : 13 ≤ a
  hA : InIcc A m
  hB : InIcc B m
  h0A : (0 : ℤ) ∈ A
  h0B : (0 : ℤ) ∈ B
  hmA : m ∈ A
  hmB : m ∈ B
  hcA : (A.card : ℤ) = a
  hcB : (B.card : ℤ) = b
  hab : a ≤ b
  hb1 : b ≤ a + 1
  hT : ((A + B).card : ℤ) = 2 * a + b - 1
  hR : Rigid A B
  hW : ((A ∪ B).card : ℤ) = a + 1
  hnd : ∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ A ∪ B → ¬ (s ∈ A + B ∧ s + m ∈ A + B)
  hm : m = 2 * a + 1
  hAB : A ≠ B

namespace EO

variable {m a b : ℤ} {A B : Finset ℤ} (h : EO m a b A B)
include h

theorem mpos : 0 < m := by have := h.hm; have := h.ha; omega

theorem Wb : InIcc (A ∪ B) m := fun x hx => by
  rcases mem_union.1 hx with hx | hx; exact h.hA x hx; exact h.hB x hx

theorem h0W : (0 : ℤ) ∈ A ∪ B := mem_union_left _ h.h0A

theorem hmW : m ∈ A ∪ B := mem_union_left _ h.hmA

theorem Λe : resid (A ∪ B) m = (A ∪ B).erase m := resid_erase h.mpos h.Wb h.h0W h.hmW

theorem Λcard : ((resid (A ∪ B) m).card : ℤ) = a := by
  rw [h.Λe, card_erase_of_mem h.hmW]
  have : 1 ≤ (A ∪ B).card := card_pos.2 ⟨0, h.h0W⟩
  have := h.hW; push_cast; omega

theorem Λb : ∀ x ∈ resid (A ∪ B) m, 0 ≤ x ∧ x < m := fun x hx => resid_bd h.mpos hx

theorem WA1 : (((A ∪ B) \ A).card : ℤ) = 1 := by
  have := card_sdiff_add_card_eq_card (subset_union_left : A ⊆ A ∪ B)
  have := h.hW; have := h.hcA; push_cast at *; omega

theorem WB1 : (((A ∪ B) \ B).card : ℤ) = a + 1 - b := by
  have := card_sdiff_add_card_eq_card (subset_union_right : B ⊆ A ∪ B)
  have := h.hW; have := h.hcB; push_cast at *; omega

theorem twoW : (((A ∪ B) + (A ∪ B)).card : ℤ) ≤ 3 * a + 1 := by
  have := twoW_card (A := A) (B := B) (by have := h.WA1; omega)
    (by have := h.WB1; have := h.hab; have := h.hb1; omega)
  have := h.WA1; have := h.WB1; have := h.hT; omega

/-- The counting for `2W`. -/
theorem count :
    ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) +
      betaR ((A ∪ B) + (A ∪ B)) m (resid (A ∪ B) m) ≤ 2 * a := by
  have hc := count_E0 h.mpos h.Wb h.Wb h.h0W h.h0W h.hmW h.hmW
  rw [union_self] at hc
  have := h.Λcard; have := h.twoW
  omega

theorem sumΛ : resid (resid (A ∪ B) m + resid (A ∪ B) m) m = resid ((A ∪ B) + (A ∪ B)) m :=
  resid_add _ _ m

/-- `|2Λ| ≥ m − 2`. -/
theorem big (hK : KneserRes) : 2 * a - 1 ≤ ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) := by
  have hm0 := h.mpos; have hm := h.hm; have ha := h.ha
  have hcnt := h.count
  have hΛc := h.Λcard
  have hΛb := h.Λb
  set Λ := resid (A ∪ B) m with hΛ
  have hΛne : Λ.Nonempty := ⟨0, mem_resid.2 ⟨0, h.h0W, by simp⟩⟩
  obtain ⟨hk, hk0, hkd, -, hcl, hkb⟩ := hK m Λ Λ hm0 hΛne hΛne hΛb hΛb
  have e : (Λ + Λ).image (· % m) = resid ((A ∪ B) + (A ∪ B)) m := h.sumΛ
  rw [e] at hcl hkb
  have hβ := betaR_nonneg' ((A ∪ B) + (A ∪ B)) m Λ
  by_cases hk1 : hk = 1
  · rw [hk1] at hkb; omega
  exfalso
  set S := resid ((A ∪ B) + (A ∪ B)) m with hS
  obtain ⟨g, hg⟩ := hkd
  have hg0 : 0 < g := by
    rcases lt_trichotomy g 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hg; omega
    · exact h'
  have hmg : m / hk = g := by rw [hg]; exact Int.mul_ediv_cancel_left _ (by omega)
  rw [hmg] at hcl
  have hgd : g ∣ m := ⟨hk, by rw [hg]; ring⟩
  -- `hk ∤ a`
  have hka : ¬ hk ∣ a := by
    intro hd
    have : hk ∣ m - 2 * a := dvd_sub ⟨g, hg⟩ (dvd_mul_of_dvd_right hd 2)
    rw [show m - 2 * a = 1 by omega] at this
    have := Int.le_of_dvd one_pos this; omega
  set R := resid Λ g with hR
  have hRb : ∀ x ∈ R, 0 ≤ x ∧ x < g := fun x hx => resid_bd hg0 hx
  have hΛR : (Λ.card : ℤ) ≤ hk * R.card :=
    card_le_hk_mul Λ g hk m hg0 hk0 (by rw [hg]; ring) hΛb
  have hΛR' : (Λ.card : ℤ) < hk * R.card := by
    rcases lt_or_eq_of_le hΛR with h' | h'
    · exact h'
    · exact absurd ⟨R.card, by rw [hΛc] at h'; exact h'⟩ hka
  have hgR : g < 2 * R.card := by
    by_contra hc; push Not at hc
    have : hk * (2 * R.card) ≤ hk * g := mul_le_mul_of_nonneg_left hc hk0.le
    nlinarith
  -- pigeonhole: every class modulo `g` is in `S mod g`
  have hall : ∀ c, 0 ≤ c → c < g → c ∈ resid S g := by
    intro c hc0 hc1
    set R' := R.image (fun x => (c - x) % g)
    have hR'c : R'.card = R.card := by
      apply card_image_of_injOn
      intro x hx y hy e
      have hx' := hRb x hx; have hy' := hRb y hy
      have e' : (c - x) % g = (c - y) % g := e
      have : x % g = y % g := by
        have h1 := Int.emod_emod_of_dvd (c - x) (dvd_refl g)
        have : c - x ≡ c - y [ZMOD g] := e'
        have := this.sub_left c
        simp only [sub_sub_cancel] at this
        exact this
      rwa [Int.emod_eq_of_lt hx'.1 hx'.2, Int.emod_eq_of_lt hy'.1 hy'.2] at this
    have hnd : ¬ Disjoint R R' := by
      intro hdj
      have := card_le_card (show R ∪ R' ⊆ Ico 0 g by
        intro z hz
        rcases mem_union.1 hz with hz | hz
        · exact mem_Ico.2 (hRb z hz)
        · obtain ⟨x, -, rfl⟩ := mem_image.1 hz
          exact mem_Ico.2 ⟨Int.emod_nonneg _ hg0.ne', Int.emod_lt_of_pos _ hg0⟩)
      rw [card_union_of_disjoint hdj, hR'c, Int.card_Ico] at this
      omega
    rw [not_disjoint_iff] at hnd
    obtain ⟨y, hyR, hyR'⟩ := hnd
    obtain ⟨x, hxR, hxy⟩ := mem_image.1 hyR'
    obtain ⟨l1, hl1, e1⟩ := mem_resid.1 hxR
    obtain ⟨l2, hl2, e2⟩ := mem_resid.1 hyR
    have hl : l1 + l2 ∈ Λ + Λ := add_mem_add hl1 hl2
    refine mem_resid.2 ⟨(l1 + l2) % m, ?_, ?_⟩
    · rw [hS, ← h.sumΛ]; exact mem_resid.2 ⟨l1 + l2, hl, rfl⟩
    · rw [Int.emod_emod_of_dvd _ hgd, Int.add_emod, e1, e2, ← hxy]
      rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl g), ← Int.add_emod, add_sub_cancel,
        Int.emod_eq_of_lt hc0 hc1]
  have hSb : ∀ z ∈ S, 0 ≤ z ∧ z < m := fun z hz => resid_bd hm0 hz
  have hfull : Ico 0 m ⊆ S := by
    intro r hr
    obtain ⟨h0', h1'⟩ := mem_Ico.1 hr
    exact closed_preimage hg0 hm0 hgd hSb hcl r h0' h1'
      (hall _ (Int.emod_nonneg _ hg0.ne') (Int.emod_lt_of_pos _ hg0))
  have := card_le_card hfull
  rw [Int.card_Ico] at this
  omega

end EO

end BridgePlan.Finite
