import P.Bridge.Finite.W4bE0Statement
import P.Bridge.Finite.E1Proof
import P.Bridge.Finite.E2Proof
import P.Bridge.Finite.E3Proof
import P.Bridge.Finite.W4bNoHeight

/-!
# The loss-two endgame with equal diameters, integer form (w4b.tex, "Equal diameters")

From the standing data of the case `l = m` (integer sets after normalization, loss two modulo `p`),
Prop E0 (named hypothesis `PropE0`), Corollary `cor:w4b-three` (proved here) and Lemmas E1–E3 give:
`A` or `B` has at most three ordinary runs in some step `≤ m`, and `m < p`. (The caller excludes this
by `lem:w4b-runs`.) Heights in case (III) are excluded here by `lem:w4b-noheight` and rigidity.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Reduction modulo `p` loses at most the elements `≥ p`. -/
theorem loss_le_high (T : Finset ℤ) (p : ℤ) (hp : 0 < p) (hT : ∀ t ∈ T, 0 ≤ t) :
    (T.card : ℤ) ≤ (T.image (· % p)).card + (T.filter (p ≤ ·)).card := by
  have h1 : (T.filter (· < p)).card ≤ (T.image (· % p)).card := by
    have : (T.filter (· < p)).image (· % p) ⊆ T.image (· % p) := image_subset_image (filter_subset _ _)
    refine le_trans (le_of_eq ?_) (card_le_card this)
    symm; apply card_image_of_injOn
    intro x hx y hy e
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    simp only at e
    rwa [Int.emod_eq_of_lt (hT x hx.1) hx.2, Int.emod_eq_of_lt (hT y hy.1) hy.2] at e
  have h2 := card_filter_add_card_filter_not (s := T) (· < p)
  have h3 : (T.filter (fun t => ¬ t < p)) = T.filter (p ≤ ·) := filter_congr (fun t _ => not_lt)
  rw [h3] at h2
  omega

/-- Refined: for `T ⊆ [0, 2p)`, the loss counts the pairs `{t − p, t} ⊆ T`. -/
theorem loss_le_pairs (T : Finset ℤ) (p : ℤ) (hp : 0 < p) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 2 * p) :
    (T.card : ℤ) ≤ (T.image (· % p)).card + (T.filter (fun t => p ≤ t ∧ t - p ∈ T)).card := by
  have h2 := card_filter_add_card_filter_not (s := T) (fun t => p ≤ t ∧ t - p ∈ T)
  set T' := T.filter (fun t => ¬ (p ≤ t ∧ t - p ∈ T))
  have h1 : T'.card ≤ (T.image (· % p)).card := by
    refine le_trans (le_of_eq ?_) (card_le_card (image_subset_image
      (filter_subset (fun t => ¬ (p ≤ t ∧ t - p ∈ T)) T)))
    symm; apply card_image_of_injOn
    intro x hx y hy e
    simp only [T', coe_filter, Set.mem_ofPred_eq] at hx hy
    simp only at e
    have hxb := hT x hx.1; have hyb := hT y hy.1
    by_contra hne
    rcases lt_or_ge x p with hxp | hxp <;> rcases lt_or_ge y p with hyp | hyp
    · rw [Int.emod_eq_of_lt hxb.1 hxp, Int.emod_eq_of_lt hyb.1 hyp] at e; exact hne e
    · have : y % p = y - p := emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩
      rw [Int.emod_eq_of_lt hxb.1 hxp, this] at e
      exact hy.2 ⟨hyp, e ▸ hx.1⟩
    · have : x % p = x - p := emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩
      rw [Int.emod_eq_of_lt hyb.1 hyp, this] at e
      exact hx.2 ⟨hxp, e.symm ▸ hy.1⟩
    · have h1 : x % p = x - p := emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩
      have h2 : y % p = y - p := emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩
      rw [h1, h2] at e; exact hne (by linarith)
  omega

/-- **Equal diameters at loss two** (w4b, "Equal diameters": standing data, Prop E0, Corollary
`cor:w4b-three`, Lemmas E1–E3, `lem:w4b-noheight`). -/
theorem equal_diam (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0) (p m a b c : ℤ)
    (A B : Finset ℤ) (ha : 13 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hb1 : b ≤ a + 1)
    (hp : p = 2 * a + b + c - 3) (hpodd : p % 2 = 1)
    (hA : InIcc A m) (hB : InIcc B m) (h0A : 0 ∈ A) (h0B : 0 ∈ B) (hmA : m ∈ A) (hmB : m ∈ B)
    (hcA : (A.card : ℤ) = a) (hcB : (B.card : ℤ) = b) (hT : ((A + B).card : ℤ) = 2 * a + b - 1)
    (hloss : (((A + B).image (· % p)).card : ℤ) + 2 = (A + B).card)
    (hAB : A ≠ B) (hgcd : (A ∪ B).gcd id = 1) (hR : Rigid A B) :
    FewRuns A B m ∧ m < p := by
  have hp0 : 0 < p := by omega
  have hTb : ∀ t ∈ A + B, 0 ≤ t ∧ t ≤ 2 * m := by
    intro t ht
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    have := hA x hx; have := hB y hy; constructor <;> omega
  -- the window `2m ≥ p + 1`
  have hwin : p + 1 ≤ 2 * m := by
    have h1 := loss_le_high (A + B) p hp0 (fun t ht => (hTb t ht).1)
    have h2 : (A + B).filter (p ≤ ·) ⊆ Icc p (2 * m) := fun t ht => by
      rw [mem_filter] at ht; exact mem_Icc.2 ⟨ht.2, (hTb t ht.1).2⟩
    have h3 := card_le_card h2
    rw [Int.card_Icc] at h3
    omega
  have hm0 : 0 < m := by omega
  rcases hE0 m a b c A B ha hA hB h0A h0B hmA hmB hcA hcB hab hb1 hbc hT (by omega) hgcd hAB hR with
    ⟨hfr, hm⟩ | ⟨hD, hW, hdup, hm⟩
  · exact ⟨hfr, by omega⟩
  refine And.intro ?_ (by omega)
  have hWsub : InIcc (A ∪ B) m := by
    intro w hw; rcases mem_union.1 hw with h | h
    · exact hA w h
    · exact hB w h
  -- `(A + B)` hits a residue `s ∈ [1, m − 1]` at `s` or `s + m`
  have hhit : ∀ s, 1 ≤ s → s ≤ m - 1 → s ∈ resid (A + B) m → s ∈ (A + B) ∨ s + m ∈ (A + B) := by
    intro s h1 h2 hs
    obtain ⟨t, ht, e⟩ := mem_image.1 hs
    have htb := hTb t ht
    have := Int.emod_add_ediv_mul t m
    rw [e] at this
    have hk : t / m = 0 ∨ t / m = 1 := by
      have h3 : t / m * m ≤ 2 * m - 1 := by omega
      have h5 : t / m < 2 := by by_contra hc; push Not at hc; nlinarith
      have h6 : -1 < t / m := by by_contra hc; push Not at hc; nlinarith
      omega
    rcases hk with hk | hk
    · left; rw [hk] at this; rwa [show s = t by linarith]
    · right; rw [hk] at this; rwa [show s + m = t by linarith]
  -- the window pairs when `p = 2m − 1`: `1, m − 1 ∈ (A ∪ B)`
  have hpairs : p = 2 * m - 1 → (1 : ℤ) ∈ (A ∪ B) ∧ m - 1 ∈ (A ∪ B) := by
    intro hpm
    have h1 := loss_le_pairs (A + B) p hp0 (fun t ht => ⟨(hTb t ht).1, by have := (hTb t ht).2; omega⟩)
    have hsub : (A + B).filter (fun t => p ≤ t ∧ t - p ∈ (A + B)) ⊆ {p, p + 1} := by
      intro t ht
      rw [mem_filter] at ht
      have := (hTb t ht.1).2
      rcases (show t = p ∨ t = p + 1 by omega) with e | e <;> simp [e]
    have h2 := card_le_card hsub
    have h3 : (A + B).filter (fun t => p ≤ t ∧ t - p ∈ (A + B)) = {p, p + 1} := by
      apply eq_of_subset_of_card_le hsub
      rw [card_pair (by omega)]; omega
    have hp1 : p + 1 ∈ (A + B).filter (fun t => p ≤ t ∧ t - p ∈ (A + B)) := by rw [h3]; simp
    have hpp : p ∈ (A + B).filter (fun t => p ≤ t ∧ t - p ∈ (A + B)) := by rw [h3]; simp
    rw [mem_filter, show p + 1 - p = 1 by ring] at hp1
    rw [mem_filter] at hpp
    constructor
    · obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 hp1.2.2
      have := hA x hx; have := hB y hy
      rcases (show x = 1 ∨ y = 1 by omega) with e' | e'
      · exact mem_union_left _ (e' ▸ hx)
      · exact mem_union_right _ (e' ▸ hy)
    · obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 hpp.1
      have := hA x hx; have := hB y hy
      rcases (show x = m - 1 ∨ y = m - 1 by omega) with e' | e'
      · exact mem_union_left _ (e' ▸ hx)
      · exact mem_union_right _ (e' ▸ hy)
  -- the three configurations
  have hDb : resid (A + B) m ⊆ Icc 0 (m - 1) := by
    intro r hr; obtain ⟨t, -, rfl⟩ := mem_image.1 hr
    exact mem_Icc.2 ⟨Int.emod_nonneg t hm0.ne', by have := Int.emod_lt_of_pos t hm0; omega⟩
  rcases (show b = a + 1 ∨ b = a by omega) with hb | hb
  · -- (II): `b = a + 1`, `m = 2a`, `(A ∪ B) = B`, `A = B ∖ {α₀}`
    have hm2 : m = 2 * a := by omega
    have hWB : (A ∪ B) = B := (eq_of_subset_of_card_le (subset_union_right (s₁ := A)) (by omega)).symm
    have hAB' : A ⊆ B := fun x hx => hWB ▸ mem_union_left _ hx
    obtain ⟨α₀, hα⟩ := card_eq_one.1 (show (B \ A).card = 1 by
      rw [card_sdiff_of_subset hAB']; omega)
    have hαm : α₀ ∈ B \ A := by rw [hα]; exact mem_singleton_self _
    rw [mem_sdiff] at hαm
    have hAe : A = B.erase α₀ := by
      apply eq_of_subset_of_card_le
      · intro x hx; exact mem_erase.2 ⟨fun e => hαm.2 (e ▸ hx), hAB' hx⟩
      · rw [card_erase_of_mem hαm.1]; omega
    have hαb := hB α₀ hαm.1
    obtain ⟨h1W, hm1W⟩ := hpairs (by omega)
    rw [hWB] at h1W hm1W hdup
    -- the missing residue
    obtain ⟨q, hqI, hqD⟩ : ∃ q ∈ Icc 0 (m - 1), q ∉ resid (A + B) m := by
      by_contra hc; push Not at hc
      have := card_le_card hc; rw [Int.card_Icc] at this; omega
    rw [mem_Icc] at hqI
    have hDe : resid (A + B) m = (Icc 0 (m - 1)).erase q := by
      apply eq_of_subset_of_card_le
      · intro r hr; exact mem_erase.2 ⟨fun e => hqD (e ▸ hr), hDb hr⟩
      · rw [card_erase_of_mem (mem_Icc.2 hqI), Int.card_Icc]; omega
    have hE2 := lemmaE2 a B α₀ q (by omega) (by rw [← hm2]; exact hB) h0B h1W
      (by rw [← hm2]; exact hm1W) (by rw [← hm2]; exact hmB) (by omega)
      (by by_contra hc; exact hαm.2 (by rw [show α₀ = 0 by omega]; exact h0A))
      (by by_contra hc; exact hαm.2 (by rw [show α₀ = 2 * a by omega, ← hm2]; exact hmA))
      hαm.1 hqI.1 (by omega)
      (by intro s; rw [← hm2, ← hAe, hDe, mem_erase, mem_Icc]; constructor <;> intro h <;> omega)
      (by
        intro s h1 h2 hs hq
        rw [← hm2, ← hAe] at *
        have hsD : s ∈ resid (A + B) m := by rw [hDe]; exact mem_erase.2 ⟨hq, mem_Icc.2 ⟨by omega, by omega⟩⟩
        have := hhit s h1 (by omega) hsD
        have := hdup s h1 (by omega) hs
        tauto)
    rw [← hAe] at hE2
    rcases hE2 with e | e
    · exact ⟨1, le_rfl, by omega, .inr e⟩
    · exact ⟨4, by norm_num, by omega, .inl e⟩
  rcases (show m = 2 * a - 1 ∨ m = 2 * a by omega) with hm' | hm'
  · -- (I): `m = 2a − 1` odd, `c = a`, `p = 2m − 1`
    obtain ⟨h1W, hm1W⟩ := hpairs (by omega)
    exact lemmaE1 m A B (by omega) (by omega) hA hB h0A h0B hmA hmB (by omega) (by omega)
      (by omega) h1W hm1W (by omega) hdup
  · -- (III): `m = 2a`
    have hE3 := lemmaE3 hAP hK a A B (by omega) (by rw [← hm']; exact hA) (by rw [← hm']; exact hB)
      h0A h0B (by rw [← hm']; exact hmA) (by rw [← hm']; exact hmB) hcA (by omega) hW
      (by rw [← hm']; omega) (by rw [← hm']; exact hdup)
    rw [← hm'] at hE3
    rcases hE3 with e | ⟨n, hn, hh⟩
    · exact e
    · exfalso
      exact lemmaNoHeight m A B n hm0 h0A hmA (by
        have : (n : ℤ) ∣ ((m.toNat : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hn
        rwa [Int.toNat_of_nonneg hm0.le] at this) hR hh

end BridgePlan.Finite
