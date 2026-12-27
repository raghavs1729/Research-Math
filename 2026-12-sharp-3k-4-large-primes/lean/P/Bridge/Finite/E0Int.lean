import P.Bridge.Finite.E0P5
import P.Bridge.Finite.E0A3
import P.Bridge.Finite.W4bNoHeight

/-!
# Prop E0 (a), integer form (w4b l.116–141 and the proof of (a))

`resid_erase`: for `A ⊆ [0, m]` with `0, m ∈ A`, the residues modulo `m` are `A ∖ {m}`. `count_E0`: the
counting lemma `lem:w4b-count` (`n₀ ≥ 3`, `n_s ≥ 2` on `Λ`), as `|D| + λ + 1 + β ≤ |T|`. `ED.goal`: the
residue form of (a), from the aperiodic and periodic cases. `propE0a`: in the situation of Prop E0,
`|D| = a + b − 2`, `|W| = a + 1` and no residue outside `Λ` has two representatives in `T`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace ED

variable {n : ℤ} {A B : Finset ℤ} (h : ED n A B)
include h

/-- **Prop E0 (a), residue form**: `|D| ≤ u + v − 1` gives a height. -/
theorem goal (hK : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp) :
    ∃ k' : ℕ, (k' : ℤ) ∣ n ∧ HasHeightMod A B k' := by
  by_cases hap : Aper n (resid (A + B) n)
  · exact h.aper hK hKem hQL hTS hap
  obtain ⟨K, hp⟩ := h.per hap
  obtain ⟨hW, -, -⟩ := hp.sizes hK
  by_cases hsm : (resid A K).card ≤ 2 ∨ (resid B K).card ≤ 2
  · exact hp.small hQL hsm hW
  push Not at hsm
  rcases hp.kem hK hKem hQL hTS (by omega) (by omega) with h' | ⟨hW1, hIV⟩
  · exact h'
  exfalso
  by_cases hVU : resid B K ⊆ resid A K
  · exact hp.nestedVU hK hIV (by omega) hVU
  by_cases hUV : resid A K ⊆ resid B K
  · exact hp.nestedUV hK hIV (by omega) hUV
  exact hp.nonnestedIV hK hIV hW1 (by omega) hUV hVU

end ED

/-- The residues of a set with both endpoints. -/
theorem resid_erase {X : Finset ℤ} {m : ℤ} (hm : 0 < m) (hX : InIcc X m) (h0 : (0 : ℤ) ∈ X)
    (hmX : m ∈ X) : resid X m = X.erase m := by
  ext s; simp only [mem_resid, mem_erase]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le (hX x hx).2 with e | e
    · rw [e, Int.emod_self]; exact ⟨by omega, h0⟩
    · rw [Int.emod_eq_of_lt (hX x hx).1 e]; exact ⟨by omega, hx⟩
  · rintro ⟨hs, hsX⟩
    exact ⟨s, hsX, Int.emod_eq_of_lt (hX s hsX).1 (lt_of_le_of_ne (hX s hsX).2 hs)⟩

/-- The counting lemma `lem:w4b-count`. -/
theorem count_E0 {A B : Finset ℤ} {m : ℤ} (hm : 0 < m) (hA : InIcc A m) (hB : InIcc B m)
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B) (hmA : m ∈ A) (hmB : m ∈ B) :
    ((resid (A + B) m).card : ℤ) + (resid A m ∪ resid B m).card + 1 +
      betaR (A + B) m (resid A m ∪ resid B m) ≤ (A + B).card := by
  have hΛ : resid A m ∪ resid B m = (A ∪ B).erase m := by
    rw [resid_erase hm hA h0A hmA, resid_erase hm hB h0B hmB, erase_union_distrib]
  have h2 : ∀ s ∈ resid A m ∪ resid B m, 2 ≤ (fib (A + B) m s).card := by
    intro s hs
    rw [hΛ] at hs
    obtain ⟨hsm, hs⟩ := mem_erase.1 hs
    have hsb : 0 ≤ s ∧ s ≤ m := by
      rcases mem_union.1 hs with hs | hs
      · exact hA s hs
      · exact hB s hs
    have hsl : s < m := lt_of_le_of_ne hsb.2 hsm
    have hmem : s ∈ A + B ∧ s + m ∈ A + B := by
      rcases mem_union.1 hs with hs | hs
      · exact ⟨mem_add.2 ⟨s, hs, 0, h0B, by ring⟩, mem_add.2 ⟨s, hs, m, hmB, rfl⟩⟩
      · exact ⟨mem_add.2 ⟨0, h0A, s, hs, by ring⟩, mem_add.2 ⟨m, hmA, s, hs, by ring⟩⟩
    have := card_le_card (show ({s, s + m} : Finset ℤ) ⊆ fib (A + B) m s by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.2 ⟨hmem.1, Int.emod_eq_of_lt hsb.1 hsl⟩
      · exact mem_filter.2 ⟨hmem.2, by rw [Int.add_emod_right, Int.emod_eq_of_lt hsb.1 hsl]⟩)
    rwa [card_pair (by omega)] at this
  have h3 : ∀ s ∈ ({0} : Finset ℤ), 3 ≤ (fib (A + B) m s).card := by
    intro s hs
    rw [mem_singleton.1 hs]
    have := card_le_card (show ({0, m, 2 * m} : Finset ℤ) ⊆ fib (A + B) m 0 by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with e | e | e <;> rw [e]
      · exact mem_filter.2 ⟨mem_add.2 ⟨0, h0A, 0, h0B, by ring⟩, by simp⟩
      · exact mem_filter.2 ⟨mem_add.2 ⟨0, h0A, m, hmB, by ring⟩, by simp⟩
      · exact mem_filter.2 ⟨mem_add.2 ⟨m, hmA, m, hmB, by ring⟩, by simp⟩)
    rwa [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      card_pair (by omega)] at this
  have hsub : resid A m ∪ resid B m ⊆ resid (A + B) m := by
    intro s hs
    obtain ⟨t, ht⟩ := card_pos.1 (show 0 < (fib (A + B) m s).card by have := h2 s hs; omega)
    exact mem_resid.2 ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  have h0Λ : ({0} : Finset ℤ) ⊆ resid A m ∪ resid B m := by
    intro z hz; rw [mem_singleton.1 hz]
    exact mem_union.2 (Or.inl (mem_resid.2 ⟨0, h0A, by simp⟩))
  have := card_ge_fibers (A + B) m (resid A m ∪ resid B m) {0} hsub h2 h0Λ h3
  simpa using this

/-- **Prop E0 (a)**, integer form. -/
theorem propE0a (hK : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp)
    {m a b c : ℤ} {A B : Finset ℤ} (ha : 13 ≤ a) (hA : InIcc A m) (hB : InIcc B m)
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B) (hmA : m ∈ A) (hmB : m ∈ B)
    (hcA : (A.card : ℤ) = a) (hcB : (B.card : ℤ) = b) (hab : a ≤ b) (hb1 : b ≤ a + 1)
    (hbc : b ≤ c) (hT : ((A + B).card : ℤ) = 2 * a + b - 1) (hm2 : 2 * a + b + c - 2 ≤ 2 * m)
    (hgcd : (A ∪ B).gcd id = 1) (hAB : A ≠ B) (hR : Rigid A B) :
    ((resid (A + B) m).card : ℤ) = a + b - 2 ∧ ((A ∪ B).card : ℤ) = a + 1 ∧
      ∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ A ∪ B → ¬ (s ∈ A + B ∧ s + m ∈ A + B) := by
  have hm : 0 < m := by omega
  have hPe := resid_erase hm hA h0A hmA
  have hQe := resid_erase hm hB h0B hmB
  have hu : ((resid A m).card : ℤ) = a - 1 := by
    rw [hPe, card_erase_of_mem hmA]; have : 1 ≤ A.card := card_pos.2 ⟨0, h0A⟩; push_cast; omega
  have hv : ((resid B m).card : ℤ) = b - 1 := by
    rw [hQe, card_erase_of_mem hmB]; have : 1 ≤ B.card := card_pos.2 ⟨0, h0B⟩; push_cast; omega
  have hΛe : resid A m ∪ resid B m = (A ∪ B).erase m := by rw [hPe, hQe, erase_union_distrib]
  have hlam : ((resid A m ∪ resid B m).card : ℤ) = (A ∪ B).card - 1 := by
    rw [hΛe, card_erase_of_mem (mem_union.2 (Or.inl hmA))]
    have : 1 ≤ (A ∪ B).card := card_pos.2 ⟨0, mem_union.2 (Or.inl h0A)⟩
    push_cast; omega
  have hcnt := count_E0 hm hA hB h0A h0B hmA hmB
  have hβ0 := betaR_nonneg' (A + B) m (resid A m ∪ resid B m)
  -- `k ≥ 1`
  have hk : (resid A m).card + 1 ≤ (resid A m ∪ resid B m).card := by
    by_contra hc'; push Not at hc'
    have hPΛ : resid A m ∪ resid B m = resid A m :=
      (eq_of_subset_of_card_le subset_union_left (by omega)).symm
    have hQP : resid B m ⊆ resid A m := fun x hx => hPΛ ▸ mem_union.2 (Or.inr hx)
    have hPQ : resid A m = resid B m := (eq_of_subset_of_card_le hQP (by omega)).symm
    apply hAB
    rw [← insert_erase hmA, ← insert_erase hmB, ← hPe, ← hQe, hPQ]
  have hgen : (insert m (resid A m ∪ resid B m)).gcd id = 1 := by
    rw [hΛe, insert_erase (mem_union.2 (Or.inl hmA))]; exact hgcd
  -- `|D| ≥ u + v`
  have hD : (resid A m).card + (resid B m).card ≤ ((resid (A + B) m).card : ℤ) := by
    by_contra hsmall; push Not at hsmall
    have hed : ED m A B := ⟨by omega, by rw [hPe]; exact mem_erase.2 ⟨by omega, h0A⟩,
      by rw [hQe]; exact mem_erase.2 ⟨by omega, h0B⟩, by omega, by omega, by omega, hgen, hk,
      by omega, by omega, by omega⟩
    obtain ⟨k', hk'm, hH⟩ := hed.goal hK hKem hQL hTS
    exact lemmaNoHeight m A B k' hm h0A hmA hk'm hR hH
  refine ⟨by omega, by omega, ?_⟩
  -- no doubled residue outside `Λ`
  intro s hs1 hs2 hsW ⟨hsT, hsmT⟩
  have hβz : betaR (A + B) m (resid A m ∪ resid B m) = 0 := by omega
  have hdbl := card_double_le (A + B) m (resid A m ∪ resid B m)
  rw [hβz] at hdbl
  have hsmem : s ∈ ((resid (A + B) m) \ (resid A m ∪ resid B m)).filter
      (fun s => 2 ≤ (fib (A + B) m s).card) := by
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨s, hsT, Int.emod_eq_of_lt (by omega) (by omega)⟩,
      fun h' => hsW (mem_of_mem_erase (hΛe ▸ h'))⟩, ?_⟩
    have := card_le_card (show ({s, s + m} : Finset ℤ) ⊆ fib (A + B) m s by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.2 ⟨hsT, Int.emod_eq_of_lt (by omega) (by omega)⟩
      · exact mem_filter.2 ⟨hsmT, by rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]⟩)
    rwa [card_pair (by omega)] at this
  have := card_pos.2 ⟨s, hsmem⟩
  omega

end BridgePlan.Finite
