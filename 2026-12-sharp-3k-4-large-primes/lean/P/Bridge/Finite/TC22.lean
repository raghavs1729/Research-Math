import P.Bridge.Finite.TC21

/-!
# THRESHOLD, `lem:th2uend`: assembly

`th2uend_proof`: `Th2uEndHyp` from Kneser and Kemperman: `|2K| < k` (`TC.end_small`); `|2K| = k`: `h = 3`
(`TC.end_h3`), the closure (`TC.end_close`), then `2ᾱ ∈ K` (`TC.end_QL`), `|K| ≤ 3` (`TC.end_tiny`),
`|K| = 4` (`end_seven`), `|K| ≥ 5` (`end_big`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem th2uend_proof (hK : KneserRes) (hKem : KempermanHyp) : Th2uEndHyp := by
  intro m a k κ α A h hD hm3 hap hk2 hkm hkd h23 hκ hα0 hαm hαP hαK hακ hfA hcr huq hS hSap
  have hk0 : 0 < k := by omega
  have hβ0 := h.beta0 hD
  have hQL := quotLemma_proof hK
  by_cases hsm : ((resid (resid A k + resid A k) k).card : ℤ) < k
  · exact h.end_small hKem hQL hD hk2 hkm hkd h23 hκ ⟨hα0, hαm⟩ hαP hfA hcr huq hsm
  have hle : ((resid (resid A k + resid A k) k).card : ℤ) ≤ k := by
    have := card_le_card (show resid (resid A k + resid A k) k ⊆ Ico 0 k from fun z hz =>
      mem_Ico.2 (resid_bd hk0 hz))
    rw [Int.card_Ico] at this; omega
  have hfull : ((resid (resid A k + resid A k) k).card : ℤ) = k := by omega
  have hk : k = 2 * ((resid A k).card : ℤ) - 1 := by omega
  obtain ⟨hh3, -, hPα, hfib⟩ := h.end_h3 hm3 hk2 hkd h23 hκ ⟨hα0, hαm⟩ hαP hαK hακ hfA hk
  have hcl : ∀ X ∈ resid A k, X ≠ κ → ∀ Y ∈ resid A k, Y ≠ κ → ¬ (X = α % k ∧ Y = α % k) →
      (X + Y) % k ∈ resid A k := fun X hX hXκ Y hY hYκ hXY =>
    h.end_close hβ0 hk0 hkd hh3 hfib hPα hX hXκ hY hYκ hXY
  by_cases h2α : (α % k + α % k) % k ∈ resid A k
  · exact h.end_QL hQL hk2 hkd hκ hcr huq hcl h2α
  by_cases h3 : (resid A k).card ≤ 3
  · exact h.end_tiny hk2 hkd hk hfull h3
  by_cases h4 : (resid A k).card = 4
  · have hk7 : k = 7 := by rw [hk, h4]; norm_num
    subst hk7
    exact h.noRes (by norm_num) hkd (end_seven (fun x hx => resid_bd (by norm_num) hx) hκ hαK hακ h4
      hcl)
  · exact end_big hK (K := resid A k) (γ := (α % k + α % k) % k) hk0
      (fun x hx => resid_bd hk0 hx) hκ hk (by omega) huq (fun X hX Y hY => by
        by_cases e : X = α % k ∧ Y = α % k
        · rw [e.1, e.2]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (hcl X (mem_of_mem_erase hX) (ne_of_mem_erase hX) Y
            (mem_of_mem_erase hY) (ne_of_mem_erase hY) e))

end BridgePlan.Finite
