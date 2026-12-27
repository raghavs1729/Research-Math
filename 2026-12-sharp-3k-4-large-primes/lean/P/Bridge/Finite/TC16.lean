import P.Bridge.Finite.TC15

/-!
# THRESHOLD, `lem:th2u`: assembly

`th2u_of`: `Th2uHyp` from Kneser, Kemperman, Grynkiewicz's Theorem 4.1 (`Gry41Hyp`) and `Th2uEndHyp`:
Theorem 4.1 on `(P, P)` gives a quasi-periodic decomposition (case (a)) or eq. (16); with (16), either
`P` is extendible (case (b)) or the reduction of case (c) applies, with `S` periodic or aperiodic.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem th2u_of (hK : KneserRes) (hKem : KempermanHyp) (hGry : Gry41Hyp) (hT2e : Th2uEndHyp) :
    Th2uHyp := by
  intro m a A h hD hm3
  have hm0 := h.mpos; have hPc := h.Pcard; have ha := h.ha
  have hap := h.aper hK
  have hQL := quotLemma_proof hK
  rcases hGry m (resid A m) (resid A m) hm0 h.Pb h.Pb (by omega) (by omega) (by rw [h.sumD]; omega)
      (by rw [h.sumD]; exact hap) with
    ⟨α, β, hα0, hαm, hβ0, hβm, h16⟩ | ⟨k, hk2, hkm, hkd, x0, hx0, y0, hy0, hfP, hfQ, hcr, huq⟩
  · by_cases hext : ∃ x, 0 ≤ x ∧ x < m ∧ x ∉ resid A m ∧
        resid (insert x (resid A m) + resid A m) m = resid (A + A) m
    · obtain ⟨x, hx0, hxm, hxP, hx⟩ := hext
      exact h.caseB hQL hKem hD hap hm3 ⟨hx0, hxm⟩ hxP hx
    · push Not at hext
      obtain ⟨hαP, hβP, hS, -, -⟩ := h.red16 hD h16 (fun x h0 h1 hx => hext x h0 h1 hx) ⟨hα0, hαm⟩
        ⟨hβ0, hβm⟩
      by_cases hSap : Aper m (resid (insert α (resid A m) + insert β (resid A m)) m)
      · exact h.caseCaper hKem hQL hT2e hD hap hm3 ⟨hα0, hαm⟩ ⟨hβ0, hβm⟩ hαP hβP hS hSap
      · exact h.caseCper hK hQL hD hap ⟨hα0, hαm⟩ ⟨hβ0, hβm⟩ hαP hβP hS hSap
  · exact h.caseA hQL hD hap hk2 hkm hkd hx0 hy0 hfP hfQ hcr huq

end BridgePlan.Finite
