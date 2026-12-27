import P.Bridge.Finite.TC7
import P.Bridge.Finite.TC2

/-!
# THRESHOLD's integer consequence: assembly (w4.tex `rem:thabstract`)

`Th2uHyp`: Lemmas `lem:th2u` and `lem:th2uend` (aperiodic `D` with `|D| = 2u` and `m ≥ 2a + 1` is
impossible), as a statement. `TC.kneser`: aperiodic `D` gives `|D| ≥ 2u − 1`. `intCons_of`:
`IntConsHyp` from Kneser, Kemperman, Lemma integer and `Th2uHyp`: `D` is aperiodic, `|D| ∈ {2u − 1, 2u}`,
`2u − 1` is excluded (`TC.crit`), `2u` with `m ≥ 2a + 1` by `Th2uHyp`, and `m = 2a` gives few runs
(`TC.last`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Lemmas `lem:th2u`, `lem:th2uend` of w4.tex. -/
def Th2uHyp : Prop :=
  ∀ (m a : ℤ) (A : Finset ℤ), TC m a A → ((resid (A + A) m).card : ℤ) = 2 * a - 2 →
    2 * a + 1 ≤ m → False

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

theorem kneser (hK : KneserRes) : 2 * a - 3 ≤ ((resid (A + A) m).card : ℤ) := by
  have hm0 := h.mpos; have hPc := h.Pcard
  have hap := h.aper hK
  have h0P : (0 : ℤ) ∈ resid A m := (h.memP).2 ⟨h.h0, by have := h.hm2; have := h.ha; omega⟩
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK m (resid A m) (resid A m) hm0 ⟨0, h0P⟩ ⟨0, h0P⟩
    h.Pb h.Pb
  have e : (resid A m + resid A m).image (· % m) = resid (A + A) m := h.sumD
  rw [e] at hkcl hkK
  have hk1 : hk = 1 := by
    by_contra hk1
    obtain ⟨K, hK'⟩ := hkn
    have hKpos : 0 < K := by
      rcases lt_trichotomy K 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hK'; omega
      · exact h'
    have hnK : m / hk = K := by rw [hK']; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have hKn : K < m := by
      have : 2 ≤ hk := by omega
      rw [hK']; nlinarith
    obtain ⟨s, hs, hs'⟩ := hap K hKpos hKn
    exact hs' (hkcl s hs)
  rw [hk1] at hkK; omega

end TC

/-- **THRESHOLD's integer consequence** from Kneser, Kemperman, Lemma integer and `Th2uHyp`. -/
theorem intCons_of (hK : KneserRes) (hKem : KempermanHyp) (hAP : IntegerAP) (hT2 : Th2uHyp) :
    IntConsHyp := by
  intro W m h14 hW h0 hmW hg h2W hF
  by_cases hm2 : 2 * (W.card : ℤ) ≤ m
  · have h : TC m W.card W := ⟨by exact_mod_cast h14, hW, h0, hmW, rfl, hg, h2W, hF, hm2⟩
    have hkn := h.kneser hK
    have hcnt := h.count
    have hβ := betaR_nonneg' (W + W) m (resid W m)
    have hD : ((resid (W + W) m).card : ℤ) = 2 * W.card - 2 := by
      rcases (show ((resid (W + W) m).card : ℤ) = 2 * W.card - 3 ∨
          ((resid (W + W) m).card : ℤ) = 2 * W.card - 2 by omega) with e | e
      · exact (h.crit hK hKem (quotLemma_proof hK) (twoSing_proof hK) e).elim
      · exact e
    have hm : m = 2 * W.card := by
      by_contra hne
      exact hT2 m W.card W h hD (by omega)
    refine ⟨by omega, fun _ => ?_⟩
    obtain ⟨e, he1, -, hr⟩ := h.last hAP hm hD
    exact ⟨e, he1, hr⟩
  · exact ⟨by omega, fun e => by omega⟩

end BridgePlan.Finite
