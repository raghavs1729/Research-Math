import P.Bridge.Assembly.Assembly
import P.Bridge.Assemble.B3
import P.Bridge.Reduce.L13Circle
import P.Bridge.Assemble.B4
import P.Bridge.Assemble.B7
import P.Bridge.Assemble.B5

/-!
# The bridge from the two circle theorems to large primes

`bridge_small_of L H` uses the low-density results collected in `L : LowDensityHyps`.
The auxiliary argument `H : OpenHyps` has no fields. The steps in the proof of Theorem C are:

* C1 uses `largePrime_of_trio'` and `failSeq_of_infinite'`.
* C2 excludes the half turn by `no_halfTurn_A` (`B3.lean`).
* C3 obtains a concrete limit group by `goodLimit_exists_A` (`B4.lean`) from
  `goodLimit_exists_ld` (`Limit/Trace.lean`).
* C4 excludes windows by `no_windows_above_four_A` and `no_semicircles_A` (`B5.lean`).
* C5 applies `circleModel_exists'` (`Reduce/L13Circle.lean`) to `hG` and `hW`.
  Local optimality enters through `LocalOptimal` in this step.
* C6 uses `Contact.above_four''` with the window exclusion and `tracePairBound_A` (`B7.lean`).
* C7–C9 use `Contact.noSemicircles_of_windows'`, `Contact.cnt_ge_two'`,
  `Contact.rational_approx'`, `Contact.cnt_ne_two''` (with `PairOne` from `pairOne_A`),
  `Contact.not_three_translates'` (with `TrioSat` from `trioSat_A`), and `Contact.at_four_of`.
-/

open Filter

namespace BridgePlan.Assemble

open LowDensity

/-- **The bridge**, from the low-density results and an empty auxiliary structure. -/
theorem bridge_small_of (L : LowDensityHyps) (H : OpenHyps) :
    CirclePlan.CircleTheorem → BridgePlan.QuarterTheoremSmall → BridgePlan.LargePrimeTheorem := by
  intro hC hQ
  apply largePrime_of_trio'
  by_contra hne
  obtain ⟨F⟩ := failSeq_of_infinite' (infinite_of_not hne)
  obtain ⟨hG⟩ := goodLimit_exists_A L F (no_halfTurn_A L H)
  have hαle : hG.α ≤ 1 / 4 := hG.α_range.2
  have hW : NoCoreWindows hG := by
    intro χ hχ
    rcases hαle.lt_or_eq with hlt | heq
    · exact no_windows_above_four_A L hG hlt χ
        ⟨hχ 0 (Or.inl (by decide)), hχ 1 (Or.inl (by decide))⟩
    · apply no_semicircles_A L H F hG heq χ
      intro i
      have := hχ i (Or.inr heq)
      rwa [heq, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at this
  obtain ⟨M, hM⟩ := circleModel_exists' hG hW
  subst hM
  rcases hαle.lt_or_eq with hlt | heq
  · exact Contact.above_four'' hC M hlt (fun χ => no_windows_above_four_A L M.toGoodLimit hlt χ)
      (tracePairBound_A L M)
  · have hS := Contact.noSemicircles_of_windows' M heq
      (fun χ => no_semicircles_A L H F M.toGoodLimit heq χ)
    exact Contact.at_four_of hQ Contact.rational_approx' M heq
      (fun i => by
        have := Contact.cnt_ge_two' M heq hS i
        have := Contact.cnt_ne_two'' M heq hS (pairOne_A L M) i
        omega)
      (Contact.not_three_translates' M heq hS (trioSat_A F)) hS

/-- The bridge statement, `BridgeTheoremSmall`, from the same inputs. -/
theorem bridgeTheoremSmall_of (L : LowDensityHyps) (H : OpenHyps) : BridgeTheoremSmall :=
  bridge_small_of L H

end BridgePlan.Assemble

#print axioms BridgePlan.Assemble.bridge_small_of
