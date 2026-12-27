import P.Bridge.ExtremalStatements
import P.Bridge.LimitStatements
import P.Bridge.WindowsStatements
import P.Bridge.ReduceStatements
import P.Bridge.ContactStatements
import P.Bridge.QuarterStatements

/-! # Infinitely many counterexamples if the assertion fails for arbitrarily large primes -/

open Filter

namespace BridgePlan

open LowDensity

/-- If the trio form fails at arbitrarily large primes, the set of failing primes is infinite. -/
theorem infinite_of_not (h : ¬ ∃ P0 : ℕ, ∀ (p : ℕ) (hp : p.Prime), P0 ≤ p → @TrioConjecture p ⟨hp⟩) :
    Set.Infinite {p : ℕ | ∃ hp : p.Prime, ¬ @TrioConjecture p ⟨hp⟩} := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  apply h
  refine ⟨B + 1, fun p hp hle => ?_⟩
  by_contra hc
  have := hB ⟨hp, hc⟩
  omega

end BridgePlan
