/-
Connectivity of the second member of an extremal failure (Loss.lean, `Extremal.connected`, applied
to the swapped trio): `B` is connected in the graph on `B` with `y ~ y'` iff `y - y' ∈ A - A`.
-/
import LowDensity.SmallExcess.Defs
import LowDensity.Loss

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

variable {p : ℕ} [Fact p.Prime]

/-- `B` is connected under steps in `A - A` (the swap of `Extremal.connected`). -/
theorem Extremal.connected_swap {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    Growth.Connected B A :=
  h.swap.connected

/-- Plain form: any two points of `B` are joined by a path in `B` whose steps `u → v` have
`u - v ∈ A - A`. -/
theorem Extremal.connected_B {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    ∀ y ∈ B, ∀ y' ∈ B,
      Relation.ReflTransGen (fun u v : ZMod p => u ∈ B ∧ v ∈ B ∧ u - v ∈ A - A) y y' := by
  intro y hy y' hy'
  refine Relation.ReflTransGen.mono ?_ y y' (Extremal.connected_swap h y hy y' hy')
  rintro u v ⟨hu, hv, hd⟩
  refine ⟨hu, hv, ?_⟩
  obtain ⟨a, ha, a', ha', e⟩ := Finset.mem_sub.mp hd
  exact Finset.mem_sub.mpr ⟨a', ha', a, ha, by linear_combination -e⟩

/-- Plain form with explicit witnesses: any two points of `B` are joined by a path in `B` whose
steps `u → v` satisfy `u - v = a - a'` for some `a, a' ∈ A`. -/
theorem Extremal.connected_B' {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    ∀ y ∈ B, ∀ y' ∈ B,
      Relation.ReflTransGen
        (fun u v : ZMod p => u ∈ B ∧ v ∈ B ∧ ∃ a ∈ A, ∃ a' ∈ A, u - v = a - a') y y' := by
  intro y hy y' hy'
  refine Relation.ReflTransGen.mono ?_ y y' (Extremal.connected_B h y hy y' hy')
  rintro u v ⟨hu, hv, hd⟩
  obtain ⟨a, ha, a', ha', e⟩ := Finset.mem_sub.mp hd
  exact ⟨hu, hv, a, ha, a', ha', e.symm⟩

/-- The same for `A` under steps in `B - B` (`Extremal.connected`, restated in the plain form). -/
theorem Extremal.connected_A {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    ∀ x ∈ A, ∀ x' ∈ A,
      Relation.ReflTransGen (fun u v : ZMod p => u ∈ A ∧ v ∈ A ∧ u - v ∈ B - B) x x' :=
  Extremal.connected_B h.swap

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.Extremal.connected_swap
#print axioms LowDensity.SmallExcess.Extremal.connected_B
#print axioms LowDensity.SmallExcess.Extremal.connected_B'
#print axioms LowDensity.SmallExcess.Extremal.connected_A
