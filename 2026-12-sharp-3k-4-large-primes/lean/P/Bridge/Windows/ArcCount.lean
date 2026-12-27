import P.Bridge.Windows.CircleArcs
import P.Statement

/-!
# Counting components (step 2b of the route for 4.3; w5 "One full band", first paragraph)

`three_points_two_components`: if every point of a closed `S ⊆ 𝕋` lies on an arc of length `ℓ` inside `S`,
`volume S ≤ 3ℓ`, and the component of `x` has volume `> ℓ`, then among `x, y, z ∈ S` two share a
component (so `S` has at most two components). In 4.3: `S = 𝕋 ∖ int W = K_Y + X`, `ℓ = 1/4`,
`volume S = 3/4`, and the component containing `Y' + X` (`Y'` an open arc of `Y`) is longer than `1/4`.
-/

open MeasureTheory Set

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

lemma disjoint_components {X : Type*} [TopologicalSpace X] {S : Set X} {x y : X}
    (h : y ∉ connectedComponentIn S x) :
    Disjoint (connectedComponentIn S x) (connectedComponentIn S y) := by
  rw [Set.disjoint_left]
  intro w hwx hwy
  apply h
  rw [connectedComponentIn_eq hwx, ← connectedComponentIn_eq hwy]
  exact mem_connectedComponentIn (connectedComponentIn_subset S y hwy |> fun _ =>
    (connectedComponentIn_nonempty_iff.1 ⟨w, hwy⟩))

lemma volume_component_ge {S : Set 𝕋} (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ < 1)
    (harc : ∀ x ∈ S, ∃ c, x ∈ CirclePlan.arc 1 c ℓ ∧ CirclePlan.arc 1 c ℓ ⊆ S) {x : 𝕋} (hx : x ∈ S) :
    ENNReal.ofReal ℓ ≤ volume (connectedComponentIn S x) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨c, hxc, hcS⟩ := harc x hx
  have hpc : IsPreconnected (CirclePlan.arc 1 c ℓ) :=
    isPreconnected_Icc.image _ (AddCircle.continuous_mk' 1).continuousOn
  rw [← CirclePlan.volume_arc c ℓ hℓ0 hℓ1]
  exact measure_mono (hpc.subset_connectedComponentIn hxc hcS)

/-- **At most two components.** -/
theorem three_points_two_components {S : Set 𝕋} (hS : IsClosed S) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ < 1) (harc : ∀ x ∈ S, ∃ c, x ∈ CirclePlan.arc 1 c ℓ ∧ CirclePlan.arc 1 c ℓ ⊆ S)
    (hvol : volume S ≤ ENNReal.ofReal (3 * ℓ)) {x y z : 𝕋} (_hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hbig : ENNReal.ofReal ℓ < volume (connectedComponentIn S x)) :
    y ∈ connectedComponentIn S x ∨ z ∈ connectedComponentIn S x ∨ z ∈ connectedComponentIn S y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have dxy := disjoint_components h1
  have dxz := disjoint_components h2
  have dyz := disjoint_components h3
  have mC : ∀ w, MeasurableSet (connectedComponentIn S w) := fun w =>
    (isClosed_connectedComponentIn hS w).measurableSet
  have hsum : volume (connectedComponentIn S x ∪ connectedComponentIn S y ∪ connectedComponentIn S z)
      = volume (connectedComponentIn S x) + volume (connectedComponentIn S y) +
        volume (connectedComponentIn S z) := by
    rw [measure_union (Disjoint.union_left dxz dyz) (mC z), measure_union dxy (mC y)]
  have hle : volume (connectedComponentIn S x ∪ connectedComponentIn S y ∪ connectedComponentIn S z)
      ≤ volume S := measure_mono (union_subset (union_subset (connectedComponentIn_subset _ _)
        (connectedComponentIn_subset _ _)) (connectedComponentIn_subset _ _))
  have g : ENNReal.ofReal ℓ + ENNReal.ofReal ℓ + ENNReal.ofReal ℓ <
      volume (connectedComponentIn S x) + volume (connectedComponentIn S y) +
        volume (connectedComponentIn S z) :=
    ENNReal.add_lt_add_of_lt_of_le (by simp)
      (ENNReal.add_lt_add_of_lt_of_le (by simp) hbig (volume_component_ge ℓ hℓ0 hℓ1 harc hy))
      (volume_component_ge ℓ hℓ0 hℓ1 harc hz)
  rw [← hsum] at g
  have : ENNReal.ofReal (3 * ℓ) = ENNReal.ofReal ℓ + ENNReal.ofReal ℓ + ENNReal.ofReal ℓ := by
    rw [← ENNReal.ofReal_add hℓ0 hℓ0, ← ENNReal.ofReal_add (by linarith) hℓ0]; ring_nf
  rw [← this] at g
  exact absurd hvol (not_le.2 (g.trans_le hle))

end BridgePlan.Windows
