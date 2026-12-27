import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.Compact

/-!
# Closed connected subsets of the circle are arcs

`arc_of_isPreconnected`: a nonempty closed preconnected subset of `ℝ/ℤ` missing the point `a` is
`coe '' [b, c]` with `a < b ≤ c < a + 1`. Proof: cut the circle at `a`
(`AddCircle.openPartialHomeomorphCoe`); the preimage in `(a, a+1)` is compact, nonempty and
preconnected, hence the interval between its infimum and supremum.

Consequence used in §4: every connected component of a proper closed subset of the circle is an arc.
-/

open Set Topology

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

/-- **A closed connected proper subset of the circle is an arc.** -/
theorem arc_of_isPreconnected {C : Set 𝕋} (hC : IsClosed C) (hpc : IsPreconnected C)
    (hne : C.Nonempty) (a : ℝ) (ha : (a : 𝕋) ∉ C) :
    ∃ b c : ℝ, a < b ∧ b ≤ c ∧ c < a + 1 ∧ C = ((↑) : ℝ → 𝕋) '' Icc b c := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set e := AddCircle.openPartialHomeomorphCoe (p := (1 : ℝ)) a
  have hCt : C ⊆ e.target := by
    intro y hy hy'; exact ha (by simpa [e] using (mem_singleton_iff.1 hy') ▸ hy)
  set D := e.symm '' C with hD
  have hcont : ContinuousOn e.symm C := e.continuousOn_symm.mono hCt
  have hDc : IsCompact D := hC.isCompact.image_of_continuousOn hcont
  have hDp : IsPreconnected D := hpc.image _ hcont
  have hDne : D.Nonempty := hne.image _
  have hDs : D ⊆ Ioo a (a + 1) := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hCt hy)
  set b := sInf D
  set c := sSup D
  have hb : b ∈ D := hDc.sInf_mem hDne
  have hc : c ∈ D := hDc.sSup_mem hDne
  have hDeq : D = Icc b c := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨csInf_le hDc.bddBelow hx, le_csSup hDc.bddAbove hx⟩
    · exact hDp.Icc_subset hb hc
  refine ⟨b, c, (hDs hb).1, csInf_le_csSup hDne hDc.bddBelow hDc.bddAbove, (hDs hc).2, ?_⟩
  rw [← hDeq, hD, image_image]
  conv_lhs => rw [← image_id C]
  refine image_congr fun y hy => ?_
  exact (e.right_inv (hCt hy)).symm

/-- Connected components of a closed set are closed. -/
lemma isClosed_connectedComponentIn {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClosed S)
    (x : X) : IsClosed (connectedComponentIn S x) := by
  by_cases hx : x ∈ S
  · have hsub : closure (connectedComponentIn S x) ⊆ S :=
      closure_minimal (connectedComponentIn_subset S x) hS
    have : closure (connectedComponentIn S x) ⊆ connectedComponentIn S x :=
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx)) hsub
    exact closure_subset_iff_isClosed.1 this
  · have : connectedComponentIn S x = ∅ := by
      rw [← not_nonempty_iff_eq_empty, connectedComponentIn_nonempty_iff]; exact hx
    rw [this]; exact isClosed_empty

/-- **Components of a proper closed subset of the circle are arcs.** -/
theorem component_eq_arc {S : Set 𝕋} (hS : IsClosed S) (a : ℝ) (ha : (a : 𝕋) ∉ S) {x : 𝕋}
    (hx : x ∈ S) : ∃ b c : ℝ, a < b ∧ b ≤ c ∧ c < a + 1 ∧
      connectedComponentIn S x = ((↑) : ℝ → 𝕋) '' Icc b c :=
  arc_of_isPreconnected (isClosed_connectedComponentIn hS x) isPreconnected_connectedComponentIn
    ⟨x, mem_connectedComponentIn hx⟩ a (fun h => ha (connectedComponentIn_subset S x h))

end BridgePlan.Windows
