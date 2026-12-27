import Mathlib.Topology.Connected.Clopen
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Connected components of a finite disjoint union of closed connected sets

`natCard_connectedComponents`: if `X = ⋃ i, Y i` with the `Y i` closed, connected and pairwise
disjoint (`ι` finite), then `X` has exactly `card ι` connected components. Used in B1.2 to identify
the count `l` of the theorem with the number of merged arcs of `A + B`.
-/

open Set

namespace Reduction

variable {α ι : Type*} [TopologicalSpace α] [Fintype ι]

theorem natCard_connectedComponents (X : Set α) (Y : ι → Set α) (hX : X = ⋃ i, Y i)
    (hcl : ∀ i, IsClosed (Y i)) (hcon : ∀ i, IsConnected (Y i))
    (hdis : Pairwise fun i j => Disjoint (Y i) (Y j)) :
    Nat.card (ConnectedComponents X) = Fintype.card ι := by
  have hYX : ∀ i, Y i ⊆ X := fun i => hX ▸ subset_iUnion Y i
  -- the component of a point of `Y i`
  have hcomp : ∀ i (x : X), (x : α) ∈ Y i → connectedComponent x = (↑) ⁻¹' Y i := by
    intro i x hx
    have hx' : x ∈ ((↑) ⁻¹' Y i : Set X) := hx
    apply Subset.antisymm
    · apply IsClopen.connectedComponent_subset _ hx'
      refine ⟨(hcl i).preimage continuous_subtypeVal, ?_⟩
      have : ((↑) ⁻¹' Y i : Set X)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), (↑) ⁻¹' Y j := by
        ext z
        simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
        constructor
        · intro hz
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hX.subset z.2)
          exact ⟨j, fun h => hz (h ▸ hj), hj⟩
        · rintro ⟨j, hji, hj⟩ hz
          exact Set.disjoint_left.1 (hdis hji) hj hz
      rw [← isClosed_compl_iff, this]
      exact (Set.toFinite _).isClosed_biUnion fun j _ => (hcl j).preimage continuous_subtypeVal
    · apply IsPreconnected.subset_connectedComponent _ hx'
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_inter_range,
        Subtype.range_coe, inter_eq_left.2 (hYX i)]
      exact (hcon i).isPreconnected
  have hpt : ∀ i, ∃ x : X, (x : α) ∈ Y i := fun i => by
    obtain ⟨y, hy⟩ := (hcon i).nonempty
    exact ⟨⟨y, hYX i hy⟩, hy⟩
  choose x hx using hpt
  let f : ι → ConnectedComponents X := fun i => ConnectedComponents.mk (x i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have := ConnectedComponents.coe_eq_coe.1 hij
      rw [hcomp i (x i) (hx i), hcomp j (x j) (hx j)] at this
      by_contra hne
      have hxi : x i ∈ ((↑) ⁻¹' Y j : Set X) := this ▸ hx i
      exact Set.disjoint_left.1 (hdis hne) (hx i) hxi
    · intro c
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hX.subset z.2)
      refine ⟨i, ConnectedComponents.coe_eq_coe.2 ?_⟩
      rw [hcomp i (x i) (hx i), hcomp i z hi]
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_eq_of_bijective f hf).symm

end Reduction
