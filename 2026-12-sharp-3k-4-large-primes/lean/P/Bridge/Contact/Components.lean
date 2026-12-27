import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting connected components of finite unions

* `card_cc_of_disjoint`: a union of `m` pairwise disjoint nonempty closed connected sets has exactly
  `m` connected components;
* `card_cc_le` / `card_cc_lt`: a union of `m` nonempty connected sets has at most `m` components,
  and fewer if two of the sets meet.
-/

open Set Topology

namespace BridgePlan.Contact

variable {X : Type*} [TopologicalSpace X]

lemma isPreconnected_preimage_val {U : Set X} {K : Set X} (hK : IsPreconnected K) (hKU : K ⊆ U) :
    IsPreconnected ((Subtype.val : U → X) ⁻¹' K) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.mpr hKU]
  exact hK

lemma ccmk_eq_of_mem {U : Set X} {K : Set X} (hK : IsPreconnected K) (hKU : K ⊆ U)
    {x y : U} (hx : x.1 ∈ K) (hy : y.1 ∈ K) :
    (x : ConnectedComponents U) = y := by
  rw [ConnectedComponents.coe_eq_coe']
  exact (isPreconnected_preimage_val hK hKU).subset_connectedComponent hy hx

/-- A union of `m` nonempty connected sets has at most `m` connected components. -/
theorem card_cc_le {m : ℕ} (K : Fin m → Set X) (hK : ∀ i, IsPreconnected (K i))
    (hne : ∀ i, (K i).Nonempty) :
    Finite (ConnectedComponents (⋃ i, K i : Set X)) ∧
      ∃ f : Fin m → ConnectedComponents (⋃ i, K i : Set X), Function.Surjective f ∧
        ∀ i j, (K i ∩ K j).Nonempty → f i = f j := by
  set U : Set X := ⋃ i, K i
  have hsub : ∀ i, K i ⊆ U := fun i => subset_iUnion K i
  let pt : Fin m → U := fun i => ⟨(hne i).some, hsub i (hne i).some_mem⟩
  let f : Fin m → ConnectedComponents U := fun i => (pt i : ConnectedComponents U)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
    exact ⟨i, ccmk_eq_of_mem (hK i) (hsub i) (hne i).some_mem hi⟩
  refine ⟨Finite.of_surjective f hf, f, hf, fun i j ⟨y, hyi, hyj⟩ => ?_⟩
  have e1 : f i = ((⟨y, hsub i hyi⟩ : U) : ConnectedComponents U) :=
    ccmk_eq_of_mem (hK i) (hsub i) (hne i).some_mem hyi
  have e2 : f j = ((⟨y, hsub i hyi⟩ : U) : ConnectedComponents U) :=
    ccmk_eq_of_mem (hK j) (hsub j) (hne j).some_mem hyj
  rw [e1, e2]

theorem card_cc_le' {m : ℕ} (K : Fin m → Set X) (hK : ∀ i, IsPreconnected (K i))
    (hne : ∀ i, (K i).Nonempty) : Nat.card (ConnectedComponents (⋃ i, K i : Set X)) ≤ m := by
  obtain ⟨hfin, f, hf, -⟩ := card_cc_le K hK hne
  have := Nat.card_le_card_of_surjective f hf
  simpa using this

/-- If two of the sets meet, there are fewer than `m` components. -/
theorem card_cc_lt {m : ℕ} (K : Fin m → Set X) (hK : ∀ i, IsPreconnected (K i))
    (hne : ∀ i, (K i).Nonempty) {i j : Fin m} (hij : i ≠ j) (hm : (K i ∩ K j).Nonempty) :
    Nat.card (ConnectedComponents (⋃ i, K i : Set X)) < m := by
  classical
  obtain ⟨hfin, f, hf, hmeet⟩ := card_cc_le K hK hne
  have : Fintype (ConnectedComponents (⋃ i, K i : Set X)) := Fintype.ofFinite _
  have h := Fintype.card_lt_of_surjective_not_injective f hf (fun hinj => hij (hinj (hmeet i j hm)))
  rw [Nat.card_eq_fintype_card]
  simpa using h

/-- A union of `m` pairwise disjoint nonempty closed connected sets has exactly `m` components. -/
theorem card_cc_of_disjoint {m : ℕ} (K : Fin m → Set X) (hK : ∀ i, IsPreconnected (K i))
    (hne : ∀ i, (K i).Nonempty) (hcl : ∀ i, IsClosed (K i))
    (hdis : Pairwise fun i j => Disjoint (K i) (K j)) :
    Nat.card (ConnectedComponents (⋃ i, K i : Set X)) = m := by
  classical
  set U : Set X := ⋃ i, K i
  have hsub : ∀ i, K i ⊆ U := fun i => subset_iUnion K i
  have hex : ∀ x : U, ∃ i, x.1 ∈ K i := fun x => mem_iUnion.1 x.2
  let idx : U → Fin m := fun x => (hex x).choose
  have hidx : ∀ x : U, x.1 ∈ K (idx x) := fun x => (hex x).choose_spec
  have huniq : ∀ (x : U) i, x.1 ∈ K i → idx x = i := by
    intro x i hi
    by_contra h
    exact Set.disjoint_left.1 (hdis h) (hidx x) hi
  have hcont : Continuous idx := by
    rw [continuous_discrete_rng]
    intro i
    have : idx ⁻¹' {i} = ((Subtype.val : U → X) ⁻¹' (⋃ j ∈ ({i}ᶜ : Set (Fin m)), K j))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · rintro rfl j hj hx
        exact hj (huniq x j hx).symm
      · intro h
        by_contra hne'
        exact h (idx x) hne' (hidx x)
    rw [this]
    apply isOpen_compl_iff.mpr
    apply IsClosed.preimage continuous_subtypeVal
    exact (Set.toFinite _).isClosed_biUnion (fun j _ => hcl j)
  let g := hcont.connectedComponentsLift
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      simp only [g, Continuous.connectedComponentsLift_apply_coe] at hab
      have hy : y.1 ∈ K (idx x) := hab ▸ hidx y
      exact ccmk_eq_of_mem (hK _) (hsub _) (hidx x) hy
    · intro i
      obtain ⟨x, hx⟩ := hne i
      refine ⟨((⟨x, hsub i hx⟩ : U) : ConnectedComponents U), ?_⟩
      simp only [g, Continuous.connectedComponentsLift_apply_coe]
      exact huniq _ i hx
  rw [Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]

end BridgePlan.Contact
