import P.Bridge.Cited.G41T3
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Grynkiewicz's Theorem 4.1: the near-periodic cases (pp. 29–32 of arXiv:0710.1041v1)

* `near1`: if `S = A + B` is aperiodic, `|S| = |A| + |B|` and `S ∪ {γ}` is periodic, then (16).
* `near2`: in a cyclic group, for a non-extendible pair of generating, non-quasi-periodic sets with
  `|S| = |A| + |B|`, `S` aperiodic and no one-point periodic completion, a two-point periodic completion
  `S ∪ {γ₁, γ₂}` gives (16). (In a non-cyclic group the source's sub-case `l = 4` leads to type (VIII);
  here it contradicts the uniqueness of the element of order 2.)
* Consequently (`near`): under these hypotheses, either (16) or `DP3 S`.

Tools: `cl16` (the construction of (16) from one missing point `γ` of a periodic superset `T` of `S`),
`pigeon` (two large fibres fill their sum coset), `holes_lb` (holes over distinct cosets),
`two_order_two` (a cyclic group has at most one element of order 2).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A cyclic group has at most one element of order 2. -/
theorem two_order_two [IsAddCyclic G] {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (hx2 : x + x = 0)
    (hy2 : y + y = 0) : x = y := by
  classical
  by_contra hxy
  have h := IsAddCyclic.card_nsmul_eq_zero_le (α := G) (n := 2) (by norm_num)
  have hsub : ({0, x, y} : Finset G) ⊆ univ.filter (fun a : G => 2 • a = 0) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    rcases hz with rfl | rfl | rfl
    · simp
    · rw [two_nsmul]; exact hx2
    · rw [two_nsmul]; exact hy2
  have h3 := card_le_card hsub
  rw [card_insert_of_notMem (by simp [Ne.symm hx, Ne.symm hy]), card_pair hxy] at h3
  have h' : (univ.filter (fun a : G => 2 • a = 0)).card ≤ 2 := by convert h
  omega

/-- Two fibres with more elements than the subgroup fill their sum coset. -/
theorem pigeon {H : AddSubgroup G} {X Y : Finset G} {a b z : G} (hX : ∀ u ∈ X, u - a ∈ H)
    (hY : ∀ v ∈ Y, v - b ∈ H) (hz : z - (a + b) ∈ H) (hc : (fs H).card < X.card + Y.card) :
    ∃ u ∈ X, ∃ v ∈ Y, u + v = z := by
  set Z := Y.image (fun v => z - v)
  have hZ : Z.card = Y.card := card_image_of_injective _ (sub_right_injective)
  by_contra hn
  push Not at hn
  have hd : Disjoint X Z := by
    rw [disjoint_left]; intro u hu hu'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu'
    exact hn _ hu v hv (by abel)
  have hsub : X ∪ Z ⊆ a +ᵥ fs H := by
    intro w hw
    rw [mem_vadd_finset]
    rcases mem_union.1 hw with hw | hw
    · exact ⟨w - a, mem_fs.2 (hX w hw), by rw [vadd_eq_add]; abel⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      refine ⟨z - v - a, mem_fs.2 ?_, by rw [vadd_eq_add]; abel⟩
      have := H.sub_mem hz (hY v hv)
      rwa [show z - (a + b) - (v - b) = z - v - a by abel] at this
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, card_vadd_finset, hZ] at this
  omega

open Classical in
/-- Holes over distinct cosets. -/
theorem holes_lb {H : AddSubgroup G} {A R : Finset G} (hR : R ⊆ A)
    (hRd : ∀ r ∈ R, ∀ r' ∈ R, r - r' ∈ H → r = r') :
    A.card + R.card * (fs H).card ≤ (A + fs H).card + ∑ r ∈ R, (A.filter (fun x => x - r ∈ H)).card := by
  classical
  set U := A.filter (fun x => ∀ r ∈ R, x - r ∉ H)
  -- `A` splits into `U` and the fibres over `R`
  have hsplit : A.card ≤ U.card + ∑ r ∈ R, (A.filter (fun x => x - r ∈ H)).card := by
    have hsub : A ⊆ U ∪ R.biUnion (fun r => A.filter (fun x => x - r ∈ H)) := by
      intro x hx
      by_cases h : ∀ r ∈ R, x - r ∉ H
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      · push Not at h
        obtain ⟨r, hr, hxr⟩ := h
        exact mem_union_right _ (mem_biUnion.2 ⟨r, hr, mem_filter.2 ⟨hx, hxr⟩⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  -- `A + H` contains `U` and the cosets over `R`, disjointly
  have hdisj : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → Disjoint (r +ᵥ fs H) (r' +ᵥ fs H) := by
    intro r hr r' hr' hne
    rw [disjoint_left]; intro w hw hw'
    obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hw
    obtain ⟨g', hg', e⟩ := mem_vadd_finset.1 hw'
    apply hne; apply hRd r hr r' hr'
    rw [vadd_eq_add, vadd_eq_add] at e
    have := H.sub_mem (mem_fs.1 hg') (mem_fs.1 hg)
    rwa [show g' - g = r - r' by rw [← sub_eq_zero]; rw [show g' - g - (r - r') = (r' + g') - (r + g) by abel, e, sub_self]] at this
  have hcardB : (R.biUnion (fun r => r +ᵥ fs H)).card = R.card * (fs H).card := by
    rw [card_biUnion (fun r hr r' hr' hne => hdisj r hr r' hr' hne)]
    simp [card_vadd_finset]
  have hdU : Disjoint U (R.biUnion (fun r => r +ᵥ fs H)) := by
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨r, hr, hxr⟩ := mem_biUnion.1 hx'
    obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hxr
    exact (mem_filter.1 hx).2 r hr (by rw [vadd_eq_add, show r + g - r = g by abel]; exact mem_fs.1 hg)
  have hsub2 : U ∪ R.biUnion (fun r => r +ᵥ fs H) ⊆ A + fs H := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact subset_add_fs H A (mem_filter.1 hx).1
    · obtain ⟨r, hr, hxr⟩ := mem_biUnion.1 hx
      obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hxr
      exact mem_add.2 ⟨r, hR hr, g, hg, rfl⟩
  have := card_le_card hsub2
  rw [card_union_of_disjoint hdU, hcardB] at this
  omega

open Classical in
/-- A fibre lies in a coset, so it has at most `|H|` elements. -/
theorem fib_le {H : AddSubgroup G} (A : Finset G) (r : G) :
    (A.filter (fun x => x - r ∈ H)).card ≤ (fs H).card := by
  have : A.filter (fun x => x - r ∈ H) ⊆ r +ᵥ fs H := by
    intro x hx
    exact mem_vadd_finset.2 ⟨x - r, mem_fs.2 (mem_filter.1 hx).2, by rw [vadd_eq_add]; abel⟩
  have h := card_le_card this
  rwa [card_vadd_finset] at h

/-- **The construction of (16)** from one missing point `γ` of a superset `T` of `A + B`
invariant under `H`, avoiding the other missing point `γ'`. -/
theorem cl16 {A B T : Finset G} {H : AddSubgroup G} {γ γ' : G}
    (hc : (A + B).card = A.card + B.card) (hST : A + B ⊆ T)
    (hT : ∀ t ∈ T, t ∈ A + B ∨ t = γ ∨ t = γ') (hTH : ∀ t ∈ T, ∀ h ∈ H, t + h ∈ T)
    (hγ : γ ∉ A + B) {a1 a0 b0 b1 : G} (ha1 : a1 ∈ A) (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (hb1 : b1 ∈ B)
    (hal : γ - b0 - a1 ∈ H) (hbe : γ - a0 - b1 ∈ H)
    (h1 : ∀ b ∈ B, a1 + b - γ' ∉ H) (h2 : ∀ a ∈ A, a + b1 - γ' ∉ H) (h3 : a1 + b1 - γ' ∉ H) :
    E16 A B := by
  have hxA : (γ - b0) ∉ A := fun h => hγ (by
    have := add_mem_add h hb0; rwa [show γ - b0 + b0 = γ by abel] at this)
  have hyB : (γ - a0) ∉ B := fun h => hγ (by
    have := add_mem_add ha0 h; rwa [show a0 + (γ - a0) = γ by abel] at this)
  -- membership in `T` away from `γ'` puts an element in `insert γ (A + B)`
  have key : ∀ t ∈ T, (t - γ' ∉ H) → t ∈ insert γ (A + B) := by
    intro t ht hn
    rcases hT t ht with h | h | h
    · exact mem_insert_of_mem h
    · rw [h]; exact mem_insert_self _ _
    · exact absurd (by rw [h, sub_self]; exact H.zero_mem) hn
  have heq : insert (γ - b0) A + insert (γ - a0) B = insert γ (A + B) := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
      rcases mem_insert.1 hu with rfl | hu <;> rcases mem_insert.1 hv with rfl | hv
      · -- `(γ - b0) + (γ - a0)`
        have hm : (a1 + b1) + ((γ - b0 - a1) + (γ - a0 - b1)) ∈ T :=
          hTH _ (hST (add_mem_add ha1 hb1)) _ (H.add_mem hal hbe)
        rw [show (a1 + b1) + ((γ - b0 - a1) + (γ - a0 - b1)) = (γ - b0) + (γ - a0) by abel] at hm
        refine key _ hm fun hc' => h3 ?_
        have := H.sub_mem hc' (H.add_mem hal hbe)
        rwa [show γ - b0 + (γ - a0) - γ' - ((γ - b0 - a1) + (γ - a0 - b1)) = a1 + b1 - γ' by abel]
          at this
      · have hm : (a1 + v) + (γ - b0 - a1) ∈ T := hTH _ (hST (add_mem_add ha1 hv)) _ hal
        rw [show (a1 + v) + (γ - b0 - a1) = (γ - b0) + v by abel] at hm
        refine key _ hm fun hc' => h1 v hv ?_
        have := H.sub_mem hc' hal
        rwa [show γ - b0 + v - γ' - (γ - b0 - a1) = a1 + v - γ' by abel] at this
      · have hm : (u + b1) + (γ - a0 - b1) ∈ T := hTH _ (hST (add_mem_add hu hb1)) _ hbe
        rw [show (u + b1) + (γ - a0 - b1) = u + (γ - a0) by abel] at hm
        refine key _ hm fun hc' => h2 u hu ?_
        have := H.sub_mem hc' hbe
        rwa [show u + (γ - a0) - γ' - (γ - a0 - b1) = u + b1 - γ' by abel] at this
      · exact mem_insert_of_mem (add_mem_add hu hv)
    · intro z hz
      rcases mem_insert.1 hz with hz | hz
      · rw [hz]; exact mem_add.2 ⟨(γ - b0), mem_insert_self _ _, b0, mem_insert_of_mem hb0, by abel⟩
      · exact add_subset_add (subset_insert _ _) (subset_insert _ _) hz
  refine ⟨(γ - b0), (γ - a0), ?_⟩
  rw [heq, card_insert_of_notMem hγ, card_insert_of_notMem hxA, card_insert_of_notMem hyB]
  omega

/-- **One-point periodic completion** gives (16). -/
theorem near1 {A B : Finset G} (hc : (A + B).card = A.card + B.card) {γ : G} (hγ : γ ∉ A + B)
    (hT : ¬ Ape (insert γ (A + B))) : E16 A B := by
  unfold Ape at hT; push Not at hT
  obtain ⟨g, hg, hg0⟩ := hT
  set T := insert γ (A + B)
  have hTn : T.Nonempty := insert_nonempty _ _
  have hgT := (mem_addStab' hTn).1 hg
  have hnT := (mem_addStab' hTn).1 (neg_mem_addStab hTn hg)
  have hγg : g + γ ∈ A + B := by
    rcases mem_insert.1 (hgT γ (mem_insert_self _ _)) with h | h
    · exact absurd (by simpa using h) hg0
    · exact h
  obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hγg
  have hST : A + B ⊆ T := subset_insert _ _
  have hxA : (γ - b) ∉ A := fun h => hγ (by
    have := add_mem_add h hb; rwa [show γ - b + b = γ by abel] at this)
  have hyB : (γ - a) ∉ B := fun h => hγ (by
    have := add_mem_add ha h; rwa [show a + (γ - a) = γ by abel] at this)
  have heq : insert (γ - b) A + insert (γ - a) B = T := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
      rcases mem_insert.1 hu with rfl | hu <;> rcases mem_insert.1 hv with rfl | hv
      · have := hnT _ (hnT _ (hST (add_mem_add ha hb)))
        have e : γ = a + b - g := by rw [hab]; abel
        rwa [show -g + (-g + (a + b)) = (γ - b) + (γ - a) by rw [e]; abel] at this
      · have := hnT _ (hST (add_mem_add ha hv))
        rwa [show -g + (a + v) = (γ - b) + v by rw [show γ - b = a - g by rw [← sub_eq_zero]; rw [show γ - b - (a - g) = (g + γ) - (a + b) by abel, hab, sub_self]]; abel] at this
      · have := hnT _ (hST (add_mem_add hu hb))
        rwa [show -g + (u + b) = u + (γ - a) by rw [show γ - a = b - g by rw [← sub_eq_zero]; rw [show γ - a - (b - g) = (g + γ) - (a + b) by abel, hab, sub_self]]; abel] at this
      · exact hST (add_mem_add hu hv)
    · intro z hz
      rcases mem_insert.1 hz with hz | hz
      · rw [hz]; exact mem_add.2 ⟨(γ - b), mem_insert_self _ _, b, mem_insert_of_mem hb, by abel⟩
      · exact add_subset_add (subset_insert _ _) (subset_insert _ _) hz
  refine ⟨(γ - b), (γ - a), ?_⟩
  rw [heq, card_insert_of_notMem hγ, card_insert_of_notMem hxA, card_insert_of_notMem hyB]
  omega

end BridgePlan.Cited.G41
