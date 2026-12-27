import Mathlib

/-!
# Block `HalfB`: Lemma w8b-groups, the counting core

w8b-s4.tex, Lemma w8b-groups. Abstract form: `S` a finite set of integers, `H ⊆ [1, G]` with `h`
elements, `T` a set of at most `D` "slack positions", and every `v − u` (`v ∈ S`, `u ∈ H`) in `S ∪ T`.
* `starts_card`: the group starts `g ∈ G₀` (elements of `S` with no element of `S` in `[g − G, g − 1]`)
  number at most `D / h` (their windows `g − H` are disjoint and lie in `T`).
* `extent_card`: if `v₁ > … > v_m` in `S` have consecutive differences `> G`, then the sets `vᵢ − H` are
  disjoint, and at least `m h − D` of their elements lie in `S`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Groups

/-- Translates `g − H` of a set `H ⊆ [1, G]` by points more than `G` apart are disjoint. -/
theorem disj_windows {H : Finset ℤ} {G : ℤ} (hH : ∀ u ∈ H, 1 ≤ u ∧ u ≤ G) {g g' : ℤ}
    (hgg : G < g' - g) : Disjoint (H.image (fun u => g - u)) (H.image (fun u => g' - u)) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  obtain ⟨u', hu', e⟩ := mem_image.1 hx'
  have := hH u hu; have := hH u' hu'
  omega

/-- **The number of group starts.** -/
theorem starts_card {S T H : Finset ℤ} {G D : ℤ} (hH : ∀ u ∈ H, 1 ≤ u ∧ u ≤ G) (hHne : H.Nonempty)
    (hT : (T.card : ℤ) ≤ D) (hST : ∀ v ∈ S, ∀ u ∈ H, v - u ∈ S ∨ v - u ∈ T)
    (G0 : Finset ℤ) (hG0 : G0 ⊆ S) (hgap : ∀ g ∈ G0, ∀ s ∈ S, ¬ (g - G ≤ s ∧ s ≤ g - 1)) :
    (G0.card : ℤ) * H.card ≤ D := by
  classical
  -- the windows lie in `T` and are pairwise disjoint
  have hwin : ∀ g ∈ G0, H.image (fun u => g - u) ⊆ T := by
    intro g hg x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    rcases hST g (hG0 hg) u hu with h | h
    · exfalso; have := hH u hu; exact hgap g hg _ h ⟨by omega, by omega⟩
    · exact h
  have hdisj : (G0 : Set ℤ).PairwiseDisjoint (fun g => H.image (fun u => g - u)) := by
    intro g hg g' hg' hne
    simp only [Function.onFun]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · by_cases hfar : G < g' - g
      · exact disj_windows hH hfar
      · exfalso
        exact hgap g' hg' g (hG0 hg) ⟨by omega, by omega⟩
    · by_cases hfar : G < g - g'
      · exact (disj_windows hH hfar).symm
      · exfalso
        exact hgap g hg g' (hG0 hg') ⟨by omega, by omega⟩
  have hsub : G0.biUnion (fun g => H.image (fun u => g - u)) ⊆ T := biUnion_subset.2 hwin
  have hc := card_le_card hsub
  rw [card_biUnion hdisj] at hc
  have : ∀ g ∈ G0, (H.image (fun u => g - u)).card = H.card := fun g _ =>
    card_image_of_injective _ (fun a b h => by simpa using h)
  rw [sum_congr rfl this, sum_const, smul_eq_mul] at hc
  have : ((G0.card * H.card : ℕ) : ℤ) ≤ T.card := by exact_mod_cast hc
  push_cast at this
  linarith

/-- **The extent of a group.** -/
theorem extent_card {S T H : Finset ℤ} {G D : ℤ} (hH : ∀ u ∈ H, 1 ≤ u ∧ u ≤ G)
    (hT : (T.card : ℤ) ≤ D) (hST : ∀ v ∈ S, ∀ u ∈ H, v - u ∈ S ∨ v - u ∈ T)
    (V : Finset ℤ) (hV : V ⊆ S) (hsep : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → G < |v - v'|) :
    (V.card : ℤ) * H.card - D ≤ ((V.biUnion (fun v => H.image (fun u => v - u))).filter
      (· ∈ S)).card := by
  classical
  have hdisj : (V : Set ℤ).PairwiseDisjoint (fun v => H.image (fun u => v - u)) := by
    intro v hv v' hv' hne
    simp only [Function.onFun]
    have := hsep v hv v' hv' hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact disj_windows hH (by rw [abs_of_neg (by omega)] at this; omega)
    · exact (disj_windows hH (by rw [abs_of_pos (by omega)] at this; omega)).symm
  set U := V.biUnion (fun v => H.image (fun u => v - u))
  have hU : U.card = V.card * H.card := by
    rw [card_biUnion hdisj]
    have : ∀ v ∈ V, (H.image (fun u => v - u)).card = H.card := fun v _ =>
      card_image_of_injective _ (fun a b h => by simpa using h)
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  have hnot : U.filter (· ∉ S) ⊆ T := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hxU, hxS⟩ := hx
    obtain ⟨v, hv, hx⟩ := mem_biUnion.1 hxU
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    rcases hST v (hV hv) u hu with h | h
    · exact absurd h hxS
    · exact h
  have h1 := card_le_card hnot
  have h2 := card_filter_add_card_filter_not (s := U) (fun x => x ∈ S)
  have h3 : ((U.filter (· ∈ S)).card : ℤ) + (U.filter (· ∉ S)).card = V.card * H.card := by
    exact_mod_cast (h2.trans hU)
  have h4 : ((U.filter (· ∉ S)).card : ℤ) ≤ T.card := by exact_mod_cast h1
  linarith

end BridgePlan.HalfB.Groups
