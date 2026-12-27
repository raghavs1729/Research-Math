/-
Integer 3k-4 theorem: a set all of whose elements are divisible by `d`, added to a set meeting two
residue classes modulo `d`, has a large sumset (Steinig's exposition of Freiman, Proposition 2.2).
-/
import LowDensity.Int.Defs

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

/-- If `0 ∈ X ⊆ dℤ ∩ [0, ∞)`, `0 ∈ Y` and some element of `Y` is not divisible by `d`, then
`|X + Y| ≥ |Y| + 2|X| - 2`.
Proof: let `u` be the largest element of `Y` divisible by `d` and `v` the largest one not divisible
by `d`.  Then `Y`, `u + (X \ {0})` and `v + (X \ {0})` are pairwise disjoint subsets of `X + Y`. -/
theorem card_add_ge_of_dvd {X Y : Finset ℤ} {d : ℤ} (hX0 : 0 ∈ X) (hXnn : ∀ x ∈ X, 0 ≤ x)
    (hXd : ∀ x ∈ X, d ∣ x) (hY0 : 0 ∈ Y) (hYd : ∃ y ∈ Y, ¬ d ∣ y) :
    (#Y : ℤ) + 2 * #X - 2 ≤ #(X + Y) := by
  classical
  obtain ⟨y₀, hy₀, hy₀d⟩ := hYd
  have hYdne : (Y.filter (fun y => d ∣ y)).Nonempty := ⟨0, by simp [hY0]⟩
  have hYnne : (Y.filter (fun y => ¬ d ∣ y)).Nonempty := ⟨y₀, by simp [hy₀, hy₀d]⟩
  -- `u`: largest multiple of `d` in `Y`;  `v`: largest non-multiple of `d` in `Y`
  obtain ⟨u, hu, humax⟩ : ∃ u ∈ Y.filter (fun y => d ∣ y), ∀ y ∈ Y.filter (fun y => d ∣ y), y ≤ u :=
    ⟨_, max'_mem _ hYdne, fun y hy => le_max' _ y hy⟩
  obtain ⟨v, hv, hvmax⟩ :
      ∃ v ∈ Y.filter (fun y => ¬ d ∣ y), ∀ y ∈ Y.filter (fun y => ¬ d ∣ y), y ≤ v :=
    ⟨_, max'_mem _ hYnne, fun y hy => le_max' _ y hy⟩
  obtain ⟨huY, hud⟩ := mem_filter.mp hu
  obtain ⟨hvY, hvd⟩ := mem_filter.mp hv
  have hpos : ∀ x ∈ X.erase 0, 0 < x := fun x hx =>
    lt_of_le_of_ne (hXnn x (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm
  have hdvd : ∀ x ∈ X.erase 0, d ∣ x := fun x hx => hXd x (mem_of_mem_erase hx)
  set U := (X.erase 0).image (fun x => x + u) with hU
  set V := (X.erase 0).image (fun x => x + v) with hV
  have hYs : Y ⊆ X + Y := fun y hy => by simpa using add_mem_add hX0 hy
  have hUs : U ⊆ X + Y := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact add_mem_add (mem_of_mem_erase hx) huY
  have hVs : V ⊆ X + Y := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact add_mem_add (mem_of_mem_erase hx) hvY
  -- `x + u` is a multiple of `d` exceeding `u`, so it is not in `Y`
  have hYU : Disjoint Y U := by
    rw [disjoint_left]
    intro z hzY hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have h1 := humax (x + u) (mem_filter.mpr ⟨hzY, dvd_add (hdvd x hx) hud⟩)
    have h2 := hpos x hx
    omega
  -- `x + v` is a non-multiple of `d` exceeding `v`, so it is not in `Y`
  have hYV : Disjoint Y V := by
    rw [disjoint_left]
    intro z hzY hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have h1 := hvmax (x + v)
      (mem_filter.mpr ⟨hzY, fun hdv => hvd ((dvd_add_right (hdvd x hx)).mp hdv)⟩)
    have h2 := hpos x hx
    omega
  have hUV : Disjoint U V := by
    rw [disjoint_left]
    intro z hzU hzV
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hzU
    obtain ⟨x', hx', hxx⟩ := mem_image.mp hzV
    have h1 : d ∣ x' + v := hxx ▸ dvd_add (hdvd x hx) hud
    exact hvd ((dvd_add_right (hdvd x' hx')).mp h1)
  have hcU : #U = #X - 1 := by
    rw [hU, card_image_of_injective _ (add_left_injective u), card_erase_of_mem hX0]
  have hcV : #V = #X - 1 := by
    rw [hV, card_image_of_injective _ (add_left_injective v), card_erase_of_mem hX0]
  have hXpos : 0 < #X := card_pos.mpr ⟨0, hX0⟩
  have hsub : Y ∪ (U ∪ V) ⊆ X + Y := union_subset hYs (union_subset hUs hVs)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hYU, hYV⟩),
    card_union_of_disjoint hUV, hcU, hcV] at hcard
  omega

end LowDensityLib.Int

#print axioms LowDensityLib.Int.card_add_ge_of_dvd
