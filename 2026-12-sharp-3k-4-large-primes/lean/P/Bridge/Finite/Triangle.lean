import P.Bridge.Finite.Runs

/-!
# 2.3f Triangle closure (LARGEPRIMES l.192–205)

If a finite `D ⊆ ℤ` is closed under "two vertices of `x + {0, u, v}` in `D` force the third"
(`0 < u < v`), then `2|D| ≤ k(k+1)` with `k` the number of `u`-runs.

Proof (the layer argument of LARGEPRIMES l.196–203, as in the source's `HoleCut.triangle_bound`): the
layer `D' = {x ∈ D : x + u ∈ D}` is closed again and has strictly fewer run ends: the ends of `D'`
shifted by `u`, together with `max D' + v`, are distinct ends of `D`. Then
`|D| = |D'| + ends(D)` and induction give the bound.
-/

open Finset

namespace BridgePlan.Finite

/-- Closure under "two vertices of `x + {0, u, v}` force the third". -/
structure TriClosed (D : Finset ℤ) (u v : ℤ) : Prop where
  left : ∀ x, x ∈ D → x + u ∈ D → x + v ∈ D
  right : ∀ x, x ∈ D → x + v ∈ D → x + u ∈ D
  base : ∀ x, x + u ∈ D → x + v ∈ D → x ∈ D

theorem triClosed_of (D : Finset ℤ) (u v : ℤ)
    (hcl : ∀ x : ℤ, ((x ∈ D ∧ x + u ∈ D) ∨ (x ∈ D ∧ x + v ∈ D) ∨ (x + u ∈ D ∧ x + v ∈ D)) →
      x ∈ D ∧ x + u ∈ D ∧ x + v ∈ D) : TriClosed D u v :=
  ⟨fun x h1 h2 => (hcl x (.inl ⟨h1, h2⟩)).2.2, fun x h1 h2 => (hcl x (.inr (.inl ⟨h1, h2⟩))).2.1,
    fun x h1 h2 => (hcl x (.inr (.inr ⟨h1, h2⟩))).1⟩

theorem TriClosed.next {D : Finset ℤ} {u v : ℤ} (c : TriClosed D u v) :
    TriClosed (zpairs D u) u v := by
  constructor
  · intro x hx hd
    simp only [zpairs, mem_filter] at hx hd ⊢
    refine ⟨c.left _ hx.1 hx.2, ?_⟩
    rw [show x + v + u = x + u + v by ring]
    exact c.left _ hx.2 hd.2
  · intro x hx he
    simp only [zpairs, mem_filter] at hx he ⊢
    refine ⟨hx.2, c.right _ hx.2 ?_⟩
    rw [show x + u + v = x + v + u by ring]
    exact he.2
  · intro x hd he
    simp only [zpairs, mem_filter] at hd he ⊢
    exact ⟨c.base _ hd.1 he.1, hd.1⟩

/-- The layer has strictly fewer run ends. -/
theorem zends_next_lt {D : Finset ℤ} {u v : ℤ} (c : TriClosed D u v) (hu : 0 < u) (huv : u < v)
    (hne : (zpairs D u).Nonempty) : zends (zpairs D u) u + 1 ≤ zends D u := by
  classical
  set B := zpairs D u with hB
  set y := B.max' hne
  have hyB : y ∈ B := max'_mem _ _
  have hymax : ∀ z ∈ B, z ≤ y := fun z hz => le_max' _ _ hz
  have hy : y ∈ D ∧ y + u ∈ D := by simpa [hB, zpairs] using hyB
  let E := (B.filter (fun x => x + u ∉ B)).image (· + u)
  have hsub : insert (y + v) E ⊆ D.filter (fun x => x + u ∉ D) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · have hyv := c.left _ hy.1 hy.2
      refine mem_filter.mpr ⟨hyv, fun h => ?_⟩
      have : y + v ∈ B := by simp [hB, zpairs, hyv, h]
      have := hymax _ this
      linarith
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      simp only [mem_filter, hB, zpairs] at ht
      exact mem_filter.mpr ⟨ht.1.2, fun h => ht.2 ⟨ht.1.2, h⟩⟩
  have hnot : y + v ∉ E := by
    intro h
    obtain ⟨t, ht, he⟩ := mem_image.mp h
    have := hymax t (mem_filter.mp ht).1
    linarith
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_image_of_injective _ (add_left_injective u)] at hcard
  unfold zends
  exact hcard

theorem two_card_le (u v : ℤ) (hu : 0 < u) (huv : u < v) :
    ∀ (k : ℕ) (D : Finset ℤ), TriClosed D u v → zends D u ≤ k → 2 * D.card ≤ k * (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro D c hk
    have hs := card_zpairs_add_zends D u
    by_cases h : (zpairs D u).Nonempty
    · have := zends_next_lt c hu huv h; omega
    · rw [not_nonempty_iff_eq_empty.mp h] at hs; simp at hs; omega
  | succ k ih =>
    intro D c hk
    have hs := card_zpairs_add_zends D u
    by_cases h : (zpairs D u).Nonempty
    · have step := zends_next_lt c hu huv h
      have b := ih _ c.next (by omega)
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp h] at hs; simp at hs; nlinarith

/-- **2.3f** (`triangle_closure_proof`). -/
theorem triangle_closure_proof (D : Finset ℤ) (u v : ℤ) (hu : 0 < u) (huv : u < v)
    (hcl : ∀ x : ℤ, ((x ∈ D ∧ x + u ∈ D) ∨ (x ∈ D ∧ x + v ∈ D) ∨ (x + u ∈ D ∧ x + v ∈ D)) →
      x ∈ D ∧ x + u ∈ D ∧ x + v ∈ D) :
    2 * D.card ≤ BridgePlan.zruns D u * (BridgePlan.zruns D u + 1) :=
  two_card_le u v hu huv _ D (triClosed_of D u v hcl) (by rw [zruns_eq_zends])

end BridgePlan.Finite
