import P.Bridge.Cited.G41Blocks

/-!
# Case 1 of the e-transform step (arXiv:0710.1041v1, pp. 34–36): first steps

* `eAB_sub`: `A(e) + B(e) ⊆ e + (A + B)`, and `|A(e)| + |B(e)| = |A| + |B|`;
* `case1_step1`: if `A(e) + B(e)` is `H`-periodic and `(A, B)` is non-extendible, then `B(e)` is
  `H`-periodic (an `H`-hole `x` of `B(e)` could be added to `A` or `x − e` to `B` without changing `A + B`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41.Cs1

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem mem_vadd' {e x : G} {B : Finset G} : x ∈ e +ᵥ B ↔ x - e ∈ B := by
  rw [mem_vadd_finset]
  constructor
  · rintro ⟨b, hb, rfl⟩; simpa using hb
  · intro h; exact ⟨x - e, h, by simp⟩

theorem eAB_sub (e : G) (A B : Finset G) : eA e A B + eB e A B ⊆ e +ᵥ (A + B) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
  rw [eB, mem_inter, mem_vadd'] at hy
  rw [mem_vadd']
  rcases mem_union.1 hx with hx | hx
  · rw [mem_vadd'] at hx
    rw [show x + y - e = y + (x - e) by abel]; exact add_mem_add hy.2 hx
  · rw [show x + y - e = x + (y - e) by abel]; exact add_mem_add hx hy.1

theorem eAB_card (e : G) (A B : Finset G) : (eA e A B).card + (eB e A B).card = A.card + B.card := by
  rw [eA, eB, card_union_add_card_inter, card_vadd_finset, add_comm]

/-- **Case 1, first step**: `B(e)` is periodic under the period of `A(e) + B(e)`. -/
theorem case1_step1 {A B : Finset G} {e : G} {H : AddSubgroup G} (hnA : NonExt A B)
    (hnB : NonExt B A) (hper : ∀ t ∈ eA e A B + eB e A B, ∀ h ∈ H, t + h ∈ eA e A B + eB e A B) :
    ∀ y ∈ eB e A B, ∀ h ∈ H, y + h ∈ eB e A B := by
  intro y hy h hh
  by_contra hx
  set x := y + h with hxdef
  -- `A(e) + x ⊆ e + (A + B)`
  have hsum : ∀ z ∈ eA e A B, z + x ∈ e +ᵥ (A + B) := by
    intro z hz
    have := hper (z + y) (add_mem_add hz hy) h hh
    rw [show z + y + h = z + x by rw [hxdef]; abel] at this
    exact eAB_sub e A B this
  rw [eB, mem_inter, not_and_or] at hx
  rcases hx with hx | hx
  · -- `x − e ∉ B`: add it to `B`
    rw [mem_vadd'] at hx
    obtain ⟨a, ha, hab⟩ := hnB (x - e) hx
    apply hab
    have := hsum a (mem_union_right _ ha)
    rw [mem_vadd'] at this
    rwa [show a + x - e = x - e + a by abel, add_comm A B] at this
  · -- `x ∉ A`: add it to `A`
    obtain ⟨b, hb, hxb⟩ := hnA x hx
    apply hxb
    have := hsum (e + b) (mem_union_left _ (mem_vadd'.2 (by simpa using hb)))
    rw [mem_vadd'] at this
    rwa [show e + b + x - e = x + b by abel] at this

end BridgePlan.Cited.G41.Cs1
