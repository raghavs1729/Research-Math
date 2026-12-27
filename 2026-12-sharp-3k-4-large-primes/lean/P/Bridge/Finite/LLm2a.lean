import P.Bridge.Finite.LNo42a
import P.Bridge.Finite.LKneser
import P.Bridge.Finite.LCase3

/-!
# Lemma L, no neighbour, the case `l = m − 2` (w4b l.1228–1236): setup

Data `M2`: the data of Lemma L with `1, m − 1 ∉ B`, `l = m − 2`, not few runs. With `n = m − 3`:
`1, 2m − 3 ∈ T`, so `1, n ∈ A`; `|A mod n| = a − 2`, `|B mod n| = b − ε` with `ε` the number of the
collisions `0 ≡ n`, `3 ≡ m` in `B`; the pairs from `B ∪ (B + 1)` give `|S| + b + ρ₁(B) ≤ |T|`,
`ρ₁(B) ≥ 4`; `ε ≥ 1`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Reduction of a set inside `[0, 2n)` modulo `n` loses exactly its collisions. -/
theorem card_resid_split (X : Finset ℤ) (n : ℤ) (hn : 0 < n) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < 2 * n) :
    (X.card : ℤ) = (resid X n).card + (X.filter (fun x => x < n ∧ x + n ∈ X)).card := by
  set X1 := X.filter (· < n)
  set X2 := (X.filter (fun x => n ≤ x)).image (· - n)
  have hsplit : X.card = X1.card + (X.filter (fun x => n ≤ x)).card := by
    rw [← card_filter_add_card_filter_not (s := X) (p := (· < n))]
    congr 2; ext x; simp
  have hX2 : X2.card = (X.filter (fun x => n ≤ x)).card :=
    card_image_of_injective _ (fun x y e => by simpa using e)
  have hres : resid X n = X1 ∪ X2 := by
    ext s; simp only [resid, mem_image, mem_union, mem_filter, X1, X2]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := hX x hx
      by_cases hxn : x < n
      · left; rw [Int.emod_eq_of_lt this.1 hxn]; exact ⟨hx, hxn⟩
      · right; refine ⟨x, ⟨hx, by omega⟩, ?_⟩
        rw [show x % n = ((x - n) + n * 1) % n by ring_nf, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]
    · rintro (⟨hx, hxn⟩ | ⟨x, ⟨hx, hxn⟩, rfl⟩)
      · exact ⟨s, hx, Int.emod_eq_of_lt (hX s hx).1 hxn⟩
      · have := hX x hx
        exact ⟨x, hx, by rw [show x = (x - n) + n * 1 by ring, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]; ring⟩
  have hint : X1 ∩ X2 = X.filter (fun x => x < n ∧ x + n ∈ X) := by
    ext s; simp only [mem_inter, mem_filter, mem_image, X1, X2]
    constructor
    · rintro ⟨⟨hs, hsn⟩, x, ⟨hx, -⟩, rfl⟩
      exact ⟨hs, hsn, by rwa [show x - n + n = x by ring]⟩
    · rintro ⟨hs, hsn, hsn'⟩
      have := hX s hs
      exact ⟨⟨hs, hsn⟩, s + n, ⟨hsn', by omega⟩, by ring⟩
  have := card_union_add_card_inter X1 X2
  rw [← hres, hint, hX2] at this
  push_cast [hsplit]; omega

/-- The data of the case `l = m − 2`. -/
structure M2 (l m a b p : ℤ) (A B : Finset ℤ) : Prop where
  ld : LD l m a b p A B
  h1B : (1 : ℤ) ∉ B
  hm1B : m - 1 ∉ B
  hl : l = m - 2
  hnf : ¬ FewRuns A B m

namespace M2

variable {l m a b p : ℤ} {A B : Finset ℤ} (h : M2 l m a b p A B)
include h

theorem basics : 13 ≤ a ∧ a ≤ b ∧ m = a + b ∧ l = m - 2 ∧ 26 ≤ m := by
  have := h.ld.m_ge; exact ⟨h.ld.ha, h.ld.hab, h.ld.hm, h.hl, this⟩

theorem hAb : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m - 2 := fun x hx => by have := h.ld.hA x hx; have := h.hl; omega

theorem hBb : ∀ y ∈ B, 0 ≤ y ∧ y ≤ m := fun y hy => h.ld.hB y hy

/-- `1, 2m − 3 ∈ T`. -/
theorem one_mem : (1 : ℤ) ∈ A + B ∧ 2 * m - 3 ∈ A + B := by
  have hw := h.ld.window
  have hp := h.ld.hp; have hlm := h.hl
  have hsub : (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) ⊆ {0, 1} := by
    intro s hs
    simp only [mem_filter, mem_insert, mem_singleton] at hs ⊢
    rcases hs.1 with e | e | e
    · left; exact e
    · right; exact e
    · exfalso; subst e
      have := h.ld.T_bd hs.2.2; omega
  have heq := eq_of_subset_of_card_le hsub (by rw [hw]; exact card_le_two)
  have h1 : (1 : ℤ) ∈ (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) := by
    rw [heq]; simp
  have h0 : (0 : ℤ) ∈ (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) := by
    rw [heq]; simp
  simp only [mem_filter] at h1 h0
  exact ⟨h1.2.1, by rw [show 2 * m - 3 = 0 + p by omega]; exact h0.2.2⟩

theorem A1 : (1 : ℤ) ∈ A := by
  obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 h.one_mem.1
  have := h.hAb x hx; have := h.hBb y hy
  rcases (show (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) by omega) with ⟨-, e2⟩ | ⟨e1, -⟩
  · exact absurd (e2 ▸ hy) h.h1B
  · rwa [← e1]

theorem An : m - 3 ∈ A := by
  obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 h.one_mem.2
  have := h.hAb x hx; have := h.hBb y hy
  rcases (show (x = m - 3 ∧ y = m) ∨ (x = m - 2 ∧ y = m - 1) by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
  · rwa [← e1]
  · exact absurd (e2 ▸ hy) h.hm1B

theorem cardA : ((resid A (m - 3)).card : ℤ) = a - 2 := by
  have hl := h.hl; have hm := h.basics
  have hs := card_resid_split A (m - 3) (by omega) (fun x hx => by have := h.hAb x hx; omega)
  have e : A.filter (fun x => x < m - 3 ∧ x + (m - 3) ∈ A) = {0, 1} := by
    ext x; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, -, hx'⟩
      have := h.hAb _ hx'; have := h.hAb x hx; omega
    · rintro (rfl | rfl)
      · exact ⟨h.ld.h0A, by omega, by simpa using h.An⟩
      · exact ⟨h.A1, by omega, by rw [show (1 : ℤ) + (m - 3) = l by omega]; exact h.ld.hlA⟩
  rw [e, card_pair (by norm_num)] at hs
  have := h.ld.hcA; push_cast at hs; omega

/-- The collisions of `B` modulo `n`. -/
theorem collB : B.filter (fun y => y < m - 3 ∧ y + (m - 3) ∈ B) =
    ({0, 3} : Finset ℤ).filter (fun y => y ∈ B ∧ y + (m - 3) ∈ B) := by
  have hm := h.basics
  ext y; simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hy, hyn, hy'⟩
    have := h.hBb _ hy'; have := h.hBb y hy
    refine ⟨?_, hy, hy'⟩
    rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 by omega) with e | e | e | e
    · left; exact e
    · exact absurd (e ▸ hy) h.h1B
    · exact absurd (by rw [show m - 1 = y + (m - 3) by omega]; exact hy') h.hm1B
    · right; exact e
  · rintro ⟨e, hy, hy'⟩
    exact ⟨hy, by omega, hy'⟩

theorem cardB : ((resid B (m - 3)).card : ℤ) =
    b - ((({0, 3} : Finset ℤ)).filter (fun y => y ∈ B ∧ y + (m - 3) ∈ B)).card := by
  have hm := h.basics
  have hs := card_resid_split B (m - 3) (by omega) (fun x hx => by have := h.hBb x hx; omega)
  rw [h.collB] at hs
  have := h.ld.hcB; omega

theorem hT : ((A + B).card : ℤ) = 2 * a + b - 1 := by
  rw [h.ld.hT, h.ld.hm]; ring

/-- Few runs fail at `d = 1`. -/
theorem rho : 4 ≤ zruns B 1 ∧ 4 ≤ zruns A 1 := by
  constructor <;> by_contra hc <;> exact h.hnf ⟨1, le_rfl, by have := h.basics; omega,
    by first | (right; omega) | (left; omega)⟩

/-- The pairs `(y, y + n)`, `(y + 1, y + 1 + n)`. -/
theorem loss : ((resid (A + B) (m - 3)).card : ℤ) + b + zruns B 1 ≤ (A + B).card := by
  have hm := h.basics; have hl := h.hl
  have hF := shift_loss (A + B) (B ∪ B.image (· + 1)) (m - 3) (by omega)
    (union_subset (fun z hz => by simpa using h.ld.mem_T h.ld.h0A hz) (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; rw [show y + 1 = 1 + y by ring]
      exact h.ld.mem_T h.A1 hy))
    (fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · rw [show z + (m - 3) = (m - 3) + z by ring]; exact h.ld.mem_T h.An hz
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        rw [show y + 1 + (m - 3) = l + y by omega]; exact h.ld.mem_T h.ld.hlA hy)
  rw [card_union_shift] at hF
  have := h.ld.hcB; push_cast at hF; omega

theorem S_le : ((resid (A + B) (m - 3)).card : ℤ) ≤ 2 * a - 5 := by
  have := h.loss; have := h.hT; have := h.rho.1; omega

/-- `ε ≥ 1`. -/
theorem eps_pos : 1 ≤ ((({0, 3} : Finset ℤ)).filter (fun y => y ∈ B ∧ y + (m - 3) ∈ B)).card := by
  have hm := h.basics
  by_contra hc
  have hc0 : ((({0, 3} : Finset ℤ)).filter (fun y => y ∈ B ∧ y + (m - 3) ∈ B)).card = 0 := by omega
  have hB := h.cardB; rw [hc0] at hB
  have hA := h.cardA
  have hfull := full_sum (resid A (m - 3)) (resid B (m - 3)) (m - 3) (by omega)
    (fun x hx => resid_bd (by omega) hx) (fun x hx => resid_bd (by omega) hx) (by push_cast at hB; omega)
  rw [resid_add] at hfull
  have hsub : Ico 0 (m - 3) ⊆ resid (A + B) (m - 3) := fun t ht => by
    obtain ⟨h0, h1⟩ := mem_Ico.1 ht; exact hfull t h0 h1
  have := card_le_card hsub
  rw [Int.card_Ico] at this
  have := h.S_le
  omega

end M2

end BridgePlan.Finite
