import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Leaf (a): the floor inequality on triples of arcs

QUARTER.md l.29–35 (and PROOF.md §2, l.172–174): three lifted arcs `[bᵢ, eᵢ]`
of positive length whose open intervals have no integer in their triple sum satisfy
`K ≤ b₁+b₂+b₃ < e₁+e₂+e₃ ≤ K+1` with `K = ⌊b₁+b₂+b₃⌋`.
-/

open Set

/-- An integer strictly between the sum of starts and the sum of ends is a sum of three
points of the open intervals. -/
lemma exists_mem_Ioo_sum_eq (b₁ e₁ b₂ e₂ b₃ e₃ y : ℝ) (h₁ : b₁ < e₁) (h₂ : b₂ < e₂)
    (h₃ : b₃ < e₃) (hy₁ : b₁ + b₂ + b₃ < y) (hy₂ : y < e₁ + e₂ + e₃) :
    ∃ x₁ ∈ Ioo b₁ e₁, ∃ x₂ ∈ Ioo b₂ e₂, ∃ x₃ ∈ Ioo b₃ e₃, x₁ + x₂ + x₃ = y := by
  set s := b₁ + b₂ + b₃
  set e := e₁ + e₂ + e₃
  have hse : 0 < e - s := by linarith
  set l := (y - s) / (e - s) with hl
  have hl0 : 0 < l := div_pos (by linarith) hse
  have hl1 : l < 1 := (div_lt_one hse).2 (by linarith)
  refine ⟨b₁ + l * (e₁ - b₁), ⟨?_, ?_⟩, b₂ + l * (e₂ - b₂), ⟨?_, ?_⟩,
    b₃ + l * (e₃ - b₃), ⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · have : l * (e - s) = y - s := by rw [hl]; field_simp
    linarith

/-- **Leaf (a).** -/
theorem triple_floor_bounds (b₁ e₁ b₂ e₂ b₃ e₃ : ℝ) (h₁ : b₁ < e₁) (h₂ : b₂ < e₂)
    (h₃ : b₃ < e₃)
    (hav : ∀ x₁ ∈ Ioo b₁ e₁, ∀ x₂ ∈ Ioo b₂ e₂, ∀ x₃ ∈ Ioo b₃ e₃, ∀ n : ℤ,
      x₁ + x₂ + x₃ ≠ n) :
    ((⌊b₁ + b₂ + b₃⌋ : ℤ) : ℝ) ≤ b₁ + b₂ + b₃ ∧ b₁ + b₂ + b₃ < e₁ + e₂ + e₃ ∧
      e₁ + e₂ + e₃ ≤ ⌊b₁ + b₂ + b₃⌋ + 1 := by
  refine ⟨Int.floor_le _, by linarith, ?_⟩
  by_contra hcon'
  have hcon := not_le.mp hcon'
  set K := ⌊b₁ + b₂ + b₃⌋
  have hK : b₁ + b₂ + b₃ < (K : ℝ) + 1 := Int.lt_floor_add_one _
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hsum⟩ :=
    exists_mem_Ioo_sum_eq b₁ e₁ b₂ e₂ b₃ e₃ ((K : ℝ) + 1) h₁ h₂ h₃ hK hcon
  exact hav x₁ hx₁ x₂ hx₂ x₃ hx₃ (K + 1) (by push_cast; exact hsum)

/-- The integer `K` is the unique integer with the two-sided bound; in particular any
integer `k` with `k ≤ Σb` and `Σe ≤ k+1` equals `⌊Σb⌋` (used to identify `K_{ijk}` of
trios.md l.42–46 with the floor of PROOF.md §2). -/
theorem triple_floor_unique (s e : ℝ) (k : ℤ) (hse : s < e) (hk₁ : (k : ℝ) ≤ s)
    (hk₂ : e ≤ k + 1) : k = ⌊s⌋ := by
  symm
  rw [Int.floor_eq_iff]
  exact ⟨hk₁, by linarith⟩
