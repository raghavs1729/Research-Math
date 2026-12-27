/-
Integer 3k-4 theorem for normalised pairs.
-/
import LowDensity.Int.Core
import LowDensity.Int.Interval
import LowDensity.Int.GcdBound

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

variable {A B : Finset ℤ} {ℓ m : ℤ}

/-- **Normalised pair, longer set first.**  No assumption comparing `|A|` and `|B|`. -/
theorem normal_main (h : Normal A B ℓ m) (hA : Primitive A) {r : ℤ}
    (hr : (#(A + B) : ℤ) = #A + #B + r) (hr1 : r ≤ (#B : ℤ) - 3)
    (hr2 : A ⊆ B → r ≤ (#B : ℤ) - 4) :
    ℓ ≤ #A + r ∧ m ≤ #B + r ∧ ∃ c₀ : ℤ, Icc c₀ (c₀ + #A + #B - 2) ⊆ A + B := by
  obtain ⟨hc1, hc2⟩ := core h hA
  have hl : ℓ + #B ≤ #(A + B) := by
    by_cases hsub : A ⊆ B
    · have := hr2 hsub
      rcases hc1 with h1 | h1
      · exact h1
      · linarith
    · rcases hc2 hsub with h1 | h1
      · exact h1
      · linarith
  have hd : ℓ + 1 - #A ≤ (#B : ℤ) - 2 := by linarith
  have hs : (#(A + B) : ℤ) ≤ #A + 2 * #B - 3 := by linarith
  have hs' : A ⊆ B → (#(A + B) : ℤ) ≤ #A + 2 * #B - 4 := fun hsub => by
    have := hr2 hsub
    linarith
  have hm := card_add_ge_card_add_top h hd
  exact ⟨by linarith, by linarith, exists_Icc_subset_add h hd hs hs'⟩

/-- **Normalised pair, larger set first.**  Both sets have minimum `0`, their union has gcd `1`,
`|A| ≥ |B|`, and `|A + B| = |A| + |B| + r ≤ |A| + 2|B| - 3 - [A = B]`. -/
theorem normalized_main (A B : Finset ℤ) (hA0 : 0 ∈ A) (hAnn : ∀ a ∈ A, 0 ≤ a) (hB0 : 0 ∈ B)
    (hBnn : ∀ b ∈ B, 0 ≤ b)
    (hg : ∀ d : ℤ, (∀ a ∈ A, d ∣ a) → (∀ b ∈ B, d ∣ b) → IsUnit d)
    (hcard : #B ≤ #A) {r : ℤ} (hr : (#(A + B) : ℤ) = #A + #B + r) (hr1 : r ≤ (#B : ℤ) - 3)
    (hr2 : A = B → r ≤ (#B : ℤ) - 4) :
    (∀ a ∈ A, a ≤ #A + r) ∧ (∀ b ∈ B, b ≤ #B + r) ∧
      ∃ c₀ : ℤ, Icc c₀ (c₀ + #A + #B - 2) ⊆ A + B := by
  classical
  have hAne : A.Nonempty := ⟨0, hA0⟩
  have hBne : B.Nonempty := ⟨0, hB0⟩
  have hcard' : (#B : ℤ) ≤ #A := by exact_mod_cast hcard
  have hPA : Primitive A := by
    intro d hd
    by_contra hu
    have hex : ∃ b ∈ B, ¬ d ∣ b := by
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      exact hu (hg d hd hno)
    have := card_add_ge_of_dvd hA0 hAnn hd hB0 hex
    linarith
  have hPB : Primitive B := by
    intro d hd
    by_contra hu
    have hex : ∃ a ∈ A, ¬ d ∣ a := by
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      exact hu (hg d hno hd)
    have := card_add_ge_of_dvd hB0 hBnn hd hA0 hex
    rw [add_comm B A] at this
    linarith
  by_cases hml : B.max' hBne ≤ A.max' hAne
  · have hN : Normal A B (A.max' hAne) (B.max' hBne) :=
      ⟨hA0, A.max'_mem hAne, fun a ha => Finset.mem_Icc.2 ⟨hAnn a ha, A.le_max' a ha⟩,
        hB0, B.max'_mem hBne, fun b hb => Finset.mem_Icc.2 ⟨hBnn b hb, B.le_max' b hb⟩, hml⟩
    have hr2' : A ⊆ B → r ≤ (#B : ℤ) - 4 := fun hsub =>
      hr2 (Finset.eq_of_subset_of_card_le hsub hcard)
    obtain ⟨h1, h2, h3⟩ := normal_main hN hPA hr hr1 hr2'
    exact ⟨fun a ha => (A.le_max' a ha).trans h1, fun b hb => (B.le_max' b hb).trans h2, h3⟩
  · have hlt : A.max' hAne < B.max' hBne := lt_of_not_ge hml
    have hN : Normal B A (B.max' hBne) (A.max' hAne) :=
      ⟨hB0, B.max'_mem hBne, fun b hb => Finset.mem_Icc.2 ⟨hBnn b hb, B.le_max' b hb⟩,
        hA0, A.max'_mem hAne, fun a ha => Finset.mem_Icc.2 ⟨hAnn a ha, A.le_max' a ha⟩, hlt.le⟩
    have hr' : (#(B + A) : ℤ) = #B + #A + r := by
      rw [add_comm B A]
      linarith
    have hr2' : B ⊆ A → r ≤ (#A : ℤ) - 4 := fun hsub =>
      absurd (A.le_max' _ (hsub (B.max'_mem hBne))) (not_le.2 hlt)
    obtain ⟨h1, h2, c₀, h3⟩ := normal_main hN hPB hr' (by linarith) hr2'
    refine ⟨fun a ha => (A.le_max' a ha).trans h2, fun b hb => (B.le_max' b hb).trans h1, c₀, ?_⟩
    rw [add_comm A B]
    have he : c₀ + (#A : ℤ) + #B - 2 = c₀ + #B + #A - 2 := by ring
    rw [he]
    exact h3

end LowDensityLib.Int
