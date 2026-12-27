/-
The integer 3k-4 theorem for two distinct summands, with the refinement for translates and the long
progression inside the sumset.
-/
import LowDensity.IntThreeKFour
import LowDensity.Int.Normalized
import LowDensity.Int.Scale

open Finset
open scoped Pointwise

namespace LowDensityLib

/-- **The integer 3k-4 theorem.** -/
theorem intThreeKFour : IntThreeKFour := by
  classical
  intro A B hA hB hcard r hr hδ
  have hcd : #A + #B - 1 ≤ #(A + B) := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hB
  have hApos : 0 < #A := hA.card_pos
  have hBpos : 0 < #B := hB.card_pos
  have hr0 : -1 ≤ r := by
    have h1 : ((#A + #B - 1 : ℕ) : ℤ) ≤ #(A + B) := by exact_mod_cast hcd
    rw [Nat.cast_sub (by omega)] at h1
    push_cast at h1
    linarith
  have hδ0 : r ≤ (#B : ℤ) - 3 := by
    split_ifs at hδ <;> linarith
  have hB2 : 2 ≤ #B := by
    have : (2 : ℤ) ≤ #B := by linarith
    exact_mod_cast this
  obtain ⟨g, a₀, b₀, A', B', hg, rfl, rfl, hA0, hAnn, hB0, hBnn, hcop⟩ :=
    Int.exists_normalization A B hB (by omega)
  rw [Int.image_affine_add] at hr
  simp only [Int.card_image_affine g _ hg] at hr hcard hδ hδ0 hApos hBpos hB2 ⊢
  have hr2 : A' = B' → r ≤ (#B' : ℤ) - 4 := by
    intro hAB
    subst hAB
    have hex : ∃ t : ℤ, A'.image (fun x => a₀ + x * g) =
        (A'.image (fun x => b₀ + x * g)).image (fun x => x + t) := by
      refine ⟨a₀ - b₀, ?_⟩
      rw [Finset.image_image]
      refine Finset.image_congr fun x _ => ?_
      simp only [Function.comp]
      ring
    rw [ite_eq_left hex] at hδ
    linarith
  obtain ⟨hAle, hBle, c₀, hc₀⟩ :=
    Int.normalized_main A' B' hA0 hAnn hB0 hBnn hcop hcard hr hδ0 hr2
  refine ⟨g, a₀, b₀, a₀ + b₀ + c₀ * g, (#A' + r + 1).toNat, (#B' + r + 1).toNat,
    #A' + #B' - 1, hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (by linarith)]
  · rw [Int.toNat_of_nonneg (by linarith)]
  · rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    refine Finset.mem_image.2 ⟨x.toNat, Finset.mem_range.2 ?_, ?_⟩
    · have h1 := hAle x hx
      have h2 := hAnn x hx
      omega
    · rw [Int.toNat_of_nonneg (hAnn x hx)]
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    refine Finset.mem_image.2 ⟨x.toNat, Finset.mem_range.2 ?_, ?_⟩
    · have h1 := hBle x hx
      have h2 := hBnn x hx
      omega
    · rw [Int.toNat_of_nonneg (hBnn x hx)]
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    rw [Int.image_affine_add]
    refine Finset.mem_image.2 ⟨c₀ + i, hc₀ (Finset.mem_Icc.2 ⟨by omega, ?_⟩), by ring⟩
    have := Finset.mem_range.1 hi
    omega

end LowDensityLib
