/-
Integer 3k-4 theorem: translating and rescaling a pair of finite sets of integers to a pair with
minimum `0` and coprime union.
-/
import LowDensity.Int.Defs

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

/-- Any two finite nonempty sets of integers, the first with at least two elements, are images
under `x ↦ a₀ + x * g`, `x ↦ b₀ + x * g` (`g > 0`) of sets `A'`, `B'` of non-negative integers
containing `0` with no common divisor.
Proof: `a₀ = min A`, `b₀ = min B`, `g = gcd` of all `a - a₀`, `b - b₀`; `g ≠ 0` as `|A| ≥ 2`. -/
theorem exists_normalization (A B : Finset ℤ) (hB : B.Nonempty) (hA : 2 ≤ #A) :
    ∃ (g a₀ b₀ : ℤ) (A' B' : Finset ℤ), 0 < g ∧
      A = A'.image (fun x => a₀ + x * g) ∧ B = B'.image (fun x => b₀ + x * g) ∧
      0 ∈ A' ∧ (∀ a ∈ A', 0 ≤ a) ∧ 0 ∈ B' ∧ (∀ b ∈ B', 0 ≤ b) ∧
      (∀ d : ℤ, (∀ a ∈ A', d ∣ a) → (∀ b ∈ B', d ∣ b) → IsUnit d) := by
  classical
  have hAne : A.Nonempty := card_pos.mp (by omega)
  set a₀ := A.min' hAne with ha₀
  set b₀ := B.min' hB with hb₀
  -- the translated sets and their greatest common divisor
  set S : Finset ℤ := A.image (fun a => a - a₀) ∪ B.image (fun b => b - b₀) with hS
  set g : ℤ := S.gcd id with hg
  have hgA : ∀ a ∈ A, g ∣ a - a₀ := fun a ha =>
    Finset.gcd_dvd (f := id) (mem_union_left _ (mem_image_of_mem _ ha))
  have hgB : ∀ b ∈ B, g ∣ b - b₀ := fun b hb =>
    Finset.gcd_dvd (f := id) (mem_union_right _ (mem_image_of_mem _ hb))
  have hg0 : g ≠ 0 := by
    intro h0
    obtain ⟨a, ha, hne⟩ := exists_mem_ne (show 1 < #A by omega) a₀
    have := (Finset.gcd_eq_zero_iff.mp h0) (a - a₀) (mem_union_left _ (mem_image_of_mem _ ha))
    exact hne (by simpa [sub_eq_zero] using this)
  have hgnn : 0 ≤ g := by
    have : normalize g = g := Finset.normalize_gcd
    exact Int.nonneg_of_normalize_eq_self this
  have hgpos : 0 < g := lt_of_le_of_ne hgnn (Ne.symm hg0)
  have hAnn : ∀ a ∈ A, 0 ≤ a - a₀ := fun a ha => sub_nonneg.mpr (min'_le A a ha)
  have hBnn : ∀ b ∈ B, 0 ≤ b - b₀ := fun b hb => sub_nonneg.mpr (min'_le B b hb)
  refine ⟨g, a₀, b₀, A.image (fun a => (a - a₀) / g), B.image (fun b => (b - b₀) / g), hgpos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext a
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · intro ha
      exact ⟨a, ha, by rw [Int.ediv_mul_cancel (hgA a ha)]; ring⟩
    · rintro ⟨a', ha', rfl⟩
      rw [Int.ediv_mul_cancel (hgA a' ha')]
      simpa using ha'
  · ext b
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · intro hb
      exact ⟨b, hb, by rw [Int.ediv_mul_cancel (hgB b hb)]; ring⟩
    · rintro ⟨b', hb', rfl⟩
      rw [Int.ediv_mul_cancel (hgB b' hb')]
      simpa using hb'
  · exact mem_image.mpr ⟨a₀, min'_mem A hAne, by simp⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact Int.ediv_nonneg (hAnn a ha) hgnn
  · exact mem_image.mpr ⟨b₀, min'_mem B hB, by simp⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact Int.ediv_nonneg (hBnn b hb) hgnn
  · -- a common divisor `d` of `A' ∪ B'` gives the common divisor `d * g` of the translated sets
    intro d hdA hdB
    have hdg : d * g ∣ g := by
      refine Finset.dvd_gcd (f := id) ?_
      intro s hs
      rcases mem_union.mp hs with hs | hs
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
        have h1 : d ∣ (a - a₀) / g := hdA _ (mem_image_of_mem _ ha)
        have h2 := mul_dvd_mul_right h1 g
        rwa [Int.ediv_mul_cancel (hgA a ha)] at h2
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hs
        have h1 : d ∣ (b - b₀) / g := hdB _ (mem_image_of_mem _ hb)
        have h2 := mul_dvd_mul_right h1 g
        rwa [Int.ediv_mul_cancel (hgB b hb)] at h2
    have hd1 : d ∣ 1 := by
      have : d * g ∣ 1 * g := by simpa using hdg
      exact (mul_dvd_mul_iff_right hg0).mp this
    exact isUnit_of_dvd_one hd1

/-- Sizes and sumsets under a common affine rescaling. -/
theorem card_image_affine (g a₀ : ℤ) (hg : 0 < g) (A' : Finset ℤ) :
    #(A'.image (fun x => a₀ + x * g)) = #A' := by
  apply card_image_of_injective
  intro x y hxy
  have hxy' : x * g = y * g := by simpa using hxy
  exact mul_right_cancel₀ hg.ne' hxy'

theorem image_affine_add (g a₀ b₀ : ℤ) (A' B' : Finset ℤ) :
    A'.image (fun x => a₀ + x * g) + B'.image (fun x => b₀ + x * g) =
      (A' + B').image (fun x => (a₀ + b₀) + x * g) := by
  ext z
  simp only [mem_add, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by ring⟩

end LowDensityLib.Int

#print axioms LowDensityLib.Int.exists_normalization
#print axioms LowDensityLib.Int.card_image_affine
#print axioms LowDensityLib.Int.image_affine_add
