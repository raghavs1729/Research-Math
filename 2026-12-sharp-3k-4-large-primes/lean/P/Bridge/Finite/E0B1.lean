import P.Bridge.Finite.E0B0

/-!
# Prop E0 (b): named inputs, `|2W| ≤ 3w − 2`, rigidity of `W`, from `W` to `A` or `B` (w4b l.826–846)

`IntConsHyp`: THRESHOLD's "integer consequence" (an integer set with minimum `0`, gcd one, size
`≥ 14` (THRESHOLD states `≥ 8`; w4.tex, Remark `rem:thabstract`, proves it for `≥ 14`), `|2W| ≤ 3|W| − 2` and only affine Freiman functions has diameter `≤ 2|W|`, and at equality at
most three runs in some positive step).
`Int3k4Hyp`: the auxiliary statement `int_3k4_diam'` of block B1 (Bardaji–Grynkiewicz), as a
`Prop`. `pair_T`: distinct points of `W = A ∪ B` add into `T` when `A`, `B` each miss at most one point
of `W`. `twoW_card`: `|2W| ≤ |T| + |W ∖ A| + |W ∖ B|`. `freiman_W`: Freiman functions on `W` are affine.
`fromW`: few runs of `W` give few runs of `A` or `B` (both missing points interior would give
`2W = T`, `|2W| = 3w − 4` and `diam W ≤ 2w − 4 < m`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- THRESHOLD's integer consequence (named input). -/
def IntConsHyp : Prop :=
  ∀ (W : Finset ℤ) (m : ℤ), 14 ≤ W.card → InIcc W m → (0 : ℤ) ∈ W → m ∈ W → W.gcd id = 1 →
    ((W + W).card : ℤ) ≤ 3 * W.card - 2 →
    (∀ f : ℤ → ℚ, (∀ x ∈ W, ∀ y ∈ W, ∀ x' ∈ W, ∀ y' ∈ W, x + y = x' + y' →
        f x + f y = f x' + f y') → ∃ c μ : ℚ, ∀ x ∈ W, f x = c * x + μ) →
    m ≤ 2 * W.card ∧ (m = 2 * W.card → ∃ d, 1 ≤ d ∧ zruns W d ≤ 3)

open Classical in
/-- The auxiliary statement `int_3k4_diam'` (block B1), as a named input. -/
def Int3k4Hyp : Prop :=
  ∀ (U V : Finset ℤ) (hU : U.Nonempty) (hV : V.Nonempty),
    (U - U + (V - V)).gcd id = 1 →
    V.max' hV - V.min' hV ≤ U.max' hU - U.min' hU →
    ∀ δ : ℕ, δ = (if (∃ t : ℤ, U.image (· + t) ⊆ V) ∨ (∃ t : ℤ, V.image (· + t) ⊆ U) then 1 else 0) →
    ((U + V).card : ℤ) ≤ U.card + V.card + min U.card V.card - 3 - δ →
    U.max' hU - U.min' hU ≤ (U + V).card - V.card ∧
    V.max' hV - V.min' hV ≤ (U + V).card - U.card ∧
    ∃ a : ℤ, ∀ i : ℕ, i < U.card + V.card - 1 → a + i ∈ U + V

/-- Distinct points of `W` add into `T`. -/
theorem pair_T {A B : Finset ℤ} (hA1 : ((A ∪ B) \ A).card ≤ 1) (hB1 : ((A ∪ B) \ B).card ≤ 1)
    {x y : ℤ} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (hne : x ≠ y) : x + y ∈ A + B := by
  by_cases hxA : x ∈ A
  · by_cases hyB : y ∈ B
    · exact add_mem_add hxA hyB
    · have hyA : y ∈ A := by rcases mem_union.1 hy with h | h; exact h; exact absurd h hyB
      by_cases hxB : x ∈ B
      · rw [add_comm x y]; exact add_mem_add hyA hxB
      · exfalso
        have := card_le_card (show ({x, y} : Finset ℤ) ⊆ (A ∪ B) \ B by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_sdiff.2 ⟨hx, hxB⟩
          · exact mem_sdiff.2 ⟨hy, hyB⟩)
        rw [card_pair hne] at this; omega
  · have hxB : x ∈ B := by rcases mem_union.1 hx with h | h; exact absurd h hxA; exact h
    by_cases hyA : y ∈ A
    · rw [add_comm x y]; exact add_mem_add hyA hxB
    · exfalso
      have := card_le_card (show ({x, y} : Finset ℤ) ⊆ (A ∪ B) \ A by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_sdiff.2 ⟨hx, hxA⟩
        · exact mem_sdiff.2 ⟨hy, hyA⟩)
      rw [card_pair hne] at this; omega

/-- `2W ⊆ T ∪ 2(W ∖ A) ∪ 2(W ∖ B)`. -/
theorem twoW_sub {A B : Finset ℤ} (hA1 : ((A ∪ B) \ A).card ≤ 1) (hB1 : ((A ∪ B) \ B).card ≤ 1) :
    (A ∪ B) + (A ∪ B) ⊆ (A + B) ∪ (((A ∪ B) \ A).image (2 * ·) ∪ ((A ∪ B) \ B).image (2 * ·)) := by
  intro t ht
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
  by_cases hne : x = y
  · subst hne
    by_cases hxA : x ∈ A
    · by_cases hxB : x ∈ B
      · exact mem_union_left _ (add_mem_add hxA hxB)
      · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨x, mem_sdiff.2 ⟨hx, hxB⟩, by ring⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨x, mem_sdiff.2 ⟨hx, hxA⟩, by ring⟩))
  · exact mem_union_left _ (pair_T hA1 hB1 hx hy hne)

theorem twoW_card {A B : Finset ℤ} (hA1 : ((A ∪ B) \ A).card ≤ 1) (hB1 : ((A ∪ B) \ B).card ≤ 1) :
    (((A ∪ B) + (A ∪ B)).card : ℤ) ≤ (A + B).card + ((A ∪ B) \ A).card + ((A ∪ B) \ B).card := by
  have h1 := card_le_card (twoW_sub hA1 hB1)
  have h2 := card_union_le (A + B) (((A ∪ B) \ A).image (2 * ·) ∪ ((A ∪ B) \ B).image (2 * ·))
  have h3 := card_union_le (((A ∪ B) \ A).image (2 * ·)) (((A ∪ B) \ B).image (2 * ·))
  have h4 := card_image_le (s := (A ∪ B) \ A) (f := (2 * ·))
  have h5 := card_image_le (s := (A ∪ B) \ B) (f := (2 * ·))
  push_cast; omega

/-- Freiman functions on `W` are affine. -/
theorem freiman_W {A B : Finset ℤ} (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B) (hR : Rigid A B)
    (f : ℤ → ℚ) (hf : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, ∀ x' ∈ A ∪ B, ∀ y' ∈ A ∪ B, x + y = x' + y' →
      f x + f y = f x' + f y') : ∃ c μ : ℚ, ∀ x ∈ A ∪ B, f x = c * x + μ := by
  obtain ⟨c, μ, ν, hfA, hfB⟩ := hR f f (fun x hx x' hx' y hy y' hy' e =>
    hf x (mem_union_left _ hx) y (mem_union_right _ hy) x' (mem_union_left _ hx')
      y' (mem_union_right _ hy') e)
  have e1 := hfA 0 h0A; have e2 := hfB 0 h0B
  refine ⟨c, μ, fun x hx => ?_⟩
  rcases mem_union.1 hx with hx | hx
  · exact hfA x hx
  · rw [hfB x hx]; simp at e1 e2; rw [← e2, e1]

/-- The gcd of `W − W + (W − W)` is one when `0 ∈ W` and `gcd W = 1`. -/
theorem gcd_diff_one {W : Finset ℤ} (h0 : (0 : ℤ) ∈ W) (hg : W.gcd id = 1) :
    (W - W + (W - W)).gcd id = 1 := by
  have hsub : W ⊆ W - W + (W - W) := by
    intro x hx
    exact mem_add.2 ⟨x - 0, mem_sub.2 ⟨x, hx, 0, h0, rfl⟩, 0 - 0, mem_sub.2 ⟨0, h0, 0, h0, rfl⟩,
      by ring⟩
  have hd := Finset.gcd_mono (f := id) hsub
  rw [hg] at hd
  exact Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)) hd

/-- **From `W` to `A` or `B`.** -/
theorem fromW (h3k4 : Int3k4Hyp) {A B : Finset ℤ} {m a b d : ℤ} (hA : InIcc A m) (hB : InIcc B m)
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B) (hmA : m ∈ A)
    (hcA : (A.card : ℤ) = a) (hcB : (B.card : ℤ) = b) (hab : a ≤ b) (hb1 : b ≤ a + 1)
    (hT : ((A + B).card : ℤ) = 2 * a + b - 1) (hm : a + b - 1 ≤ m)
    (hgcd : (A ∪ B).gcd id = 1) (hW : ((A ∪ B).card : ℤ) = a + 1)
    (hd1 : 1 ≤ d) (hdm : d ≤ m) (hr : zruns (A ∪ B) d ≤ 3) : FewRuns A B m := by
  set W := A ∪ B with hWdef
  have hAW : A ⊆ W := subset_union_left
  have hBW : B ⊆ W := subset_union_right
  have hWA : ((W \ A).card : ℤ) = 1 := by
    have := card_sdiff_add_card_eq_card hAW; push_cast at *; omega
  have hWB : ((W \ B).card : ℤ) = a + 1 - b := by
    have := card_sdiff_add_card_eq_card hBW; push_cast at *; omega
  rcases (show b = a + 1 ∨ b = a by omega) with hb | hb
  · -- `B = W`
    have hBe : B = W := eq_of_subset_of_card_le hBW (by omega)
    exact ⟨d, hd1, hdm, Or.inr (by rw [hBe]; exact hr)⟩
  obtain ⟨α0, hα0⟩ := card_eq_one.1 (show (W \ A).card = 1 by omega)
  obtain ⟨β0, hβ0⟩ := card_eq_one.1 (show (W \ B).card = 1 by omega)
  have hAe : A = W.erase α0 := by
    ext x; simp only [mem_erase]
    constructor
    · intro hx; refine ⟨fun e => ?_, hAW hx⟩
      have : α0 ∈ W \ A := by rw [hα0]; exact mem_singleton_self _
      exact (mem_sdiff.1 this).2 (e ▸ hx)
    · rintro ⟨hne, hx⟩
      by_contra hxA
      have : x ∈ W \ A := mem_sdiff.2 ⟨hx, hxA⟩
      rw [hα0] at this; exact hne (mem_singleton.1 this)
  have hBe : B = W.erase β0 := by
    ext x; simp only [mem_erase]
    constructor
    · intro hx; refine ⟨fun e => ?_, hBW hx⟩
      have : β0 ∈ W \ B := by rw [hβ0]; exact mem_singleton_self _
      exact (mem_sdiff.1 this).2 (e ▸ hx)
    · rintro ⟨hne, hx⟩
      by_contra hxB
      have : x ∈ W \ B := mem_sdiff.2 ⟨hx, hxB⟩
      rw [hβ0] at this; exact hne (mem_singleton.1 this)
  have hα0W : α0 ∈ W := (mem_sdiff.1 (show α0 ∈ W \ A by rw [hα0]; exact mem_singleton_self _)).1
  have hβ0W : β0 ∈ W := (mem_sdiff.1 (show β0 ∈ W \ B by rw [hβ0]; exact mem_singleton_self _)).1
  have hd0 : 0 < d := by omega
  by_cases hiα : α0 - d ∈ W ∧ α0 + d ∈ W
  · by_cases hiβ : β0 - d ∈ W ∧ β0 + d ∈ W
    · exfalso
      have hA1 : (W \ A).card ≤ 1 := by omega
      have hB1 : (W \ B).card ≤ 1 := by omega
      have h2α : 2 * α0 ∈ A + B := by
        rw [show 2 * α0 = (α0 - d) + (α0 + d) by ring]
        exact pair_T hA1 hB1 hiα.1 hiα.2 (by omega)
      have h2β : 2 * β0 ∈ A + B := by
        rw [show 2 * β0 = (β0 - d) + (β0 + d) by ring]
        exact pair_T hA1 hB1 hiβ.1 hiβ.2 (by omega)
      have hWW : W + W ⊆ A + B := by
        intro t ht
        rcases mem_union.1 (twoW_sub hA1 hB1 ht) with h' | h'
        · exact h'
        · rcases mem_union.1 h' with h' | h'
          · obtain ⟨z, hz, rfl⟩ := mem_image.1 h'
            rw [hα0, mem_singleton] at hz; rw [hz]; exact h2α
          · obtain ⟨z, hz, rfl⟩ := mem_image.1 h'
            rw [hβ0, mem_singleton] at hz; rw [hz]; exact h2β
      have hWWc := card_le_card hWW
      have hne : W.Nonempty := ⟨0, mem_union_left _ h0A⟩
      have hWb : InIcc W m := fun x hx => by
        rcases mem_union.1 hx with hx | hx; exact hA x hx; exact hB x hx
      have hmax : W.max' hne = m := le_antisymm (by
        obtain ⟨x, hx, e⟩ : ∃ x ∈ W, W.max' hne = x := ⟨_, W.max'_mem hne, rfl⟩
        rw [e]; exact (hWb x hx).2) (W.le_max' m (mem_union_left _ hmA))
      have hmin : W.min' hne = 0 := le_antisymm (W.min'_le 0 (mem_union_left _ h0A)) (by
        obtain ⟨x, hx, e⟩ : ∃ x ∈ W, W.min' hne = x := ⟨_, W.min'_mem hne, rfl⟩
        rw [e]; exact (hWb x hx).1)
      have := (h3k4 W W hne hne (gcd_diff_one (mem_union_left _ h0A) hgcd) le_rfl 1
        (by rw [if_pos (Or.inl ⟨0, by simp⟩)]) (by
          rw [min_self]; push_cast at hWWc ⊢; omega)).1
      rw [hmax, hmin] at this
      push_cast at this hWWc; omega
    · refine ⟨d, hd1, hdm, Or.inr ?_⟩
      rw [hBe]; exact (zruns_erase_le W β0 d hβ0W hd0 hiβ).trans hr
  · refine ⟨d, hd1, hdm, Or.inl ?_⟩
    rw [hAe]; exact (zruns_erase_le W α0 d hα0W hd0 hiα).trans hr

end BridgePlan.Finite
