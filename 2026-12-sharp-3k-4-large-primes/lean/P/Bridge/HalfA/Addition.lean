import P.Bridge.HalfA.Reflect

-- ===== BoxRep =====

/-!
# Interval addition (TIPS l.36; LIMITFORMS l.43 and l.58, "two open intervals filled in the limit add")

`box_rep`: if `A` misses at most `h₁` points of `[a₁, b₁]` and `B` at most `h₂` of `[a₂, b₂]`, every `m` at
distance more than `h₁ + h₂` from the ends of `[a₁ + a₂, b₁ + b₂]` (with both intervals longer than
`h₁ + h₂`) is a sum `x + y`, `x ∈ A`, `y ∈ B`.
-/

open Finset

namespace BridgePlan.HalfA

theorem box_rep (A B : Finset ℤ) {a₁ b₁ a₂ b₂ h₁ h₂ m : ℤ}
    (hA : (((Icc a₁ b₁) \ A).card : ℤ) ≤ h₁) (hB : (((Icc a₂ b₂) \ B).card : ℤ) ≤ h₂)
    (hm1 : a₁ + a₂ + h₁ + h₂ ≤ m) (hm2 : m ≤ b₁ + b₂ - h₁ - h₂) (hl1 : a₁ + h₁ + h₂ ≤ b₁)
    (hl2 : a₂ + h₁ + h₂ ≤ b₂) : ∃ x ∈ A, m - x ∈ B := by
  classical
  set lo := max a₁ (m - b₂)
  set hi := min b₁ (m - a₂)
  set R := Icc lo hi
  have hR : (h₁ + h₂ + 1 : ℤ) ≤ R.card := by
    rw [Int.card_Icc]
    have : h₁ + h₂ ≤ hi - lo := by
      simp only [lo, hi]
      rcases le_total a₁ (m - b₂) with h | h <;> rcases le_total b₁ (m - a₂) with h' | h' <;>
        simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h, h'] <;> omega
    omega
  by_contra hcon
  push Not at hcon
  -- every point of `R` is a hole of `A` or reflects to a hole of `B`
  have hsub : R ⊆ ((Icc a₁ b₁) \ A) ∪ ((Icc a₂ b₂) \ B).image (fun y => m - y) := by
    intro x hx
    rw [mem_Icc] at hx
    have hx1 : a₁ ≤ x ∧ x ≤ b₁ := ⟨le_trans (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩
    have hx2 : a₂ ≤ m - x ∧ m - x ≤ b₂ := by
      have := le_trans (le_max_right a₁ (m - b₂)) hx.1
      have := le_trans hx.2 (min_le_right b₁ (m - a₂))
      constructor <;> omega
    by_cases hxA : x ∈ A
    · refine mem_union_right _ (mem_image.2 ⟨m - x, mem_sdiff.2 ⟨mem_Icc.2 hx2, hcon x hxA⟩, by ring⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨mem_Icc.2 hx1, hxA⟩)
  have h := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have : (R.card : ℤ) ≤ (((Icc a₁ b₁) \ A).card : ℤ) + (((Icc a₂ b₂) \ B).card : ℤ) := by exact_mod_cast h
  omega

end BridgePlan.HalfA

-- ===== AddFull =====

namespace BridgePlan.HalfA

open Finset Filter Topology

variable {X Y Z : ℕ → Finset ℤ} {p : ℕ → ℕ}

/-- Full in the sense of `full_of_dens`: `o(p)` holes in `[⌈s p⌉, ⌊u p⌋]`. -/
def FullOn (X : ℕ → Finset ℤ) (p : ℕ → ℕ) (s u : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (((Icc ⌈s * p n⌉ ⌊u * p n⌋) \ X n).card : ℝ) ≤ ε * p n

/-- **Interval addition** (limit form): if `X` is full on `[s₁, u₁]`, `Y` full on `[s₂, u₂]` (both of length
`≥ δ`) and `X + Y` avoids `Q_n − Z`, then eventually `Z` has no point in
`[Q_n − (u₁ + u₂ − δ) p, Q_n − (s₁ + s₂ + δ) p]`. -/
theorem add_empty (hPX : Profile X p) (Qn : ℕ → ℤ)
    (hav : ∀ᶠ n in Uf, ∀ x ∈ X n, ∀ y ∈ Y n, ∀ z ∈ Z n, x + y + z ≠ Qn n) {s₁ u₁ s₂ u₂ δ : ℝ}
    (hδ : 0 < δ) (h1 : δ ≤ u₁ - s₁) (h2 : δ ≤ u₂ - s₂) (hX : FullOn X p s₁ u₁) (hY : FullOn Y p s₂ u₂) :
    ∀ᶠ n in Uf, ∀ z ∈ Z n, ¬ ((Qn n : ℝ) - (u₁ + u₂ - δ) * p n ≤ z ∧ (z : ℝ) ≤ Qn n - (s₁ + s₂ + δ) * p n) := by
  filter_upwards [hav, hX (δ / 8) (by positivity), hY (δ / 8) (by positivity),
    inv_small hPX (show 0 < δ / 8 by positivity)] with n hn hxn hyn hinv z hz hzr
  have hp : (0 : ℝ) < p n := by
    have : (0 : ℝ) < δ / 8 * p n := by linarith
    by_contra h; push Not at h; nlinarith
  set h := ⌊δ / 8 * p n⌋
  have hh := Int.floor_le (δ / 8 * p n); have hh' := Int.lt_floor_add_one (δ / 8 * p n)
  have hX' : (((Icc ⌈s₁ * p n⌉ ⌊u₁ * p n⌋) \ X n).card : ℤ) ≤ h := Int.le_floor.2 (by exact_mod_cast hxn)
  have hY' : (((Icc ⌈s₂ * p n⌉ ⌊u₂ * p n⌋) \ Y n).card : ℤ) ≤ h := Int.le_floor.2 (by exact_mod_cast hyn)
  have c1 := Int.le_ceil (s₁ * p n); have c1' := Int.ceil_lt_add_one (s₁ * p n)
  have c2 := Int.le_ceil (s₂ * p n); have c2' := Int.ceil_lt_add_one (s₂ * p n)
  have f1 := Int.floor_le (u₁ * p n); have f1' := Int.lt_floor_add_one (u₁ * p n)
  have f2 := Int.floor_le (u₂ * p n); have f2' := Int.lt_floor_add_one (u₂ * p n)
  have hd1 : δ * p n ≤ u₁ * p n - s₁ * p n := by nlinarith
  have hd2 : δ * p n ≤ u₂ * p n - s₂ * p n := by nlinarith
  obtain ⟨x, hx, hy⟩ := box_rep (X n) (Y n) (m := Qn n - z) hX' hY'
    (by have : ((⌈s₁ * p n⌉ + ⌈s₂ * p n⌉ + h + h : ℤ) : ℝ) ≤ ((Qn n - z : ℤ) : ℝ) := by
          push_cast; nlinarith [hzr.2]
        exact_mod_cast this)
    (by have : ((Qn n - z : ℤ) : ℝ) ≤ ((⌊u₁ * p n⌋ + ⌊u₂ * p n⌋ - h - h : ℤ) : ℝ) := by
          push_cast; nlinarith [hzr.1]
        exact_mod_cast this)
    (by have : ((⌈s₁ * p n⌉ + h + h : ℤ) : ℝ) ≤ ((⌊u₁ * p n⌋ : ℤ) : ℝ) := by push_cast; nlinarith
        exact_mod_cast this)
    (by have : ((⌈s₂ * p n⌉ + h + h : ℤ) : ℝ) ≤ ((⌊u₂ * p n⌋ : ℤ) : ℝ) := by push_cast; nlinarith
        exact_mod_cast this)
  exact hn x hx _ hy z hz (by ring)

end BridgePlan.HalfA
