import P.Circle.Defs

/-!
# S5/DigitsDistinct — digits of windows near `Q·(arcs)` are distinct modulo `Q` for large `Q`

focalroots.md l.55–56 ("the `M` digits are distinct modulo `Q` by disjointness on the circle"): for an
arc list and windows `[lo i, hi i)` within `c₀` of `[Q b_i, Q e_i]`, two digits congruent modulo `Q`
are equal (same arc, same digit) once `Q` is large. The gaps `b_j − e_i` (`i < j`) and
`1 − (e_j − b_i)` are positive; `Q` beyond `(2c₀ + 1)/δ` separates everything.
-/

noncomputable section

namespace Circle.S5

open Circle

theorem exists_gap {m : ℕ} (X : ArcList m) :
    ∃ δ > 0, (∀ i j, i < j → δ ≤ X.b j - X.e i) ∧ ∀ i j, δ ≤ 1 - (X.e j - X.b i) := by
  classical
  let S : Finset ℝ := (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).image
      (fun p => X.b p.2 - X.e p.1) ∪ Finset.univ.image (fun p : Fin m × Fin m => 1 - (X.e p.2 - X.b p.1))
  have hpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    rcases hx with ⟨⟨i, j⟩, hij, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · exact sub_pos.mpr (X.ordered i j hij)
    · have := X.wrap i j; simp only; linarith
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, hpos _ (S.min'_mem hS), fun i j hij => ?_, fun i j => ?_⟩
    · exact S.min'_le _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), by simp [hij], rfl⟩))
    · exact S.min'_le _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩))
  · refine ⟨1, one_pos, fun i j hij => ?_, fun i j => ?_⟩
    · exact absurd ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), by simp [hij], rfl⟩)⟩ hS
    · exact absurd ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩)⟩ hS

/-- **digits distinct modulo `Q`** -/
theorem digits_distinct {m : ℕ} (X : ArcList m) (c₀ : ℝ) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ lo hi : Fin m → ℤ,
      (∀ i, |(lo i : ℝ) - Q * X.b i| ≤ c₀ ∧ |(hi i : ℝ) - Q * X.e i| ≤ c₀) →
      ∀ i j (n n' : ℤ), lo i ≤ n → n < hi i → lo j ≤ n' → n' < hi j → n ≡ n' [ZMOD Q] →
        i = j ∧ n = n' := by
  obtain ⟨δ, hδ, hgap, hwrap⟩ := exists_gap X
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt ((2 * |c₀| + 1) / δ)
  refine ⟨Q₀, fun Q hQ lo hi hw i j n n' hn1 hn2 hn1' hn2' hmod => ?_⟩
  have hQδ : 2 * |c₀| + 1 < Q * δ := by
    have h1 : ((2 * |c₀| + 1) / δ) < Q := lt_of_lt_of_le hQ₀ (by exact_mod_cast hQ)
    rwa [div_lt_iff₀ hδ] at h1
  have hc := abs_nonneg c₀
  have hQpos : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  -- real bounds for the digits
  have bnd : ∀ k (t : ℤ), lo k ≤ t → t < hi k → Q * X.b k - |c₀| ≤ t ∧ (t : ℝ) < Q * X.e k + |c₀| := by
    intro k t h1 h2
    obtain ⟨hl, hh⟩ := hw k
    have h1' : (lo k : ℝ) ≤ t := by exact_mod_cast h1
    have h2' : (t : ℝ) < hi k := by exact_mod_cast h2
    have := le_abs_self ((lo k : ℝ) - Q * X.b k)
    have := neg_abs_le ((lo k : ℝ) - Q * X.b k)
    have := le_abs_self ((hi k : ℝ) - Q * X.e k)
    have := le_abs_self c₀
    constructor <;> linarith
  obtain ⟨a1, a2⟩ := bnd i n hn1 hn2
  obtain ⟨b1, b2⟩ := bnd j n' hn1' hn2'
  -- `|n - n'| < Q`
  have hw1 := hwrap i j
  have hw2 := hwrap j i
  have hlt1 : (n' : ℝ) - n < Q := by nlinarith
  have hlt2 : (n : ℝ) - n' < Q := by nlinarith
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hmod.symm)
  have hk' : ((n : ℝ) - n') = (Q : ℝ) * k := by exact_mod_cast hk
  have hk0 : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  have hnn : n = n' := by rw [hk0, mul_zero] at hk; omega
  subst hnn
  refine ⟨?_, rfl⟩
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · have := hgap i j h; nlinarith
  · have := hgap j i h; nlinarith

end Circle.S5
