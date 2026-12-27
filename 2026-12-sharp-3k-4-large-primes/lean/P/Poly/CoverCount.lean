import Mathlib

/-!
# B4.13: the counting in "The two endpoint fibers" (spectralcover.md l.112–141)

The curve-theoretic part of B4.13 (a smooth projective curve `C → P¹` of degree `d`, divisors (2), the
divisor class of `P₀ − P_∞`, and `C ≅ P¹_w`, `z = w^d`) is not stated: mathlib has no smooth projective
curves with divisors and principal divisors over `ℂ` in a usable form. What is formalized here
is the arithmetic that the source feeds into that geometry:

* `cfrac_add_cfrac_one_sub`: for `c(α) = Σ_P {α n_P}`, `c(α) + c(1 − α) = b` (the number of points) when no
  `α n_P` is an integer (l.117–121);
* `card_cfrac_le_one_le`: if `b ≥ 3`, then at most `Q/2 + 1 + #E` indices `k < Q` have `c(k/Q) ≤ 1`, with `E`
  the exceptional `k` (some `(k/Q) n_P` integral) — the "pairing `k` with `Q − k`" step (l.121–124);
* `card_modEq_le`: in a range of length `d`, at most `d/m + 1` integers lie in one residue class modulo
  `m`, so for `m ≥ 2` at most half of `j = 0, …, d − 1` (up to one) satisfy a fixed congruence (l.131–135).
-/

namespace CirclePlan.Poly

open Finset

/-- `c(α) = Σ_P {α n_P}` -/
noncomputable def cfrac {ι : Type*} [Fintype ι] (n : ι → ℤ) (α : ℝ) : ℝ :=
  ∑ P, Int.fract (α * n P)

theorem cfrac_add_cfrac_one_sub {ι : Type*} [Fintype ι] (n : ι → ℤ) (α : ℝ)
    (hα : ∀ P, Int.fract (α * n P) ≠ 0) :
    cfrac n α + cfrac n (1 - α) = Fintype.card ι := by
  rw [cfrac, cfrac, ← sum_add_distrib, Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun P _ => ?_
  have : (1 - α) * n P = -(α * n P) + (n P : ℤ) := by ring
  rw [this, Int.fract_add_intCast, Int.fract_neg (hα P)]
  simp

/-- the pairing count: a subset of `range Q` avoiding `0` and closed-off under `k ↦ Q − k` has at most
`(Q − 1)/2` elements -/
theorem two_mul_card_le_of_pair (Q : ℕ) (S : Finset ℕ) (hS : S ⊆ range Q) (h0 : 0 ∉ S)
    (hpair : ∀ k ∈ S, Q - k ∉ S) : 2 * S.card ≤ Q - 1 := by
  have hsub : S ∪ S.image (Q - ·) ⊆ Icc 1 (Q - 1) := by
    intro k hk
    rcases mem_union.mp hk with hk | hk
    · have h1 := mem_range.mp (hS hk)
      have h2 : k ≠ 0 := fun h => h0 (h ▸ hk)
      simp only [mem_Icc]; omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have h1 := mem_range.mp (hS hj)
      have h2 : j ≠ 0 := fun h => h0 (h ▸ hj)
      simp only [mem_Icc]; omega
  have hdisj : Disjoint S (S.image (Q - ·)) := by
    rw [disjoint_left]
    intro k hk hk'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk'
    have h1 := mem_range.mp (hS hj)
    exact hpair j hj hk
  have hinj : (S.image (Q - ·)).card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    have := mem_range.mp (hS hx); have := mem_range.mp (hS hy)
    simp only at hxy; omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hinj, Nat.card_Icc] at this
  have hQ : 1 ≤ Q ∨ S = ∅ := by
    rcases Nat.eq_zero_or_pos Q with rfl | h
    · right; exact subset_empty.mp (by simpa using hS)
    · left; exact h
  rcases hQ with hQ | rfl
  · omega
  · simp

open Classical in
/-- **pairing `k` with `Q − k`**: with `b ≥ 3` points, at most `(Q − 1)/2 + #E` indices `k < Q` have
`c(k/Q) ≤ 1`, where `E` is the set of exceptional `k` (some `(k/Q) n_P` integral). -/
theorem card_cfrac_le_one_le {ι : Type*} [Fintype ι] (n : ι → ℤ) (hb : 3 ≤ Fintype.card ι)
    (Q : ℕ) :
    ((range Q).filter fun k : ℕ => cfrac n ((k : ℝ) / Q) ≤ 1).card ≤
      (Q - 1) / 2 + ((range Q).filter fun k : ℕ => ∃ P, Int.fract ((k : ℝ) / Q * n P) = 0).card := by
  set K := (range Q).filter fun k : ℕ => cfrac n ((k : ℝ) / Q) ≤ 1
  set E := (range Q).filter fun k : ℕ => ∃ P, Int.fract ((k : ℝ) / Q * n P) = 0
  set S := K.filter fun k : ℕ => ¬ ∃ P, Int.fract ((k : ℝ) / Q * n P) = 0
  have hKS : K ⊆ S ∪ E := by
    intro k hk
    by_cases h : ∃ P, Int.fract ((k : ℝ) / Q * n P) = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hk).1, h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hk, h⟩)
  have hS : S ⊆ range Q := fun k hk => (mem_filter.mp (mem_filter.mp hk).1).1
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P₀⟩ := hne
  have h0 : 0 ∉ S := by
    intro h
    exact (mem_filter.mp h).2 ⟨P₀, by simp⟩
  have hpair : ∀ k ∈ S, Q - k ∉ S := by
    intro k hk hk'
    have hkQ := mem_range.mp (hS hk)
    have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    have h1 := (mem_filter.mp (mem_filter.mp hk).1).2
    have h2 := (mem_filter.mp (mem_filter.mp hk').1).2
    have h3 : ∀ P, Int.fract ((k : ℝ) / Q * n P) ≠ 0 := by
      intro P hP; exact (mem_filter.mp hk).2 ⟨P, hP⟩
    have h4 : (((Q - k : ℕ) : ℝ)) / Q = 1 - (k : ℝ) / Q := by
      rw [Nat.cast_sub hkQ.le]; field_simp
    rw [h4] at h2
    have h5 := cfrac_add_cfrac_one_sub n _ h3
    have h6 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hb
    linarith
  have hcard := two_mul_card_le_of_pair Q S hS h0 hpair
  calc K.card ≤ (S ∪ E).card := card_le_card hKS
    _ ≤ S.card + E.card := card_union_le _ _
    _ ≤ (Q - 1) / 2 + E.card := by
      have : S.card ≤ (Q - 1) / 2 := by omega
      omega

/-- at most `d/m + 1` of `j = 0, …, d − 1` lie in one residue class modulo `m` -/
theorem card_modEq_le (d m a : ℕ) :
    ((range d).filter fun j => j % m = a % m).card ≤ d / m + 1 := by
  have hmap : ∀ j ∈ (range d).filter (fun j => j % m = a % m), j / m ∈ range (d / m + 1) := by
    intro j hj
    have := mem_range.mp (mem_filter.mp hj).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right this.le))
  have hinj : Set.InjOn (fun j => j / m) ((range d).filter fun j => j % m = a % m) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
    simp only at hxy
    rw [← Nat.div_add_mod x m, ← Nat.div_add_mod y m, hxy, hx', hy']
  have := card_le_card_of_injOn _ hmap hinj
  simpa using this

end CirclePlan.Poly
