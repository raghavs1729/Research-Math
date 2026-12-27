import P.Bridge.Finite.RigCols1

/-!
# RIGID: the maximizing graph, four or more columns

With rows `R_k = {i : k < n i}` (`r_k = |R_k|`, `M = max n`, `m = M − 1`), the rows of `2P` contain
`R_k + R_l` (`k + l = t`). Two choices of pairs, the staircase `(⌊t/2⌋, ⌈t/2⌉)` and the corner
`(t − m, min t m)`, give `4a − r_0 − r_m ≤ |2P| + 2m + 1` and `m r_0 + 2a + m r_m ≤ |2P| + 2m + 1`;
with `|2P| ≤ 3a − 3` they force `r_0 + r_m ≤ 4` if `m ≥ 2`. So with at least four columns every
column has height at most two (`le_two_of_four`), and then the paper's case `M = 2`
(w4.tex l.453–461) applies (`hub_le_two`). `cols_hub` collects all cases.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The rows of a column set. -/
def rowR (I : Finset ℤ) (n : ℤ → ℕ) (k : ℕ) : Finset ℤ := I.filter (fun i => k < n i)

theorem row_add_mem {I : Finset ℤ} {n : ℤ → ℕ} {P : Finset (ℤ × ℤ)}
    (hP : ∀ z, z ∈ P ↔ 0 ≤ z.2 ∧ z.2 < n z.1) {k l : ℕ} {x : ℤ}
    (hx : x ∈ rowR I n k + rowR I n l) : (x, ((k + l : ℕ) : ℤ)) ∈ P + P := by
  obtain ⟨y, hy, y', hy', rfl⟩ := mem_add.1 hx
  have h1 := (mem_filter.1 hy).2
  have h2 := (mem_filter.1 hy').2
  refine mem_add.2 ⟨(y, k), (hP _).2 ⟨by positivity, by simp only; exact_mod_cast h1⟩, (y', l),
    (hP _).2 ⟨by positivity, by simp only; exact_mod_cast h2⟩, by simp⟩

theorem sum_row_le (Q : Finset (ℤ × ℤ)) (m : ℕ) (W : ℕ → Finset ℤ)
    (h : ∀ t < m, ∀ x ∈ W t, (x, (t : ℤ)) ∈ Q) : ∑ t ∈ range m, (W t).card ≤ Q.card := by
  have hsub : (range m).biUnion (fun t => (W t).image (fun x => (x, (t : ℤ)))) ⊆ Q := by
    intro z hz
    obtain ⟨t, ht, hz⟩ := mem_biUnion.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact h t (mem_range.1 ht) x hx
  have := card_le_card hsub
  rw [card_biUnion] at this
  · refine le_trans (le_of_eq ?_) this
    exact sum_congr rfl (fun t _ => by
      rw [card_image_of_injective _ (fun a b h => by simpa using h)])
  · intro t _ t' _ hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    obtain ⟨x, -, rfl⟩ := mem_image.1 hz
    obtain ⟨x', -, he⟩ := mem_image.1 hz'
    have := congrArg Prod.snd he
    simp only at this
    exact hne (by exact_mod_cast this.symm)

theorem sum_rows {I : Finset ℤ} {n : ℤ → ℕ} (M : ℕ) (hM : ∀ i ∈ I, n i ≤ M) :
    ∑ k ∈ range M, (rowR I n k).card = ∑ i ∈ I, n i := by
  unfold rowR
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← card_filter]
  have : (range M).filter (fun k => k < n i) = range (n i) := by
    ext k; simp only [mem_filter, mem_range]; have := hM i hi; omega
  rw [this, card_range]

theorem stair_sum (r : ℕ → ℕ) (m : ℕ) :
    ∑ t ∈ range (2 * m + 1), (r (t / 2) + r ((t + 1) / 2)) + r 0 + r m =
      4 * ∑ k ∈ range (m + 1), r k := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ _ (m + 1)]
    have e1 : (2 * m + 1) / 2 = m := by omega
    have e2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have e3 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
    rw [e1, e2, e3]
    linarith

theorem corner_sum (r : ℕ → ℕ) (m : ℕ) :
    ∑ t ∈ range (2 * m + 1), (r (t - m) + r (min t m)) + r 0 =
      (m + 1) * r 0 + 2 * ∑ k ∈ range (m + 1), r k + m * r m := by
  rw [show 2 * m + 1 = (m + 1) + m by ring, sum_range_add]
  have h1 : ∑ t ∈ range (m + 1), (r (t - m) + r (min t m)) =
      ∑ t ∈ range (m + 1), (r 0 + r t) := by
    refine sum_congr rfl (fun t ht => ?_)
    rw [mem_range] at ht
    rw [show t - m = 0 by omega, show min t m = t by omega]
  have h2 : ∑ x ∈ range m, (r (m + 1 + x - m) + r (min (m + 1 + x) m)) =
      ∑ x ∈ range m, (r (x + 1) + r m) := by
    refine sum_congr rfl (fun x _ => ?_)
    rw [show m + 1 + x - m = x + 1 by omega, show min (m + 1 + x) m = m by omega]
  rw [h1, h2, sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_range, card_range,
    smul_eq_mul, smul_eq_mul]
  have h3 := sum_range_succ' r m
  linarith

/-- With at least four columns, every column has height at most two. -/
theorem le_two_of_four {I : Finset ℤ} {n : ℤ → ℕ} {P : Finset (ℤ × ℤ)}
    (hP : ∀ z, z ∈ P ↔ 0 ≤ z.2 ∧ z.2 < n z.1) (hI0 : ∀ i ∉ I, n i = 0)
    (hI1 : ∀ i ∈ I, 1 ≤ n i) (h4 : 4 ≤ I.card) (hcard : (P + P).card + 3 ≤ 3 * P.card) :
    ∀ i ∈ I, n i ≤ 2 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i0, hi0, h3⟩ := hcon
  have hIn : I.Nonempty := ⟨i0, hi0⟩
  obtain ⟨imax, himax, hmax⟩ := exists_mem_eq_sup I hIn n
  set M := I.sup n with hMdef
  have hle : ∀ i ∈ I, n i ≤ M := fun i hi => le_sup hi
  have hM3 : 3 ≤ M := le_trans h3 (hle i0 hi0)
  set m := M - 1 with hm
  set r : ℕ → ℕ := fun k => (rowR I n k).card with hr
  have hrow_ne : ∀ k ≤ m, (rowR I n k).Nonempty := fun k hk =>
    ⟨imax, mem_filter.2 ⟨himax, by rw [← hmax]; omega⟩⟩
  have hr0 : r 0 = I.card := by
    simp only [hr]; unfold rowR
    rw [filter_true_of_mem (fun i hi => by have := hI1 i hi; omega)]
  have hrm : 1 ≤ r m := card_pos.2 (hrow_ne m le_rfl)
  have ha : P.card = ∑ k ∈ range (m + 1), r k := by
    rw [card_colP hP hI0, show m + 1 = M by omega, sum_rows M hle]
  -- staircase
  have hst : ∑ t ∈ range (2 * m + 1), (r (t / 2) + r ((t + 1) / 2)) ≤
      (P + P).card + (2 * m + 1) := by
    have hW := sum_row_le (P + P) (2 * m + 1) (fun t => rowR I n (t / 2) + rowR I n ((t + 1) / 2))
      (fun t ht x hx => by
        have := row_add_mem hP hx
        rwa [show t / 2 + (t + 1) / 2 = t by omega] at this)
    have hcd : ∀ t ∈ range (2 * m + 1), r (t / 2) + r ((t + 1) / 2) ≤
        (rowR I n (t / 2) + rowR I n ((t + 1) / 2)).card + 1 := by
      intro t ht
      rw [mem_range] at ht
      exact cd_int (hrow_ne _ (by omega)) (hrow_ne _ (by omega))
    have := sum_le_sum hcd
    simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at this
    rw [sum_add_distrib]
    omega
  -- corner
  have hco : ∑ t ∈ range (2 * m + 1), (r (t - m) + r (min t m)) ≤
      (P + P).card + (2 * m + 1) := by
    have hW := sum_row_le (P + P) (2 * m + 1) (fun t => rowR I n (t - m) + rowR I n (min t m))
      (fun t ht x hx => by
        have := row_add_mem hP hx
        rwa [show t - m + min t m = t by omega] at this)
    have hcd : ∀ t ∈ range (2 * m + 1), r (t - m) + r (min t m) ≤
        (rowR I n (t - m) + rowR I n (min t m)).card + 1 := by
      intro t ht
      rw [mem_range] at ht
      exact cd_int (hrow_ne _ (by omega)) (hrow_ne _ (by omega))
    have := sum_le_sum hcd
    simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at this
    rw [sum_add_distrib]
    omega
  have e1 := stair_sum r m
  have e2 := corner_sum r m
  rw [← ha] at e1 e2
  have hm2 : 2 ≤ m := by omega
  have hx : 5 ≤ r 0 + r m := by omega
  -- arithmetic
  have k1 : (P.card : ℤ) ≤ r 0 + r m + 2 * m - 2 := by
    have : (4 * P.card : ℤ) ≤ (P + P).card + (2 * m + 1) + r 0 + r m := by exact_mod_cast (by omega)
    have : ((P + P).card : ℤ) + 3 ≤ 3 * P.card := by exact_mod_cast hcard
    linarith
  have k2 : (m : ℤ) * (r 0 + r m) ≤ P.card + 2 * m - 2 := by
    have : ((m + 1) * r 0 + 2 * P.card + m * r m : ℤ) ≤ (P + P).card + (2 * m + 1) + r 0 := by
      exact_mod_cast (by omega)
    have : ((P + P).card : ℤ) + 3 ≤ 3 * P.card := by exact_mod_cast hcard
    nlinarith
  have hm2' : (2 : ℤ) ≤ m := by exact_mod_cast hm2
  have hx' : (5 : ℤ) ≤ r 0 + r m := by exact_mod_cast hx
  nlinarith

/-- The case `M ≤ 2` with at least two columns (w4.tex l.453–461). -/
theorem hub_le_two {I : Finset ℤ} {n : ℤ → ℕ} {P : Finset (ℤ × ℤ)}
    (hP : ∀ z, z ∈ P ↔ 0 ≤ z.2 ∧ z.2 < n z.1) (hI0 : ∀ i ∉ I, n i = 0)
    (hI1 : ∀ i ∈ I, 1 ≤ n i) (h2 : 2 ≤ I.card) (hle : ∀ i ∈ I, n i ≤ 2)
    (htall : ∃ i ∈ I, 2 ≤ n i) (hcard : (P + P).card + 3 ≤ 3 * P.card) : Hub I n := by
  set R1 := rowR I n 1 with hR1
  have hR0 : rowR I n 0 = I := by
    unfold rowR; rw [filter_true_of_mem (fun i hi => by have := hI1 i hi; omega)]
  have hR1n : R1.Nonempty := by
    obtain ⟨i, hi, h⟩ := htall; exact ⟨i, mem_filter.2 ⟨hi, by omega⟩⟩
  have hIn : I.Nonempty := by rw [← card_pos]; omega
  have memR1 : ∀ i, i ∈ R1 ↔ i ∈ I ∧ n i = 2 := by
    intro i; rw [hR1]; unfold rowR; rw [mem_filter]
    constructor
    · rintro ⟨hi, h⟩; exact ⟨hi, by have := hle i hi; omega⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩
  have ha : P.card = I.card + R1.card := by
    rw [card_colP hP hI0, ← sum_rows 2 hle, sum_range_succ, sum_range_succ, sum_range_zero, hR0]
    simp [hR1]
  have hW := sum_row_le (P + P) 3 (fun t => rowR I n (t / 2) + rowR I n ((t + 1) / 2))
    (fun t ht x hx => by
      have := row_add_mem hP hx
      rwa [show t / 2 + (t + 1) / 2 = t by omega] at this)
  simp only [sum_range_succ, sum_range_zero, zero_add] at hW
  norm_num at hW
  rw [hR0, ← hR1] at hW
  have c1 := cd_int hIn hIn
  have c2 := cd_int hIn hR1n
  have c3 := cd_int hR1n hR1n
  have hs1 : (I + I).card + 1 ≤ 2 * I.card := by omega
  have hs2 : (I + R1).card + 1 ≤ I.card + R1.card := by omega
  obtain ⟨u, d, hd, hIe⟩ := ap_of_card_add I.card I rfl h2 (by omega)
  have hR1I : R1 ⊆ I := filter_subset _ _
  have hblock := block_of_card_add hd hR1n (by rw [← hIe]; exact hR1I) (by rw [← hIe]; exact hs2)
  set c := R1.min' hR1n with hc
  set c' := R1.max' hR1n with hc'
  have hcR : c ∈ R1 := min'_mem R1 hR1n
  have hc'R : c' ∈ R1 := max'_mem R1 hR1n
  have nle : ∀ l ∈ I, n l ≤ 2 := hle
  have both : ∀ l ∈ I, ∀ l' ∈ I, 3 < n l + n l' → l ∈ R1 ∧ l' ∈ R1 := by
    intro l hl l' hl' h
    have := nle l hl; have := nle l' hl'
    exact ⟨(memR1 l).2 ⟨hl, by omega⟩, (memR1 l').2 ⟨hl', by omega⟩⟩
  have maxR1 : ∀ i ∈ R1, ∀ j ∈ R1, MaxPair I n i j := by
    intro i hi j hj l hl l' hl' _
    have := nle l hl; have := nle l' hl'
    rw [((memR1 i).1 hi).2, ((memR1 j).1 hj).2]; omega
  refine ⟨c, hR1I hcR, ?_, ?_⟩
  · intro i hi h2i
    exact maxR1 i ((memR1 i).2 ⟨hi, by have := nle i hi; omega⟩) i
      ((memR1 i).2 ⟨hi, by have := nle i hi; omega⟩)
  · intro i hi
    by_cases hiR : i ∈ R1
    · rcases eq_or_ne i c with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (maxR1 i hiR c hcR))
    · have hni : n i = 1 := by
        have := hI1 i hi; have := nle i hi
        by_contra hne; exact hiR ((memR1 i).2 ⟨hi, by omega⟩)
      have hnc : n c = 2 := ((memR1 c).1 hcR).2
      have hnc' : n c' = 2 := ((memR1 c').1 hc'R).2
      rcases lt_or_gt_of_ne (show i ≠ c from fun h => hiR (h ▸ hcR)) with hlt | hgt
      · right; left
        intro l hl l' hl' he
        by_contra hcon
        push_neg at hcon
        obtain ⟨hl1, hl1'⟩ := both l hl l' hl' (by omega)
        have := min'_le R1 l hl1; have := min'_le R1 l' hl1'
        omega
      · have hgt' : c' < i := by
          by_contra hcon
          push_neg at hcon
          exact hiR (hblock i (by rw [← hIe]; exact hi) hgt.le hcon)
        right; right
        refine ⟨c', hR1I hc'R, ?_, maxR1 c' hc'R c hcR⟩
        intro l hl l' hl' he
        by_contra hcon
        push_neg at hcon
        obtain ⟨hl1, hl1'⟩ := both l hl l' hl' (by omega)
        have := le_max' R1 l hl1; have := le_max' R1 l' hl1'
        omega

/-- **The maximizing graph** (w4.tex l.425–461): a column set with at least two columns, some
column of height at least two, and `|2P| ≤ 3|P| − 3`. -/
theorem cols_hub {I : Finset ℤ} {n : ℤ → ℕ} {P : Finset (ℤ × ℤ)}
    (hP : ∀ z, z ∈ P ↔ 0 ≤ z.2 ∧ z.2 < n z.1) (hI0 : ∀ i ∉ I, n i = 0)
    (hI1 : ∀ i ∈ I, 1 ≤ n i) (h2 : 2 ≤ I.card) (htall : ∃ i ∈ I, 2 ≤ n i)
    (hcard : (P + P).card + 3 ≤ 3 * P.card) : Hub I n := by
  rcases Nat.lt_or_ge I.card 4 with h4 | h4
  · rcases (show I.card = 2 ∨ I.card = 3 by omega) with hc | hc
    · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hc
      rcases lt_or_gt_of_ne hxy with h | h
      · exact hub_two h
      · rw [pair_comm]; exact hub_two h
    · obtain ⟨x, y, z, hxy, hxz, hyz, hI⟩ := card_eq_three.1 hc
      have key := fun {a b c : ℤ} (hab : a < b) (hbc : b < c) (he : I = {a, b, c}) =>
        hub_three hP hI0 hI1 htall hcard hab hbc he
      rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
        rcases lt_or_gt_of_ne hyz with h3 | h3
      · exact key h1 h3 hI
      · exact key h2 h3 (by rw [hI]; ext; simp; tauto)
      · omega
      · exact key h2 h1 (by rw [hI]; ext; simp; tauto)
      · exact key h1 h2 (by rw [hI]; ext; simp; tauto)
      · omega
      · exact key h3 h2 (by rw [hI]; ext; simp; tauto)
      · exact key h3 h1 (by rw [hI]; ext; simp; tauto)
  · exact hub_le_two hP hI0 hI1 h2 (le_two_of_four hP hI0 hI1 h4 hcard) htall hcard

end BridgePlan.Finite
