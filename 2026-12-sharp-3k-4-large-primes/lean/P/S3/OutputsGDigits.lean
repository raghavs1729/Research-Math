import P.Circle.OverlapStatements

/-!
# Circle.OGrid — Grid/Digits — counting the digits of an arc list on the grid `(1/Q)ℤ`

For an arc list `X` and a digit convention (`closed`), the representatives `arcReps Q X closed i`
are an integer interval `[lo, hi]` inside `[Q b_i, Q e_i]` (strictly inside for open digits), of
size within `1` of `Q (e_i − b_i)`. All representatives lie in a window of length `< Q`, so the
cast to `ZMod Q` is injective on their union and the arcs give disjoint digit sets.
-/

open Finset

noncomputable section

namespace Circle.OGrid

variable (Q : ℕ) [NeZero Q] {m : ℕ} (X : ArcList m) (closed : Bool)

/-- lower end of the integer interval of representatives -/
def lo (i : Fin m) : ℤ := if closed then ⌈(Q : ℝ) * X.b i⌉ else ⌊(Q : ℝ) * X.b i⌋ + 1

/-- upper end of the integer interval of representatives -/
def hi (i : Fin m) : ℤ := if closed then ⌊(Q : ℝ) * X.e i⌋ else ⌈(Q : ℝ) * X.e i⌉ - 1

omit [NeZero Q] in
theorem arcReps_eq (i : Fin m) : arcReps Q X closed i = Icc (lo Q X closed i) (hi Q X closed i) := by
  unfold arcReps lo hi
  cases closed
  · ext u; simp only [Bool.false_eq_true, if_false, mem_Ioo, mem_Icc]; omega
  · rfl

omit [NeZero Q] in
theorem le_of_mem_arcReps {i : Fin m} {u : ℤ} (hu : u ∈ arcReps Q X closed i) :
    (Q : ℝ) * X.b i ≤ u ∧ (u : ℝ) ≤ Q * X.e i := by
  rw [arcReps_eq, mem_Icc] at hu
  unfold lo hi at hu
  cases closed
  · simp only [Bool.false_eq_true, if_false] at hu
    have h1 := Int.lt_floor_add_one ((Q : ℝ) * X.b i)
    have h2 := Int.ceil_lt_add_one ((Q : ℝ) * X.e i)
    have h3 : (⌊(Q : ℝ) * X.b i⌋ + 1 : ℝ) ≤ u := by exact_mod_cast hu.1
    have h4 : (u : ℝ) ≤ ⌈(Q : ℝ) * X.e i⌉ - 1 := by exact_mod_cast hu.2
    constructor <;> linarith [Int.floor_le ((Q : ℝ) * X.b i), Int.le_ceil ((Q : ℝ) * X.e i)]
  · simp only [if_true] at hu
    exact ⟨Int.ceil_le.1 hu.1, Int.le_floor.1 hu.2⟩

omit [NeZero Q] in
/-- open digits are strictly inside -/
theorem lt_of_mem_arcReps_open {i : Fin m} {u : ℤ} (hu : u ∈ arcReps Q X false i) :
    (Q : ℝ) * X.b i < u ∧ (u : ℝ) < Q * X.e i := by
  rw [arcReps_eq, mem_Icc] at hu
  unfold lo hi at hu
  simp only [Bool.false_eq_true, if_false] at hu
  constructor
  · exact Int.floor_lt.1 (by omega)
  · exact Int.lt_ceil.1 (by omega)

omit [NeZero Q] in
theorem card_arcReps_ge (i : Fin m) :
    (Q : ℝ) * (X.e i - X.b i) - 1 ≤ (arcReps Q X closed i).card := by
  rw [arcReps_eq, Int.card_Icc]
  have hz : ((hi Q X closed i + 1 - lo Q X closed i : ℤ) : ℝ) ≤ ((hi Q X closed i + 1 -
      lo Q X closed i).toNat : ℤ) := by exact_mod_cast Int.self_le_toNat _
  push_cast at hz
  refine le_trans ?_ hz
  unfold lo hi
  cases closed
  · simp only [Bool.false_eq_true, if_false]; push_cast
    linarith [Int.floor_le ((Q : ℝ) * X.b i), Int.le_ceil ((Q : ℝ) * X.e i)]
  · simp only [if_true]
    linarith [Int.le_ceil ((Q : ℝ) * X.b i), Int.ceil_lt_add_one ((Q : ℝ) * X.b i),
      Int.floor_le ((Q : ℝ) * X.e i), Int.lt_floor_add_one ((Q : ℝ) * X.e i)]

omit [NeZero Q] in
theorem card_arcReps_le (i : Fin m) :
    ((arcReps Q X closed i).card : ℝ) ≤ (Q : ℝ) * (X.e i - X.b i) + 1 := by
  have hpos : (0 : ℝ) ≤ Q * (X.e i - X.b i) := mul_nonneg (Nat.cast_nonneg _) (X.width_pos i).le
  rw [arcReps_eq, Int.card_Icc]
  set z := hi Q X closed i + 1 - lo Q X closed i
  have hz : (z : ℝ) ≤ Q * (X.e i - X.b i) + 1 := by
    simp only [z]; unfold lo hi
    cases closed
    · simp only [Bool.false_eq_true, if_false]; push_cast
      linarith [Int.lt_floor_add_one ((Q : ℝ) * X.b i), Int.ceil_lt_add_one ((Q : ℝ) * X.e i)]
    · simp only [if_true]; push_cast
      linarith [Int.le_ceil ((Q : ℝ) * X.b i), Int.floor_le ((Q : ℝ) * X.e i)]
  rcases le_or_gt 0 z with h | h
  · rw [show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast Int.toNat_of_nonneg h]; exact hz
  · rw [Int.toNat_of_nonpos h.le]; simp; linarith

/-- two representatives (of any arcs) congruent mod `Q` are equal -/
theorem eq_of_cast_eq {i j : Fin m} {u v : ℤ} (hu : u ∈ arcReps Q X closed i)
    (hv : v ∈ arcReps Q X closed j) (h : (u : ZMod Q) = v) : u = v := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  obtain ⟨hu1, hu2⟩ := le_of_mem_arcReps Q X closed hu
  obtain ⟨hv1, hv2⟩ := le_of_mem_arcReps Q X closed hv
  have w1 := X.wrap i j
  have w2 := X.wrap j i
  have d1 : ((u - v : ℤ) : ℝ) < Q := by
    push_cast; nlinarith
  have d2 : ((v - u : ℤ) : ℝ) < Q := by
    push_cast; nlinarith
  have d1' : u - v < Q := by exact_mod_cast d1
  have d2' : v - u < Q := by exact_mod_cast d2
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u v Q).1 h
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have : k = 0 := by
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · nlinarith
    · exact hk0
    · nlinarith
  subst this; omega

theorem arcReps_disjoint {i j : Fin m} (hij : i ≠ j) :
    Disjoint (arcReps Q X closed i) (arcReps Q X closed j) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨hu1, hu2⟩ := le_of_mem_arcReps Q X closed hu
  obtain ⟨hv1, hv2⟩ := le_of_mem_arcReps Q X closed hu'
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  rcases lt_or_gt_of_ne hij with h | h
  · have := X.ordered i j h
    nlinarith
  · have := X.ordered j i h
    nlinarith

/-- the digit set built from subsets of the representatives -/
def digitsOf (F : Fin m → Finset ℤ) : Finset (ZMod Q) :=
  univ.biUnion fun i => (F i).image ((↑) : ℤ → ZMod Q)

theorem card_digitsOf (F : Fin m → Finset ℤ) (hF : ∀ i, F i ⊆ arcReps Q X closed i) :
    (digitsOf Q F).card = ∑ i, (F i).card := by
  classical
  unfold digitsOf
  rw [card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [card_image_of_injOn]
    intro u hu v hv h
    exact eq_of_cast_eq Q X closed (hF i hu) (hF i hv) h
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hd
    obtain ⟨v, hv, hvu⟩ := mem_image.1 hd'
    have := eq_of_cast_eq Q X closed (hF j hv) (hF i hu) hvu
    subst this
    exact Finset.disjoint_left.1 (arcReps_disjoint Q X closed hij) (hF i hu) (hF j hv)

omit [NeZero Q] in
theorem listDigits_eq : listDigits Q X closed = digitsOf Q (arcReps Q X closed) := by
  unfold listDigits digitsOf arcDigits arcReps
  cases closed <;> rfl

theorem card_listDigits_ge :
    (Q : ℝ) * X.mass - m ≤ (listDigits Q X closed).card := by
  rw [listDigits_eq, card_digitsOf Q X closed _ fun i => subset_refl _]
  push_cast
  have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) =>
    card_arcReps_ge Q X closed i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at this
  unfold ArcList.mass; rw [Finset.sum_sub_distrib]; linarith

theorem card_listDigits_le :
    ((listDigits Q X closed).card : ℝ) ≤ (Q : ℝ) * X.mass + m := by
  rw [listDigits_eq, card_digitsOf Q X closed _ fun i => subset_refl _]
  push_cast
  have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) =>
    card_arcReps_le Q X closed i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at this
  unfold ArcList.mass; linarith

omit [NeZero Q] in
/-- representatives `u` with `u, u+1, …, u+k` in the same arc: at most `k` fewer -/
theorem card_filter_shift_ge (i : Fin m) (k : ℕ) :
    ((arcReps Q X closed i).card : ℝ) - k ≤
      ((arcReps Q X closed i).filter (fun u : ℤ => u + (k : ℤ) ∈ arcReps Q X closed i)).card := by
  rw [arcReps_eq]
  have : (Icc (lo Q X closed i) (hi Q X closed i)).filter
      (fun u : ℤ => u + (k : ℤ) ∈ Icc (lo Q X closed i) (hi Q X closed i)) =
      Icc (lo Q X closed i) (hi Q X closed i - k) := by
    ext u; simp only [mem_filter, mem_Icc]; omega
  rw [this, Int.card_Icc, Int.card_Icc]
  set a := lo Q X closed i; set b := hi Q X closed i
  have h1 : (((b + 1 - a).toNat : ℤ) : ℝ) - k ≤ (((b - k + 1 - a).toNat : ℤ) : ℝ) := by
    have := Int.self_le_toNat (b - k + 1 - a)
    have h2 : (((b + 1 - a).toNat : ℤ)) ≤ max (b + 1 - a) 0 := by
      rcases le_or_gt 0 (b + 1 - a) with h | h
      · rw [Int.toNat_of_nonneg h]; exact le_max_left _ _
      · rw [Int.toNat_of_nonpos h.le]; exact le_max_right _ _
    have h3 : (0 : ℤ) ≤ ((b - k + 1 - a).toNat : ℤ) := by positivity
    have : ((b + 1 - a).toNat : ℤ) - k ≤ ((b - k + 1 - a).toNat : ℤ) := by
      rcases le_or_gt 0 (b + 1 - a) with h | h
      · rw [Int.toNat_of_nonneg h]; omega
      · rw [Int.toNat_of_nonpos h.le]; omega
    exact_mod_cast this
  exact_mod_cast h1

/-- digits followed by `k` further digits of the same arc -/
def runDigits (k : ℕ) : Finset (ZMod Q) :=
  digitsOf Q fun i => (arcReps Q X closed i).filter (fun u : ℤ => u + (k : ℤ) ∈ arcReps Q X closed i)

theorem card_runDigits_ge (k : ℕ) :
    (Q : ℝ) * X.mass - m * (k + 1) ≤ (runDigits Q X closed k).card := by
  rw [runDigits, card_digitsOf Q X closed _ fun i => filter_subset _ _]
  push_cast
  have key : ∀ i, (Q : ℝ) * (X.e i - X.b i) - (1 + k) ≤
      (((arcReps Q X closed i).filter (fun u : ℤ => u + (k : ℤ) ∈ arcReps Q X closed i)).card : ℝ) :=
    fun i => by linarith [card_arcReps_ge Q X closed i, card_filter_shift_ge Q X closed i k]
  have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => key i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  unfold ArcList.mass; rw [Finset.sum_sub_distrib]; linarith

end Circle.OGrid
