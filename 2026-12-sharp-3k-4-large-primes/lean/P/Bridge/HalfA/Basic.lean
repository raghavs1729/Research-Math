import P.Bridge.HalfA.Interface

-- ===== Count =====

/-!
# Elementary interval counts in `ℤ` (used by the reflection counts of TIPS, SMOOTH, HIGHGAP, …)
-/

open Finset

namespace BridgePlan.HalfA

/-- Two windows `(-∞, b]` and `[a, ∞)` with `a ≤ b + 1` cover `ℤ`; their counts add up to the size plus
the overlap count. -/
theorem window_count (Y : Finset ℤ) (a b : ℤ) (hab : a ≤ b + 1) :
    (Y.filter (· ≤ b)).card + (Y.filter (a ≤ ·)).card =
      Y.card + (Y.filter (fun y => a ≤ y ∧ y ≤ b)).card := by
  have hu : Y.filter (· ≤ b) ∪ Y.filter (a ≤ ·) = Y := by
    ext y; simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hy : y ≤ b
      · exact Or.inl ⟨h, hy⟩
      · exact Or.inr ⟨h, by omega⟩
  have hi : Y.filter (· ≤ b) ∩ Y.filter (a ≤ ·) = Y.filter (fun y => a ≤ y ∧ y ≤ b) := by
    ext y; simp only [mem_inter, mem_filter]; tauto
  rw [← card_union_add_card_inter, hu, hi]

/-- Points plus holes in an integer interval `[a, b]` (`a ≤ b + 1`) give its length. -/
theorem strip_count (Y : Finset ℤ) (a b : ℤ) (hab : a ≤ b + 1) :
    ((Y.filter (fun y => a ≤ y ∧ y ≤ b)).card : ℤ) + ((Icc a b).filter (· ∉ Y)).card = b - a + 1 := by
  have h1 : Y.filter (fun y => a ≤ y ∧ y ≤ b) = (Icc a b).filter (· ∈ Y) := by
    ext y; simp only [mem_filter, mem_Icc]; tauto
  rw [h1]
  have := card_filter_add_card_filter_not (s := Icc a b) (· ∈ Y)
  have h2 : ((Icc a b).card : ℤ) = b - a + 1 := by
    rw [Int.card_Icc]; omega
  rw [← h2]; exact_mod_cast this

/-- Holes in `[a, b]` are at most its length. -/
theorem holes_le (Y : Finset ℤ) (a b : ℤ) (hab : a ≤ b + 1) :
    (((Icc a b).filter (· ∉ Y)).card : ℤ) ≤ b - a + 1 := by
  have := strip_count Y a b hab; omega

/-- Two sets of nonnegative integers with no pair summing to `Q ≥ 0` have at most `Q + 1` points in
`[0, Q]` together. -/
theorem disj_count (Y Z : Finset ℤ) (Q : ℤ) (hQ : 0 ≤ Q) (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Z, 0 ≤ z)
    (hd : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) :
    ((Y.filter (· ≤ Q)).card : ℤ) + (Z.filter (· ≤ Q)).card ≤ Q + 1 := by
  set Z' := (Z.filter (· ≤ Q)).image (fun z => Q - z)
  have hZ' : Z'.card = (Z.filter (· ≤ Q)).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have hdisj : Disjoint (Y.filter (· ≤ Q)) Z' := by
    rw [disjoint_left]
    intro y hy hy'
    simp only [Z', mem_image, mem_filter] at hy hy'
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hy'
    exact hd _ hy.1 z hz (by ring)
  have hsub : Y.filter (· ≤ Q) ∪ Z' ⊆ Icc 0 Q := by
    intro x hx
    simp only [Z', mem_union, mem_filter, mem_image, mem_Icc] at hx ⊢
    rcases hx with ⟨hx, hxQ⟩ | ⟨z, ⟨hz, hzQ⟩, rfl⟩
    · exact ⟨hY x hx, hxQ⟩
    · have := hZ z hz; constructor <;> omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, Int.card_Icc, hZ'] at this
  omega

/-- Count of a set by three pieces: below `b`, above `a`, and the gap `(b, a)`. -/
theorem three_piece (Y : Finset ℤ) (a b : ℤ) :
    (Y.card : ℤ) ≤ (Y.filter (· ≤ b)).card + (Y.filter (a ≤ ·)).card + (a - b - 1).toNat := by
  have hsub : Y ⊆ Y.filter (· ≤ b) ∪ Y.filter (a ≤ ·) ∪ Icc (b + 1) (a - 1) := by
    intro y hy
    simp only [mem_union, mem_filter, mem_Icc]
    by_cases h1 : y ≤ b
    · exact Or.inl (Or.inl ⟨hy, h1⟩)
    · by_cases h2 : a ≤ y
      · exact Or.inl (Or.inr ⟨hy, h2⟩)
      · exact Or.inr ⟨by omega, by omega⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (Y.filter (· ≤ b) ∪ Y.filter (a ≤ ·)) (Icc (b + 1) (a - 1))
  have h3 := card_union_le (Y.filter (· ≤ b)) (Y.filter (a ≤ ·))
  rw [Int.card_Icc] at h2
  have : (a - 1 + 1 - (b + 1)).toNat = (a - b - 1).toNat := by congr 1; ring
  rw [this] at h2
  have : (Y.card : ℤ) ≤ ((Y.filter (· ≤ b) ∪ Y.filter (a ≤ ·)).card : ℤ) + (a - b - 1).toNat := by
    exact_mod_cast h1.trans h2
  have h3' : ((Y.filter (· ≤ b) ∪ Y.filter (a ≤ ·)).card : ℤ) ≤
      (Y.filter (· ≤ b)).card + (Y.filter (a ≤ ·)).card := by exact_mod_cast h3
  linarith

/-- Reflection `y ↦ L − y` turns an upper window into a lower one. -/
theorem card_filter_reflect (Y : Finset ℤ) (L Q : ℤ) :
    ((Y.image (fun y => L - y)).filter (· ≤ Q)).card = (Y.filter (L - Q ≤ ·)).card := by
  rw [filter_image]
  rw [card_image_of_injective _ (fun a b h => by simpa using h)]
  congr 1; ext y; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨h1, by omega⟩

end BridgePlan.HalfA

-- ===== Perm =====

/-!
# Extremal failures are symmetric in their three sides

`Extremal A B C` is invariant under every permutation of `(A, B, C)` (the definitions are symmetric;
LARGEPRIMES l.57–60 relabels freely). Proved here for the two transpositions `(A B)`, `(B C)`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem isTranslate_symm {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : IsTranslate Y X := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨-t, ?_⟩
  rw [Finset.image_image]
  have : ((fun y => y + -t) ∘ fun y => y + t) = id := by funext y; simp
  rw [this, Finset.image_id]

theorem isTranslate_comm {X Y : Finset (ZMod p)} : IsTranslate X Y ↔ IsTranslate Y X :=
  ⟨isTranslate_symm, isTranslate_symm⟩

theorem delta_swap (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z = delta r X Z Y := by
  unfold delta
  congr 1
  apply propext
  constructor
  · rintro (⟨h0, h | h⟩ | ⟨h2, h, hy, hz⟩)
    · exact Or.inl ⟨h0, Or.inr h⟩
    · exact Or.inl ⟨h0, Or.inl h⟩
    · exact Or.inr ⟨h2, isTranslate_symm h, hz, hy⟩
  · rintro (⟨h0, h | h⟩ | ⟨h2, h, hy, hz⟩)
    · exact Or.inl ⟨h0, Or.inr h⟩
    · exact Or.inl ⟨h0, Or.inl h⟩
    · exact Or.inr ⟨h2, isTranslate_symm h, hz, hy⟩

omit [Fact p.Prime] in
theorem trioR_swap12 (A B C : Finset (ZMod p)) : trioR B A C = trioR A B C := by
  unfold trioR; ring

omit [Fact p.Prime] in
theorem trioR_swap23 (A B C : Finset (ZMod p)) : trioR A C B = trioR A B C := by
  unfold trioR; ring

theorem avoids_swap12 {A B C : Finset (ZMod p)} (h : Avoids A B C) : Avoids B A C := by
  intro b hb a ha c hc; rw [add_comm b a]; exact h a ha b hb c hc

theorem avoids_swap23 {A B C : Finset (ZMod p)} (h : Avoids A B C) : Avoids A C B := by
  intro a ha c hc b hb; rw [add_assoc, add_comm c b, ← add_assoc]; exact h a ha b hb c hc

theorem admissible_swap12 {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B A C := by
  obtain ⟨hA, hB, hC, hav, h1, h2, h3⟩ := h
  refine ⟨hB, hA, hC, avoids_swap12 hav, ?_, ?_, ?_⟩ <;> rw [trioR_swap12]
  · exact h2
  · exact h1
  · rw [delta_swap]; exact h3

theorem admissible_swap23 {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible A C B := by
  obtain ⟨hA, hB, hC, hav, h1, h2, h3⟩ := h
  refine ⟨hA, hC, hB, avoids_swap23 hav, ?_, ?_, ?_⟩ <;> rw [trioR_swap23]
  · rw [delta_swap]; exact h1
  · exact h3
  · exact h2

theorem solved_swap12 {r : ℤ} {A B C : Finset (ZMod p)} (h : Solved r A B C) : Solved r B A C := by
  obtain ⟨d, hd, h1, h2, h3⟩ := h; exact ⟨d, hd, h2, h1, h3⟩

theorem solved_swap23 {r : ℤ} {A B C : Finset (ZMod p)} (h : Solved r A B C) : Solved r A C B := by
  obtain ⟨d, hd, h1, h2, h3⟩ := h; exact ⟨d, hd, h1, h3, h2⟩

theorem bad_swap12 {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B A C :=
  ⟨admissible_swap12 h.1, fun hs => h.2 (by rw [← trioR_swap12]; exact solved_swap12 hs)⟩

theorem bad_swap23 {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad A C B :=
  ⟨admissible_swap23 h.1, fun hs => h.2 (by rw [← trioR_swap23]; exact solved_swap23 hs)⟩

theorem extremal_swap12 {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B A C where
  bad := bad_swap12 h.bad
  least := fun S U V hb => by rw [trioR_swap12]; exact h.least S U V hb
  greatest := fun S U V hb hr => by
    have := h.greatest S U V hb (by rw [hr, trioR_swap12])
    unfold squares at *; linarith

theorem extremal_swap23 {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal A C B where
  bad := bad_swap23 h.bad
  least := fun S U V hb => by rw [trioR_swap23]; exact h.least S U V hb
  greatest := fun S U V hb hr => by
    have := h.greatest S U V hb (by rw [hr, trioR_swap23])
    unfold squares at *; linarith

/-- Rotation `(A, B, C) ↦ (B, C, A)`. -/
theorem extremal_rot {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B C A :=
  extremal_swap23 (extremal_swap12 h)

/-- Any two of the three sides, in either order, are the last two sides of an extremal failure. -/
theorem extremal_pair {A B C : Finset (ZMod p)} (h : Extremal A B C) (i j : Fin 3) (hij : i ≠ j) :
    ∃ k, Extremal (side A B C k) (side A B C i) (side A B C j) := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact ⟨2, by simpa [side] using extremal_rot (extremal_rot h)⟩
  · exact ⟨1, by simpa [side] using extremal_swap23 (extremal_rot h)⟩
  · exact ⟨2, by simpa [side] using extremal_swap23 (extremal_rot (extremal_rot h))⟩
  · exact ⟨0, by simpa [side] using h⟩
  · exact ⟨1, by simpa [side] using extremal_rot h⟩
  · exact ⟨0, by simpa [side] using extremal_swap23 h⟩

end BridgePlan.HalfA

-- ===== Diams =====

/-!
# 2.4 (LARGEPRIMES l.208–210): all half-turn diameters are `p/2 + o(p)`

From 1.5(c) (`diam_pair'`, block B1), taken here as the hypothesis `DiamPairStmt` with
exactly the specified statement; `halfTurn_diams_proved` is the specified statement 2.4.
-/

open Finset Filter

namespace BridgePlan.HalfA

open LowDensity

/-- The specified statement 1.5(c) `diam_pair'` (`Extremal/Covers.lean`), as a `Prop`. -/
def DiamPairStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → ∀ d : ZMod p, d ≠ 0 →
    ∀ n m : ℕ, DiamLE d B n → DiamLE d C m → p ≤ n + m

/-- Two sides of an extremal failure in any order: `p ≤ n + m`. -/
theorem diam_pair_any (hdp : DiamPairStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (h : Extremal A B C) (i j : Fin 3) (hij : i ≠ j) (d : ZMod p) (hd : d ≠ 0) (n m : ℕ)
    (hi : DiamLE d (side A B C i) n) (hj : DiamLE d (side A B C j) m) : p ≤ n + m := by
  obtain ⟨k, hk⟩ := extremal_pair h i j hij
  exact hdp p _ _ _ hk d hd n m hi hj

/-- **2.4** (`halfTurn_diams`), from 1.5(c). -/
theorem halfTurn_diams_proved (hdp : DiamPairStmt) (F : FailSeq) (d : (n : ℕ) → ZMod (F.p n))
    (hd : ∀ᶠ n in Uf, d n ≠ 0)
    (h : ∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3,
      DiamLE (d n) (F.X i n) ⌊((1 : ℝ) / 2 + ε) * F.p n⌋₊) :
    ∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3, ∀ m : ℕ, DiamLE (d n) (F.X i n) m →
      ((1 : ℝ) / 2 - ε) * F.p n ≤ m := by
  intro ε hε
  filter_upwards [h ε hε, hd] with n hn hdn
  intro i m hm
  have := F.fact n
  obtain ⟨j, hij⟩ : ∃ j : Fin 3, j ≠ i := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have key := diam_pair_any hdp (F.extremal n) j i hij (d n) hdn _ m (hn j) hm
  have hfl : (⌊((1 : ℝ) / 2 + ε) * F.p n⌋₊ : ℝ) ≤ ((1 : ℝ) / 2 + ε) * F.p n :=
    Nat.floor_le (by positivity)
  have : (F.p n : ℝ) ≤ ⌊((1 : ℝ) / 2 + ε) * F.p n⌋₊ + m := by exact_mod_cast key
  linarith

end BridgePlan.HalfA

-- ===== FiniteForm =====

/-!
# 2.0 ⇒ 2.0F (`halfTurnFinite_of_seq`)

If the finite form fails, the counterexamples for `κ = 1/(k+1)` at primes beyond the previous one,
with sides sorted by size, form a `FailSeq` with `HalfTurn`.
-/

open Finset Filter

namespace BridgePlan.HalfA

open LowDensity

theorem diamLE_mono {p : ℕ} {d : ZMod p} {X : Finset (ZMod p)} {n m : ℕ} (h : DiamLE d X n)
    (hnm : n ≤ m) : DiamLE d X m := by
  obtain ⟨a, k, hk, hX⟩ := h
  exact ⟨a, k, by push_cast at hk ⊢; omega, hX⟩

/-- Sorting the sides of an extremal failure by size. -/
theorem extremal_sort {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    ∃ A' B' C' : Finset (ZMod p), Extremal A' B' C' ∧ A'.card ≤ B'.card ∧ B'.card ≤ C'.card ∧
      ∀ i, ∃ j, side A' B' C' i = side A B C j := by
  rcases le_total A.card B.card with hab | hba
  · rcases le_total B.card C.card with hbc | hcb
    · exact ⟨A, B, C, h, hab, hbc, fun i => ⟨i, rfl⟩⟩
    · rcases le_total A.card C.card with hac | hca
      · refine ⟨A, C, B, extremal_swap23 h, hac, hcb, fun i => ?_⟩
        fin_cases i
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
      · refine ⟨C, A, B, extremal_rot (extremal_rot h), hca, hab, fun i => ?_⟩
        fin_cases i
        exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  · rcases le_total A.card C.card with hac | hca
    · refine ⟨B, A, C, extremal_swap12 h, hba, hac, fun i => ?_⟩
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩]
    · rcases le_total B.card C.card with hbc | hcb
      · refine ⟨B, C, A, extremal_rot h, hbc, hca, fun i => ?_⟩
        fin_cases i
        exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩]
      · refine ⟨C, B, A, extremal_swap23 (extremal_rot (extremal_rot h)), hcb, hba, fun i => ?_⟩
        fin_cases i
        exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]

/-- A sorted counterexample to the finite form with `κ = 1/(k+1)` at a prime `≥ P`. -/
structure Wit (k P : ℕ) where
  p : ℕ
  hp : p.Prime
  ge : P ≤ p
  A : Finset (ZMod p)
  B : Finset (ZMod p)
  C : Finset (ZMod p)
  ext : @Extremal p ⟨hp⟩ A B C
  ab : A.card ≤ B.card
  bc : B.card ≤ C.card
  d : ZMod p
  hd : d ≠ 0
  diam : ∀ i, DiamLE d (side A B C i) ⌊((1 : ℝ) / 2 + 1 / ((k : ℝ) + 1)) * p⌋₊

theorem wit_nonempty (hne : ¬ HalfTurnFinite) (k P : ℕ) : Nonempty (Wit k P) := by
  by_contra hc
  apply hne
  refine ⟨1 / ((k : ℝ) + 1), by positivity, P, fun p _ hP A B C hext d hd hdiam => hc ?_⟩
  obtain ⟨h1, h2, h3⟩ := hdiam
  obtain ⟨A', B', C', hext', hab, hbc, hs⟩ := extremal_sort hext
  refine ⟨p, Fact.out, hP, A', B', C', hext', hab, hbc, d, hd, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hs i
  rw [hj]
  fin_cases j
  exacts [h1, h2, h3]

section Seq

variable (hW : ∀ k P : ℕ, Nonempty (Wit k P))

/-- The chosen witnesses. -/
noncomputable def wit (k P : ℕ) : Wit k P := Classical.choice (hW k P)

/-- Lower bounds for the primes, increasing. -/
noncomputable def bnd : ℕ → ℕ
  | 0 => 0
  | n + 1 => (wit hW n (bnd n)).p + 1

/-- The sequence of failures. -/
noncomputable def failSeqOf : FailSeq where
  p n := (wit hW n (bnd hW n)).p
  fact n := ⟨(wit hW n (bnd hW n)).hp⟩
  mono := strictMono_nat_of_lt_succ fun n => (wit hW (n + 1) (bnd hW (n + 1))).ge
  A n := (wit hW n (bnd hW n)).A
  B n := (wit hW n (bnd hW n)).B
  C n := (wit hW n (bnd hW n)).C
  extremal n := (wit hW n (bnd hW n)).ext
  sortedAB n := (wit hW n (bnd hW n)).ab
  sortedBC n := (wit hW n (bnd hW n)).bc

theorem halfTurn_failSeqOf : HalfTurn (failSeqOf hW) := by
  refine ⟨fun n => (wit hW n (bnd hW n)).d, Eventually.of_forall fun n => (wit hW n (bnd hW n)).hd,
    fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hev : ∀ᶠ n in Uf, N ≤ n := Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
  filter_upwards [hev] with n hn i
  refine diamLE_mono ((wit hW n (bnd hW n)).diam i) (Nat.floor_mono ?_)
  have hp : (0 : ℝ) ≤ (wit hW n (bnd hW n)).p := Nat.cast_nonneg _
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hn 1
  show ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) * _ ≤ ((1 : ℝ) / 2 + ε) * _
  apply mul_le_mul_of_nonneg_right _ hp
  linarith

end Seq

/-- **2.0 ⇒ 2.0F** (`halfTurnFinite_of_seq`). -/
theorem halfTurnFinite_of_seq_proved (h : ∀ F : FailSeq, ¬ HalfTurn F) : HalfTurnFinite := by
  by_contra hne
  exact h _ (halfTurn_failSeqOf (wit_nonempty hne))

end BridgePlan.HalfA

-- ===== TipsOne =====

/-!
# TIPS (1) on all intervals (Lemma T) and the pair bound of LIMITFORMS l.19–21

Roles: `X = S 0`,
`Y = S 1`, `Z = S 2`; other roles by `LiftCfg.rot`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} (c : LiftCfg p)

/-- Rotation of the roles: `S' i = S (i + 1)`. -/
def rot : LiftCfg p where
  S i := c.S (i + 1)
  L i := c.L (i + 1)
  q := c.q
  sub i := c.sub (i + 1)
  zero_mem i := c.zero_mem (i + 1)
  L_mem i := c.L_mem (i + 1)
  L_lt i := c.L_lt (i + 1)
  avoid x hx y hy z hz := by
    have := c.avoid z hz x hx y hy
    rwa [show z + x + y - c.q = x + y + z - c.q by ring] at this

/-- Normalized lift `q mod p`. -/
def normq : LiftCfg p where
  S := c.S
  L := c.L
  q := c.q % p
  sub := c.sub
  zero_mem := c.zero_mem
  L_mem := c.L_mem
  L_lt := c.L_lt
  avoid x hx y hy z hz h := by
    apply c.avoid x hx y hy z hz
    have h2 : (p : ℤ) ∣ c.q - c.q % p := by
      rw [Int.emod_def]; simp
    have := dvd_sub h h2
    rwa [show x + y + z - c.q % ↑p - (c.q - c.q % ↑p) = x + y + z - c.q by ring] at this

/-- Holes of `S` in `[a, b]` (positions outside `S` count, also outside `[0, L]`). -/
def holes (S : Finset ℤ) (a b : ℤ) : ℕ := ((Icc a b).filter (· ∉ S)).card

/-- `q' = P − q`, the lift seen from the other end. -/
def q' : ℤ := c.P - c.q

/-- Low reflection slack of the pair `(Y, Z)` in `[0, q]`. -/
def sigma0 : ℤ := c.q + 1 - ((c.S 1).filter (· ≤ c.q)).card - ((c.S 2).filter (· ≤ c.q)).card

/-- High reflection slack of the pair `(Y, Z)` in `[0, q']` (reversed coordinates). -/
def sigma1 : ℤ := c.q' + 1 - ((c.S 1).filter (c.L 1 - c.q' ≤ ·)).card -
  ((c.S 2).filter (c.L 2 - c.q' ≤ ·)).card

theorem avoid_low {y z : ℤ} (hy : y ∈ c.S 1) (hz : z ∈ c.S 2) : y + z ≠ c.q := by
  intro h; apply c.avoid 0 (c.zero_mem 0) y hy z hz; rw [show 0 + y + z - c.q = 0 by omega]; simp

theorem avoid_high {y z : ℤ} (hy : y ∈ c.S 1) (hz : z ∈ c.S 2) : y + z ≠ c.q + p - c.L 0 := by
  intro h; apply c.avoid _ (c.L_mem 0) y hy z hz; rw [show c.L 0 + y + z - c.q = p by omega]

theorem sigma0_nonneg (hq : 0 ≤ c.q) : 0 ≤ c.sigma0 := by
  have := disj_count (c.S 1) (c.S 2) c.q hq (fun y hy => (c.sub 1 y hy).1)
    (fun z hz => (c.sub 2 z hz).1) (fun y hy z hz => c.avoid_low hy hz)
  unfold sigma0; omega

theorem sigma1_nonneg (hq : 0 ≤ c.q') : 0 ≤ c.sigma1 := by
  have := disj_count ((c.S 1).image (fun y => c.L 1 - y)) ((c.S 2).image (fun z => c.L 2 - z)) c.q' hq
    (by intro y hy; simp only [mem_image] at hy; obtain ⟨y, hy, rfl⟩ := hy
        have := c.sub 1 y hy; omega)
    (by intro z hz; simp only [mem_image] at hz; obtain ⟨z, hz, rfl⟩ := hz
        have := c.sub 2 z hz; omega)
    (by intro y hy z hz; simp only [mem_image] at hy hz
        obtain ⟨y, hy, rfl⟩ := hy; obtain ⟨z, hz, rfl⟩ := hz
        intro h; apply c.avoid_high hy hz; unfold q' P at h; omega)
  rw [card_filter_reflect, card_filter_reflect] at this
  unfold sigma1; omega

/-- **Lemma T** (TIPS (1)): for `D 1, D 2 ≥ 0` (any `q`; the slacks are `≥ 0` when
`0 ≤ q ≤ P`, `sigma0_nonneg`, `sigma1_nonneg`),
`E_X = h_Y + h_Z − σ₀ − σ₁` with the strips `[q − D 1, q]` for `Y` and `[q − D 2, q]` for `Z`. -/
theorem tips_one (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) :
    c.E 0 = (holes (c.S 1) (c.q - c.D 1) c.q : ℤ) + holes (c.S 2) (c.q - c.D 2) c.q
      - c.sigma0 - c.sigma1 := by
  have e1 : c.L 1 - c.q' = c.q - c.D 1 := by unfold q' D; ring
  have e2 : c.L 2 - c.q' = c.q - c.D 2 := by unfold q' D; ring
  have w1 := window_count (c.S 1) (c.q - c.D 1) c.q (by omega)
  have w2 := window_count (c.S 2) (c.q - c.D 2) c.q (by omega)
  have s1 := strip_count (c.S 1) (c.q - c.D 1) c.q (by omega)
  have s2 := strip_count (c.S 2) (c.q - c.D 2) c.q (by omega)
  unfold holes; unfold sigma0 sigma1; rw [e1, e2]
  unfold E r sz
  unfold D at s1 s2 w1 w2 ⊢; unfold q'; unfold P at *
  omega

end LiftCfg

/-- The pair bound for the pair `(S 1, S 2)` (LIMITFORMS l.19–21, both cases `q ≤ P`, `q > P`). -/
theorem pair_size (p : ℕ) (c : LiftCfg p) (δ : ℤ) (hq0 : 0 ≤ c.q) (hqp : c.q < p) (hD : ∀ i, 0 ≤ c.D i)
    (hδ : ∀ i, |2 * c.L i - p| ≤ δ) : 2 * (c.sz 1 + c.sz 2) ≤ p + 8 * δ + 4 := by
  have h0 := abs_le.1 (hδ 0); have h1 := abs_le.1 (hδ 1); have h2 := abs_le.1 (hδ 2)
  have hD0 := hD 0
  have hD0' : 0 ≤ c.L 1 + c.L 2 - p := by unfold LiftCfg.D LiftCfg.P at hD0; omega
  rcases le_or_gt c.q c.P with hqP | hqP
  · -- interior: Lemma T
    have hD1 := hD 1
    have hD2 := hD 2
    have hT := c.tips_one hD1 hD2
    have s0 := c.sigma0_nonneg hq0
    have s1 := c.sigma1_nonneg (by unfold LiftCfg.q'; omega)
    have k1 := holes_le (c.S 1) (c.q - c.D 1) c.q (by omega)
    have k2 := holes_le (c.S 2) (c.q - c.D 2) c.q (by omega)
    unfold LiftCfg.holes at hT
    unfold LiftCfg.E LiftCfg.r at hT
    unfold LiftCfg.D LiftCfg.P at *
    omega
  · -- exterior: windows `[0, q − L 0]` and the reflected `[0, L 1 + L 2 − q]`
    have hA : 0 ≤ c.q - c.L 0 := by unfold LiftCfg.P at hqP; omega
    have lo := disj_count (c.S 1) (c.S 2) (c.q - c.L 0) hA (fun y hy => (c.sub 1 y hy).1)
      (fun z hz => (c.sub 2 z hz).1)
      (fun y hy z hz h => c.avoid _ (c.L_mem 0) y hy z hz (by rw [show c.L 0 + y + z - c.q = 0 by omega]; simp))
    have hi := disj_count ((c.S 1).image (fun y => c.L 1 - y)) ((c.S 2).image (fun z => c.L 2 - z))
      (c.L 1 + c.L 2 - c.q) (by omega)
      (by intro y hy; simp only [mem_image] at hy; obtain ⟨y, hy, rfl⟩ := hy
          have := c.sub 1 y hy; omega)
      (by intro z hz; simp only [mem_image] at hz; obtain ⟨z, hz, rfl⟩ := hz
          have := c.sub 2 z hz; omega)
      (by intro y hy z hz; simp only [mem_image] at hy hz
          obtain ⟨y, hy, rfl⟩ := hy; obtain ⟨z, hz, rfl⟩ := hz
          intro h; exact c.avoid_low hy hz (by omega))
    rw [card_filter_reflect, card_filter_reflect] at hi
    have t1 := three_piece (c.S 1) (c.L 1 - (c.L 1 + c.L 2 - c.q)) (c.q - c.L 0)
    have t2 := three_piece (c.S 2) (c.L 2 - (c.L 1 + c.L 2 - c.q)) (c.q - c.L 0)
    have u1 : ((c.L 1 - (c.L 1 + c.L 2 - c.q) - (c.q - c.L 0) - 1).toNat : ℤ) ≤ δ := by omega
    have u2 : ((c.L 2 - (c.L 1 + c.L 2 - c.q) - (c.q - c.L 0) - 1).toNat : ℤ) ≤ δ := by omega
    unfold LiftCfg.sz
    omega

/-- `PairSizeStmt` holds. -/
theorem pairSize_proved : PairSizeStmt := pair_size

end BridgePlan.HalfA

-- ===== Sizes =====

/-!
# Sizes `p/4 + O(δ)` (LIMITFORMS l.21; LARGEPRIMES l.215–217)

For a lift of an extremal failure: sizes and `r` are those of the sides; all `D i ≥ 0` by 1.5(c)
(`DiamPairStmt`); the pair bound on the three pairs and `|X| ≥ r + 3` give `|4|S_i| − p| ≤ 32δ + 7`.
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ} [Fact p.Prime] (c : LiftCfg p)

omit [Fact p.Prime] in
theorem L_nonneg (i : Fin 3) : 0 ≤ c.L i := (c.sub i 0 (c.zero_mem i)).2

theorem card_of_lift {X : Fin 3 → Finset (ZMod p)} (hc : c.IsLiftOf X) (i : Fin 3) :
    (X i).card = (c.S i).card := by
  obtain ⟨d, hd, t, hX, -⟩ := hc
  rw [hX i]
  apply card_image_of_injOn
  intro z hz z' hz' h
  simp only at h
  have h1 : (z : ZMod p) = z' := mul_left_cancel₀ hd (add_right_cancel h)
  rw [ZMod.intCast_eq_intCast_iff'] at h1
  have := c.sub i z hz; have := c.sub i z' hz'; have := c.L_lt i
  rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1

theorem diamLE_of_lift {X : Fin 3 → Finset (ZMod p)} (hc : c.IsLiftOf X) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ i, DiamLE d (X i) (c.L i).toNat := by
  obtain ⟨d, hd, t, hX, -⟩ := hc
  refine ⟨d, hd, fun i => ⟨t i, (c.L i).toNat + 1, by push_cast; omega, ?_⟩⟩
  rw [hX i]
  intro x hx
  simp only [mem_image, mem_range] at hx ⊢
  obtain ⟨z, hz, rfl⟩ := hx
  have := c.sub i z hz
  refine ⟨z.toNat, by omega, ?_⟩
  have : ((z.toNat : ℕ) : ZMod p) = (z : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [this]; ring

theorem D_nonneg_of_lift (hdp : DiamPairStmt) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) (i : Fin 3) : 0 ≤ c.D i := by
  obtain ⟨d, hd, hD⟩ := c.diamLE_of_lift hc
  have hL := c.L_nonneg
  have key : ∀ j k : Fin 3, j ≠ k → (p : ℤ) ≤ c.L j + c.L k := by
    intro j k hjk
    have := diam_pair_any hdp h j k hjk d hd _ _ (hD j) (hD k)
    have h1 := hL j; have h2 := hL k
    omega
  unfold D P
  fin_cases i
  · have := key 1 2 (by decide); simp; omega
  · have := key 0 2 (by decide); simp; omega
  · have := key 0 1 (by decide); simp; omega

theorem r_of_lift {A B C : Finset (ZMod p)} (hc : c.IsLiftOf (side A B C)) :
    c.r = trioR A B C := by
  have h0 := c.card_of_lift hc 0; have h1 := c.card_of_lift hc 1; have h2 := c.card_of_lift hc 2
  simp only [side] at h0 h1 h2
  unfold r sz trioR; rw [h0, h1, h2]

theorem size_ge_of_lift {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) (i : Fin 3) : c.r + 3 ≤ c.sz i := by
  have hr := c.r_of_lift hc
  have hci := c.card_of_lift hc i
  obtain ⟨-, -, -, -, hA, hB, hC⟩ := h.bad.1
  have dnn : ∀ (r : ℤ) (X Y Z : Finset (ZMod p)), 0 ≤ delta r X Y Z := by
    intro r X Y Z; unfold delta; split_ifs <;> norm_num
  unfold sz; rw [← hci, hr]
  fin_cases i
  · have := dnn (trioR A B C) A B C; simp [side]; linarith
  · have := dnn (trioR A B C) B A C; simp [side]; linarith
  · have := dnn (trioR A B C) C A B; simp [side]; linarith

end LiftCfg

/-- **Sizes** (`SizesStmt`), from 1.5(c). -/
theorem sizes_proved (hdp : DiamPairStmt) : SizesStmt := by
  intro p _ A B C c δ h hc hδ
  have hD := c.D_nonneg_of_lift hdp h hc
  have hge := c.size_ge_of_lift h hc
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set c0 := c.normq
  have hq0 : 0 ≤ c0.q := Int.emod_nonneg _ (by omega)
  have hqp : c0.q < p := Int.emod_lt_of_pos _ hp
  -- the three pairs
  have hP12 := pair_size p c0 δ hq0 hqp hD hδ
  have hP20 := pair_size p c0.rot δ hq0 hqp
    (by intro i; have := hD (i + 1); unfold LiftCfg.D LiftCfg.P at this ⊢
        simp only [LiftCfg.rot, c0, LiftCfg.normq] at this ⊢
        fin_cases i <;> simp at this ⊢ <;> linarith)
    (fun i => hδ (i + 1))
  have hP01 := pair_size p c0.rot.rot δ hq0 hqp
    (by intro i; have := hD (i + 1 + 1); unfold LiftCfg.D LiftCfg.P at this ⊢
        simp only [LiftCfg.rot, c0, LiftCfg.normq] at this ⊢
        fin_cases i <;> simp at this ⊢ <;> linarith)
    (fun i => hδ (i + 1 + 1))
  simp only [LiftCfg.sz, LiftCfg.rot, c0, LiftCfg.normq] at hP12 hP20 hP01
  have g0 := hge 0; have g1 := hge 1; have g2 := hge 2
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0)
  unfold LiftCfg.r LiftCfg.sz at g0 g1 g2
  intro i
  rw [abs_le]
  fin_cases i <;> simp [LiftCfg.sz] <;> constructor <;> norm_num at hP20 hP01 <;> omega

end BridgePlan.HalfA

-- ===== Lift =====

/-!
# Lifting three common-direction covers (LARGEPRIMES l.208–209: "shorten to occupied endpoints")

Three nonempty zero-avoiding sides with `d`-covers of diameters `n i < p` have a lifted trio
(`LiftCfg`) with `L i ≤ n i`, in the same direction `d`.
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Shortening one cover: a nonempty `X ⊆ {a + k d : k < m}` is `d • S + t` with `S ⊆ [0, L]`,
`0, L ∈ S`, `L < m`. -/
theorem shorten (X : Finset (ZMod p)) (hX : X.Nonempty) (d a : ZMod p) (m : ℕ)
    (hcov : X ⊆ (range m).image (fun k : ℕ => a + (k : ZMod p) * d)) :
    ∃ (S : Finset ℤ) (L : ℤ) (t : ZMod p), (∀ x ∈ S, 0 ≤ x ∧ x ≤ L) ∧ 0 ∈ S ∧ L ∈ S ∧ L < m ∧
      X = S.image (fun z : ℤ => d * (z : ZMod p) + t) := by
  classical
  set T := (range m).filter (fun k : ℕ => a + (k : ZMod p) * d ∈ X) with hT
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨k, hk, rfl⟩ := mem_image.1 (hcov hx)
    exact ⟨k, mem_filter.2 ⟨hk, hx⟩⟩
  set k0 := T.min' hTne
  set k1 := T.max' hTne
  have hk0 : k0 ∈ T := T.min'_mem hTne
  have hk1 : k1 ∈ T := T.max'_mem hTne
  refine ⟨T.image (fun k : ℕ => (k : ℤ) - k0), (k1 : ℤ) - k0, a + (k0 : ZMod p) * d, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    have := T.min'_le k hk; have := T.le_max' k hk
    constructor <;> omega
  · exact mem_image.2 ⟨k0, hk0, by ring⟩
  · exact mem_image.2 ⟨k1, hk1, rfl⟩
  · have := (mem_filter.1 hk1).1; rw [mem_range] at this; omega
  · ext x
    simp only [mem_image, hT, mem_filter, mem_range]
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := mem_image.1 (hcov hx)
      refine ⟨(k : ℤ) - k0, ⟨k, ⟨mem_range.1 hk, hx⟩, rfl⟩, ?_⟩
      push_cast; ring
    · rintro ⟨z, ⟨k, ⟨_, hk⟩, rfl⟩, rfl⟩
      convert hk using 1
      push_cast; ring

/-- **Lift** of three sides with common-direction covers. -/
theorem exists_lift (X : Fin 3 → Finset (ZMod p)) (hne : ∀ i, (X i).Nonempty)
    (hav : Avoids (X 0) (X 1) (X 2)) (d : ZMod p) (hd : d ≠ 0) (n : Fin 3 → ℕ) (hn : ∀ i, n i < p)
    (hX : ∀ i, DiamLE d (X i) (n i)) :
    ∃ c : LiftCfg p, c.IsLiftOf X ∧ (∀ i, c.L i ≤ n i) ∧ ∀ i, DiamLE d (X i) (c.L i).toNat := by
  have hs : ∀ i, ∃ (S : Finset ℤ) (L : ℤ) (t : ZMod p), (∀ x ∈ S, 0 ≤ x ∧ x ≤ L) ∧ 0 ∈ S ∧ L ∈ S ∧
      L ≤ n i ∧ X i = S.image (fun z : ℤ => d * (z : ZMod p) + t) := by
    intro i
    obtain ⟨a, m, hm, hcov⟩ := hX i
    obtain ⟨S, L, t, h1, h2, h3, h4, h5⟩ := shorten (X i) (hne i) d a m hcov
    exact ⟨S, L, t, h1, h2, h3, by push_cast at hm; omega, h5⟩
  choose S L t h1 h2 h3 h4 h5 using hs
  set st := t 0 + t 1 + t 2
  set q : ℤ := ((-st * d⁻¹ : ZMod p).val : ℤ)
  have hqv : (q : ZMod p) = -st * d⁻¹ := by
    simp only [q, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hq : (q : ZMod p) * d + t 0 + t 1 + t 2 = 0 := by
    rw [hqv, mul_assoc, inv_mul_cancel₀ hd]; simp only [st]; ring
  have hLlt : ∀ i, L i < p := fun i => by have := h4 i; have := hn i; omega
  have havq : ∀ x ∈ S 0, ∀ y ∈ S 1, ∀ z ∈ S 2, ¬ ((p : ℤ) ∣ x + y + z - q) := by
    intro x hx y hy z hz hdiv
    have hz0 : ((x + y + z - q : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdiv
    apply hav (d * x + t 0) (by rw [h5 0]; exact mem_image_of_mem _ hx)
      (d * y + t 1) (by rw [h5 1]; exact mem_image_of_mem _ hy)
      (d * z + t 2) (by rw [h5 2]; exact mem_image_of_mem _ hz)
    push_cast at hz0
    have : (x : ZMod p) + y + z = q := by linear_combination hz0
    linear_combination d * this + hq
  refine ⟨⟨S, L, q, h1, h2, h3, hLlt, havq⟩, ⟨d, hd, t, h5, hq⟩, h4, ?_⟩
  intro i
  refine ⟨t i, (L i).toNat + 1, by push_cast; omega, ?_⟩
  rw [h5 i]
  intro x hx
  simp only [mem_image, mem_range] at hx ⊢
  obtain ⟨z, hz, rfl⟩ := hx
  have := h1 i z hz
  refine ⟨z.toNat, by omega, ?_⟩
  have : ((z.toNat : ℕ) : ZMod p) = (z : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [this]; ring

end BridgePlan.HalfA

-- ===== HalfTurnSizes =====

/-!
# 2.5, first part (`halfTurn_sizes`; LARGEPRIMES l.215–217)

Under `HalfTurn`, all sizes are `p/4 + o(p)`: lift the three covers (`exists_lift`), use 2.4 for the
lower bounds of the diameters and the finite size bound `SizesStmt`. Uses 1.5(c) (`DiamPairStmt`).
-/

open Finset Filter Topology

namespace BridgePlan.HalfA

open LowDensity

/-- **2.5** (sizes): `halfTurn_sizes`, from 1.5(c). -/
theorem halfTurn_sizes_proved (hdp : DiamPairStmt) (F : FailSeq) (h : HalfTurn F) :
    ∀ i : Fin 3, Tendsto (fun n => ((F.X i n).card : ℝ) / F.p n) Uf (𝓝 (1 / 4)) := by
  obtain ⟨d, hd, hdiam⟩ := h
  have hlow := halfTurn_diams_proved hdp F d hd hdiam
  intro i
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε := min (η / 32) (1 / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ η / 32 := min_le_left _ _
  have hε2 : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (7 / η)
  have hev : ∀ᶠ n in Uf, N ≤ n := Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
  filter_upwards [hdiam ε hε, hlow ε hε, hd, hev] with n h1 h2 h3 h4
  have := F.fact n
  set p := F.p n with hpdef
  have hpN : N ≤ p := le_trans h4 (F.mono.id_le n)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpη : 7 / η < p := lt_of_lt_of_le hN (by exact_mod_cast hpN)
  obtain ⟨hA, hB, hC, hav, -⟩ := (F.extremal n).bad.1
  have hne : ∀ j, (F.X j n).Nonempty := by
    intro j; fin_cases j
    exacts [hA, hB, hC]
  have hlt : ∀ j : Fin 3, ⌊((1 : ℝ) / 2 + ε) * p⌋₊ < p := by
    intro j
    apply (Nat.floor_lt (by positivity)).2
    nlinarith
  obtain ⟨c, hc, hLle, hLd⟩ := exists_lift (fun j => F.X j n) hne hav (d n) h3
    (fun _ => ⌊((1 : ℝ) / 2 + ε) * p⌋₊) hlt h1
  -- `|2 L j − p| ≤ δ` with `δ = ⌊2εp⌋`
  set δ : ℤ := (⌊2 * ε * p⌋₊ : ℤ)
  have hδ : ∀ j, |2 * c.L j - p| ≤ δ := by
    intro j
    have hL0 := c.L_nonneg j
    have up : (c.L j : ℝ) ≤ ((1 : ℝ) / 2 + ε) * p := by
      have := hLle j
      have h' : ((⌊((1 : ℝ) / 2 + ε) * p⌋₊ : ℤ) : ℝ) ≤ ((1 : ℝ) / 2 + ε) * p := by
        push_cast; exact Nat.floor_le (by positivity)
      calc (c.L j : ℝ) ≤ ((⌊((1 : ℝ) / 2 + ε) * p⌋₊ : ℤ) : ℝ) := by exact_mod_cast this
        _ ≤ _ := h'
    have lo : ((1 : ℝ) / 2 - ε) * p ≤ c.L j := by
      have := h2 j (c.L j).toNat (hLd j)
      rwa [show (((c.L j).toNat : ℕ) : ℝ) = (c.L j : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hL0]] at this
    have hb : |(2 * c.L j - p : ℤ)| ≤ (⌊2 * ε * p⌋₊ : ℤ) := by
      have hr : |((2 * c.L j - p : ℤ) : ℝ)| ≤ 2 * ε * p := by
        push_cast; rw [abs_le]; constructor <;> linarith
      have hcast : (((|(2 * c.L j - p : ℤ)|) : ℤ) : ℝ) ≤ 2 * ε * p := by rw [Int.cast_abs]; exact hr
      have h0 : (0 : ℤ) ≤ |(2 * c.L j - p : ℤ)| := abs_nonneg _
      have : (|(2 * c.L j - p : ℤ)|).toNat ≤ ⌊2 * ε * p⌋₊ := by
        apply Nat.le_floor
        rw [show (((|(2 * c.L j - p : ℤ)|).toNat : ℕ) : ℝ) = ((|(2 * c.L j - p : ℤ)| : ℤ) : ℝ) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]]
        exact hcast
      omega
    exact hb
  have hS := sizes_proved hdp p (F.A n) (F.B n) (F.C n) c δ (F.extremal n) hc hδ i
  have hcard : (F.X i n).card = (c.S i).card := c.card_of_lift hc i
  have hδr : (δ : ℝ) ≤ 2 * ε * p := by
    simp only [δ]; push_cast; exact Nat.floor_le (by positivity)
  have hSr : |4 * ((F.X i n).card : ℝ) - p| ≤ 32 * δ + 7 := by
    rw [hcard]
    have : |((4 * c.sz i - p : ℤ) : ℝ)| ≤ ((32 * δ + 7 : ℤ) : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast hS
    simpa [LiftCfg.sz] using this
  rw [Real.dist_eq]
  have key : |((F.X i n).card : ℝ) / p - 1 / 4| = |4 * ((F.X i n).card : ℝ) - p| / (4 * p) := by
    rw [show ((F.X i n).card : ℝ) / p - 1 / 4 = (4 * ((F.X i n).card : ℝ) - p) / (4 * p) by
      field_simp]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * p)]
  rw [key, div_lt_iff₀ (by positivity)]
  have h7 : 7 < η * p := by rwa [div_lt_iff₀ hη, mul_comm] at hpη
  nlinarith

end BridgePlan.HalfA

-- ===== StripCharge =====

/-!
# The strip charge (Lemma S (a); LIMITFORMS l.29–30; TIPS (2); SMOOTH l.37–38)

For `0 ≤ q ≤ L_Y`, all `D ≥ 0` and `q' > D_XY + D_XZ`: `E_X ≤ |V_Y ∩ [0, D_XY]| + |V_Z ∩ [0, D_XZ]|`,
`V = L − S` the upper deficits. Roles `X = S 0`, `Y = S 1`, `Z = S 2`; `D_XY = D 2`, `D_XZ = D 1`.
Proof: in the high window `[0, q']` the reflected `Y` and the twice reflected `Z` are disjoint; each strip
hole of `Y` (resp. `Z`) gives an uncovered position unless its partner is a deficit of `Z` (resp. `Y`);
the two families of positions lie in `[q' − D_XZ, q']` and `[0, D_XY]`, disjoint. Then Lemma T.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} (c : LiftCfg p)

/-- Four pairwise disjoint subsets of `[0, Q]` have total size at most `Q + 1`. -/
theorem four_disj {A B C D : Finset ℤ} {Q : ℤ} (hQ : 0 ≤ Q) (hA : A ⊆ Icc 0 Q) (hB : B ⊆ Icc 0 Q)
    (hC : C ⊆ Icc 0 Q) (hD : D ⊆ Icc 0 Q) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    (A.card : ℤ) + B.card + C.card + D.card ≤ Q + 1 := by
  have h1 : Disjoint (A ∪ B ∪ C) D := disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hAD, hBD⟩, hCD⟩
  have h2 : Disjoint (A ∪ B) C := disjoint_union_left.2 ⟨hAC, hBC⟩
  have hs : A ∪ B ∪ C ∪ D ⊆ Icc 0 Q := union_subset (union_subset (union_subset hA hB) hC) hD
  have := card_le_card hs
  rw [card_union_of_disjoint h1, card_union_of_disjoint h2, card_union_of_disjoint hAB,
    Int.card_Icc] at this
  omega

theorem strip_charge (hq0 : 0 ≤ c.q) (hqY : c.q ≤ c.L 1) (hD : ∀ i, 0 ≤ c.D i)
    (hq' : c.D 2 + c.D 1 < c.q') :
    c.E 0 ≤ (c.defic 1 0 (c.D 2)).card + (c.defic 2 0 (c.D 1)).card := by
  classical
  have eD1 : c.D 1 = c.P - c.L 1 := rfl
  have eD2 : c.D 2 = c.P - c.L 2 := rfl
  have eQ : c.q' = c.P - c.q := rfl
  have eP : c.P = c.L 0 + c.L 1 + c.L 2 - p := rfl
  have hD1 := hD 1; have hD2 := hD 2
  set VY := (c.S 1).image (fun y => c.L 1 - y)
  set VZ := (c.S 2).image (fun z => c.L 2 - z)
  set Y1 := ((c.S 1).filter (c.L 1 - c.q' ≤ ·)).image (fun y => c.L 1 - y)
  set Z1 := ((c.S 2).filter (c.L 2 - c.q' ≤ ·)).image (fun z => c.q' - (c.L 2 - z))
  set HY := (Icc 0 (c.D 1)).filter (fun s => c.q - s ∉ c.S 1 ∧ c.D 1 - s ∉ VZ)
  set HZ := (Icc 0 (c.D 2)).filter (fun s => c.q - s ∉ c.S 2 ∧ c.D 2 - s ∉ VY)
  set UY := HY.image (fun s => c.L 1 - c.q + s)
  set UZ := HZ.image (fun s => c.D 2 - s)
  have mVY : ∀ v, v ∈ VY ↔ ∃ y ∈ c.S 1, c.L 1 - y = v := fun v => by simp [VY]
  have mVZ : ∀ v, v ∈ VZ ↔ ∃ z ∈ c.S 2, c.L 2 - z = v := fun v => by simp [VZ]
  have sY := c.sub 1; have sZ := c.sub 2
  -- the four sets
  have k := four_disj (A := Y1) (B := Z1) (C := UY) (D := UZ) (Q := c.q') (by omega)
    (by intro x hx; simp only [Y1, mem_image, mem_filter] at hx
        obtain ⟨y, ⟨hy, h⟩, rfl⟩ := hx; have := sY y hy; simp only [mem_Icc]; omega)
    (by intro x hx; simp only [Z1, mem_image, mem_filter] at hx
        obtain ⟨z, ⟨hz, h⟩, rfl⟩ := hx; have := sZ z hz; simp only [mem_Icc]; omega)
    (by intro x hx; simp only [UY, HY, mem_image, mem_filter, mem_Icc] at hx
        obtain ⟨s, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hx; simp only [mem_Icc]; omega)
    (by intro x hx; simp only [UZ, HZ, mem_image, mem_filter, mem_Icc] at hx
        obtain ⟨s, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hx; simp only [mem_Icc]; omega)
    (by rw [disjoint_left]; intro x hx hx'
        simp only [Y1, Z1, mem_image, mem_filter] at hx hx'
        obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hx; obtain ⟨z, ⟨hz, -⟩, hzy⟩ := hx'
        exact c.avoid_high hy hz (by omega))
    (by rw [disjoint_left]; intro x hx hx'
        simp only [Y1, UY, HY, mem_image, mem_filter] at hx hx'
        obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hx; obtain ⟨s, ⟨-, hs, -⟩, hsy⟩ := hx'
        exact hs (by rw [show c.q - s = y by omega]; exact hy))
    (by rw [disjoint_left]; intro x hx hx'
        simp only [Y1, UZ, HZ, mem_image, mem_filter] at hx hx'
        obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hx; obtain ⟨s, ⟨-, -, hs⟩, hsy⟩ := hx'
        exact hs ((mVY _).2 ⟨y, hy, by omega⟩))
    (by rw [disjoint_left]; intro x hx hx'
        simp only [Z1, UY, HY, mem_image, mem_filter] at hx hx'
        obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hx; obtain ⟨s, ⟨-, -, hs⟩, hsz⟩ := hx'
        exact hs ((mVZ _).2 ⟨z, hz, by omega⟩))
    (by rw [disjoint_left]; intro x hx hx'
        simp only [Z1, UZ, HZ, mem_image, mem_filter] at hx hx'
        obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hx; obtain ⟨s, ⟨-, hs, -⟩, hsz⟩ := hx'
        exact hs (by rw [show c.q - s = z by omega]; exact hz))
    (by rw [disjoint_left]; intro x hx hx'
        simp only [UY, HY, UZ, HZ, mem_image, mem_filter, mem_Icc] at hx hx'
        obtain ⟨s, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hx; obtain ⟨s', ⟨⟨h1', h2'⟩, -⟩, hs'⟩ := hx'
        omega)
  -- cards of the four sets
  have cY1 : Y1.card = ((c.S 1).filter (c.L 1 - c.q' ≤ ·)).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have cZ1 : Z1.card = ((c.S 2).filter (c.L 2 - c.q' ≤ ·)).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have cUY : UY.card = HY.card := card_image_of_injective _ (fun a b h => by simpa using h)
  have cUZ : UZ.card = HZ.card := card_image_of_injective _ (fun a b h => by simpa using h)
  -- holes vs `HY`, `HZ`
  have hole_bound : ∀ (S V : Finset ℤ) (Dd : ℤ), 0 ≤ Dd →
      (holes S (c.q - Dd) c.q : ℤ) ≤ ((Icc 0 Dd).filter (fun s => c.q - s ∉ S ∧ Dd - s ∉ V)).card +
        (V.filter (fun v => 0 ≤ v ∧ v ≤ Dd)).card := by
    intro S V Dd hDd
    have e1 : holes S (c.q - Dd) c.q = ((Icc 0 Dd).filter (fun s => c.q - s ∉ S)).card := by
      unfold holes
      apply card_bij (fun x _ => c.q - x)
      · intro x hx; simp only [mem_filter, mem_Icc] at hx ⊢
        exact ⟨⟨by omega, by omega⟩, by rw [show c.q - (c.q - x) = x by ring]; exact hx.2⟩
      · intro a _ b _ h; omega
      · intro s hs; simp only [mem_filter, mem_Icc] at hs
        exact ⟨c.q - s, by simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hs.2⟩,
          by ring⟩
    have e2 : ((Icc 0 Dd).filter (fun s => c.q - s ∉ S)) ⊆
        ((Icc 0 Dd).filter (fun s => c.q - s ∉ S ∧ Dd - s ∉ V)) ∪
          (V.filter (fun v => 0 ≤ v ∧ v ≤ Dd)).image (fun v => Dd - v) := by
      intro s hs
      simp only [mem_filter, mem_Icc, mem_union, mem_image] at hs ⊢
      by_cases hv : Dd - s ∈ V
      · exact Or.inr ⟨Dd - s, ⟨hv, by omega, by omega⟩, by ring⟩
      · exact Or.inl ⟨hs.1, hs.2, hv⟩
    have := (card_le_card e2).trans (card_union_le _ _)
    rw [e1]
    have := this.trans (Nat.add_le_add_left card_image_le _)
    exact_mod_cast this
  have hbY := hole_bound (c.S 1) VZ (c.D 1) hD1
  have hbZ := hole_bound (c.S 2) VY (c.D 2) hD2
  have dY : VY.filter (fun v => 0 ≤ v ∧ v ≤ c.D 2) = c.defic 1 0 (c.D 2) := rfl
  have dZ : VZ.filter (fun v => 0 ≤ v ∧ v ≤ c.D 1) = c.defic 2 0 (c.D 1) := rfl
  rw [dZ] at hbY; rw [dY] at hbZ
  have hT := c.tips_one hD1 hD2
  have s0 := c.sigma0_nonneg hq0
  unfold sigma1 at hT
  have cUY' : (UY.card : ℤ) =
      ((Icc 0 (c.D 1)).filter (fun s => c.q - s ∉ c.S 1 ∧ c.D 1 - s ∉ VZ)).card := by
    exact_mod_cast cUY
  have cUZ' : (UZ.card : ℤ) =
      ((Icc 0 (c.D 2)).filter (fun s => c.q - s ∉ c.S 2 ∧ c.D 2 - s ∉ VY)).card := by
    exact_mod_cast cUZ
  have cY1' : (Y1.card : ℤ) = ((c.S 1).filter (c.L 1 - c.q' ≤ ·)).card := by exact_mod_cast cY1
  have cZ1' : (Z1.card : ℤ) = ((c.S 2).filter (c.L 2 - c.q' ≤ ·)).card := by exact_mod_cast cZ1
  omega

/-- Reflected interval count: `#{i ∈ [0, a] : a − i ∉ V} + #(V ∩ [0, a]) = a + 1`. -/
theorem refl_count (V : Finset ℤ) (a : ℤ) (ha : 0 ≤ a) :
    (((Icc 0 a).filter (fun i => a - i ∉ V)).card : ℤ) + (V.filter (fun v => 0 ≤ v ∧ v ≤ a)).card
      = a + 1 := by
  have e : ((Icc 0 a).filter (fun i => a - i ∉ V)).card = ((Icc 0 a).filter (· ∉ V)).card := by
    apply card_bij (fun i _ => a - i)
    · intro i hi; simp only [mem_filter, mem_Icc] at hi ⊢; exact ⟨⟨by omega, by omega⟩, hi.2⟩
    · intro i _ j _ h; omega
    · intro v hv; simp only [mem_filter, mem_Icc] at hv
      exact ⟨a - v, by simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩,
        by rw [show a - (a - v) = v by ring]; exact hv.2⟩, by ring⟩
  have := strip_count V 0 a (by omega)
  rw [e]; linarith

/-- **Lemma S (b)** (negative lift; LIMITFORMS l.31–32; SMOOTH l.44–47): for
`q = −t < 0`, all `D ≥ 0` and `q' > D_XY + D_XZ + 2t`:
`E_X + t − 1 ≤ |V_Y ∩ [0, D_XY + t − 1]| + |V_Z ∩ [0, D_XZ + t − 1]|`. -/
theorem strip_charge_neg (hq : c.q < 0) (hD : ∀ i, 0 ≤ c.D i)
    (hq' : c.D 2 + c.D 1 - 2 * c.q < c.q') :
    c.E 0 - c.q - 1 ≤ (c.defic 1 0 (c.D 2 - c.q - 1)).card + (c.defic 2 0 (c.D 1 - c.q - 1)).card := by
  classical
  have eD1 : c.D 1 = c.P - c.L 1 := rfl
  have eD2 : c.D 2 = c.P - c.L 2 := rfl
  have eQ : c.q' = c.P - c.q := rfl
  have eP : c.P = c.L 0 + c.L 1 + c.L 2 - p := rfl
  have hD1 := hD 1; have hD2 := hD 2
  set VY := (c.S 1).image (fun y => c.L 1 - y)
  set VZ := (c.S 2).image (fun z => c.L 2 - z)
  set Y1 := (c.S 1).image (fun y => c.L 1 - y)
  set Z1 := (c.S 2).image (fun z => c.q' - (c.L 2 - z))
  set G1 := (Icc 0 (c.D 1 - c.q - 1)).filter (fun i => c.D 1 - c.q - 1 - i ∉ VZ)
  set F1 := G1.image (fun i => c.L 1 + 1 + i)
  set F2 := (Icc 0 (c.D 2 - c.q - 1)).filter (· ∉ VY)
  have mVY : ∀ v, v ∈ VY ↔ ∃ y ∈ c.S 1, c.L 1 - y = v := fun v => by simp [VY]
  have mVZ : ∀ v, v ∈ VZ ↔ ∃ z ∈ c.S 2, c.L 2 - z = v := fun v => by simp [VZ]
  have sY := c.sub 1; have sZ := c.sub 2
  have k := four_disj (A := Y1) (B := Z1) (C := F1) (D := F2) (Q := c.q') (by omega)
    (by intro x hx; simp only [Y1, mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx; have := sY y hy; simp only [mem_Icc]; omega)
    (by intro x hx; simp only [Z1, mem_image] at hx
        obtain ⟨z, hz, rfl⟩ := hx; have := sZ z hz; simp only [mem_Icc]; omega)
    (by intro x hx; simp only [F1, G1, mem_image, mem_filter, mem_Icc] at hx
        obtain ⟨s, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hx; simp only [mem_Icc]; omega)
    (by intro x hx; simp only [F2, mem_filter, mem_Icc] at hx ⊢; omega)
    (by rw [disjoint_left]; intro x hx hx'
        simp only [Y1, Z1, mem_image] at hx hx'
        obtain ⟨y, hy, rfl⟩ := hx; obtain ⟨z, hz, hzy⟩ := hx'
        exact c.avoid_high hy hz (by omega))
    (by rw [disjoint_left]; intro x hx hx'
        simp only [Y1, F1, G1, mem_image, mem_filter, mem_Icc] at hx hx'
        obtain ⟨y, hy, rfl⟩ := hx; obtain ⟨s, ⟨⟨h1, h2⟩, -⟩, hs⟩ := hx'
        have := sY y hy; omega)
    (by rw [disjoint_left]; intro x hx hx'
        simp only [F2, mem_filter] at hx'
        exact hx'.2 hx)
    (by rw [disjoint_left]; intro x hx hx'
        simp only [Z1, F1, G1, mem_image, mem_filter, mem_Icc] at hx hx'
        obtain ⟨z, hz, rfl⟩ := hx; obtain ⟨s, ⟨-, hs⟩, hsz⟩ := hx'
        exact hs ((mVZ _).2 ⟨z, hz, by omega⟩))
    (by rw [disjoint_left]; intro x hx hx'
        simp only [Z1, F2, mem_image, mem_filter, mem_Icc] at hx hx'
        obtain ⟨z, hz, rfl⟩ := hx; have := sZ z hz; omega)
    (by rw [disjoint_left]; intro x hx hx'
        simp only [F1, G1, F2, mem_image, mem_filter, mem_Icc] at hx hx'
        obtain ⟨s, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hx; omega)
  have cY1 : (Y1.card : ℤ) = (c.S 1).card := by
    exact_mod_cast card_image_of_injective _ (fun a b h => by simpa using h)
  have cZ1 : (Z1.card : ℤ) = (c.S 2).card := by
    exact_mod_cast card_image_of_injective _ (fun a b h => by simpa using h)
  have cF1 : (F1.card : ℤ) = G1.card := by
    exact_mod_cast card_image_of_injective _ (fun a b h => by simpa using h)
  have r1 := refl_count VZ (c.D 1 - c.q - 1) (by omega)
  have r2 := strip_count VY 0 (c.D 2 - c.q - 1) (by omega)
  have dY : VY.filter (fun v => 0 ≤ v ∧ v ≤ c.D 2 - c.q - 1) = c.defic 1 0 (c.D 2 - c.q - 1) := rfl
  have dZ : VZ.filter (fun v => 0 ≤ v ∧ v ≤ c.D 1 - c.q - 1) = c.defic 2 0 (c.D 1 - c.q - 1) := rfl
  rw [dZ] at r1; rw [dY] at r2
  have eG1 : (G1.card : ℤ) =
      ((Icc 0 (c.D 1 - c.q - 1)).filter (fun i => c.D 1 - c.q - 1 - i ∉ VZ)).card := rfl
  have eF2 : (F2.card : ℤ) = ((Icc 0 (c.D 2 - c.q - 1)).filter (· ∉ VY)).card := rfl
  unfold E r sz
  omega

end LiftCfg

end BridgePlan.HalfA
