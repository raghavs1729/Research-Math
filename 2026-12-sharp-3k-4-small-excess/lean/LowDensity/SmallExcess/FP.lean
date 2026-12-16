/-
The finite propositions that the small-excess theorem depends on.

`FP r` (r = 0, 1, 2, 3): for every prime `p > 29` and every pair `(A, B)` of subsets of `ZMod p`
satisfying the predicate `Q r A B` below, the trio `(A, B, -(G \ (A+B)))` is solved with excess `r`.
`Q r A B` bounds `p` by an explicit table (`p < thr r |A| |B| ≤ 622`), so `FP r` is a statement
about finitely many primes and finitely many pairs of sets.

`FPsmall`: Conjecture 1.2 for excess `≤ 3` at the primes `p ≤ 29`, i.e. the plain statement over
all pairs of subsets.

These propositions are not proved in Lean (they are far too large for the kernel); they are
certified by two independent exhaustive computer searches (see `smallexcess/` for the programs and
their outputs). Everything else in the proof of `SmallExcessTarget` is proved in Lean
(`SmallExcess/Main.lean`).

The items of `Q` are numbered as in `smallexcess/notes/fp-spec.md`.
-/
import LowDensity.Trio
import LowDensity.SmallExcess.Defs

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

/-- The search bound `T(r, a, b)`: an extremal failure with excess `r` and sorted sizes
`a ≤ b ≤ c` has `p < T(r, a, b)` (proved in `FourierSizes.lean`).  Entries are
`(r, a, b, T)`. -/
def thrTable : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 3, 3, 119), (0, 3, 4, 114), (0, 3, 5, 122), (0, 4, 4, 89), (0, 4, 5, 92),
  (1, 4, 4, 288), (1, 4, 5, 253), (1, 4, 6, 245), (1, 4, 7, 246), (1, 5, 5, 195),
  (1, 5, 6, 187), (1, 5, 7, 188), (1, 6, 6, 161), (1, 6, 7, 160),
  (2, 5, 5, 459), (2, 5, 6, 402), (2, 5, 7, 379), (2, 5, 8, 374), (2, 5, 9, 382),
  (2, 6, 6, 318), (2, 6, 7, 298), (2, 6, 8, 291), (2, 6, 9, 295), (2, 7, 7, 256),
  (2, 7, 8, 248), (2, 7, 9, 249), (2, 8, 8, 223), (2, 8, 9, 222),
  (3, 6, 6, 622), (3, 6, 7, 550), (3, 6, 8, 520), (3, 6, 9, 514), (3, 6, 10, 518),
  (3, 6, 11, 533), (3, 7, 7, 447), (3, 7, 8, 417), (3, 7, 9, 407), (3, 7, 10, 410),
  (3, 7, 11, 417), (3, 8, 8, 361), (3, 8, 9, 348), (3, 8, 10, 346), (3, 8, 11, 352),
  (3, 9, 9, 313), (3, 9, 10, 308), (3, 9, 11, 310), (3, 10, 10, 284), (3, 10, 11, 283)]

/-- `T(r, a, b)` from `thrTable`, and `0` (no prime allowed) for sizes not in the table. -/
def thr (r a b : ℕ) : ℕ :=
  match thrTable.find? (fun e => e.1 = r ∧ e.2.1 = a ∧ e.2.2.1 = b) with
  | some e => e.2.2.2
  | none => 0

/-- Number of representations of `z` as `x + y` with `x ∈ A`, `y ∈ B`. -/
def rep {p : ℕ} (A B : Finset (ZMod p)) (z : ZMod p) : ℕ :=
  ((A ×ˢ B).filter (fun q => q.1 + q.2 = z)).card

variable {p : ℕ} [Fact p.Prime]

/-- The predicate `Q_r(p; A, B)` (with `C = -(G \ (A+B))`, `R = r + 3`), numbered as in
`notes/fp-spec.md`. -/
structure Q (r : ℕ) (A B : Finset (ZMod p)) : Prop where
  /-- 1. sizes: `R ≤ a ≤ b ≤ c`, `|A+B| = a + b + r`, `a ≤ 2r+4`, `b ≤ 2r+5`, `p < T(r,a,b)`. -/
  size_a : r + 3 ≤ A.card
  size_ab : A.card ≤ B.card
  size_bc : B.card ≤ (negCompl A B).card
  card_sum : (A + B).card = A.card + B.card + r
  a_le : A.card ≤ 2 * r + 4
  b_le : B.card ≤ 2 * r + 5
  p_lt : p < thr r A.card B.card
  /-- 2. saturation: `A = {x : x + B ⊆ A + B}` and `B = {y : A + y ⊆ A + B}`. -/
  sat_A : ∀ x : ZMod p, (∀ y ∈ B, x + y ∈ A + B) → x ∈ A
  sat_B : ∀ y : ZMod p, (∀ x ∈ A, x + y ∈ A + B) → y ∈ B
  /-- 3. admissibility (with both corrections). -/
  adm : Admissible A B (negCompl A B)
  /-- 4. caps on the overlaps `i_X(t) = |X ∩ (X + t)|`. -/
  cap_A : ∀ t : ZMod p, t ≠ 0 → ov A t ≤ r + 2
  cap_B : ∀ t : ZMod p, t ≠ 0 → ov B t ≤ r + 3
  cap_B_eq : A.card = B.card → ∀ t : ZMod p, t ≠ 0 → ov B t ≤ r + 2
  /-- 5. normalisation: `A` has a run starting at `0`, at most `r + 2` runs of step `1`, and `1`
  is a direction of largest overlap; `0 ∈ B`. -/
  zero_A : (0 : ZMod p) ∈ A
  neg_one_A : (-1 : ZMod p) ∉ A
  runs_A : runs A 1 ≤ r + 2
  ov_max : ∀ t : ZMod p, t ≠ 0 → ov A t ≤ ov A 1
  zero_B : (0 : ZMod p) ∈ B
  /-- 6. no unique representations when `a ≥ R + 1` or `b ≥ R + 2`. -/
  rep_two : r + 4 ≤ A.card ∨ r + 5 ≤ B.card → ∀ z ∈ A + B, 2 ≤ rep A B z
  /-- 7. step-1 runs of `B` and `C`: at most `runs_A(1) - 1 + max(0, R - i_A(1))`. -/
  runs_B1 : (runs B 1 : ℤ) ≤ runs A 1 - 1 + max 0 ((r : ℤ) + 3 - ov A 1)
  runs_C1 : (runs (negCompl A B) 1 : ℤ) ≤ runs A 1 - 1 + max 0 ((r : ℤ) + 3 - ov A 1)
  /-- 8. coupling of the overlaps of `A` and `B` in every direction. -/
  couple_AB : ∀ t : ZMod p, t ≠ 0 → 1 ≤ ov A t →
    (ov B t : ℤ) ≥ ov A t + B.card - A.card + 1 - max 0 ((r : ℤ) + 3 - ov A t)
  couple_BA : ∀ t : ZMod p, t ≠ 0 → 1 ≤ ov B t →
    (ov A t : ℤ) ≥ ov B t + A.card - B.card + 1 -
      max (if A.card = B.card then 0 else 1) ((r : ℤ) + 3 - ov B t)
  /-- 9. `B` is connected under steps in `A - A`. -/
  conn : ∀ y ∈ B, ∀ y' ∈ B,
    Relation.ReflTransGen (fun u v => u ∈ B ∧ v ∈ B ∧ u - v ∈ A - A) y y'
  /-- 10. labels: if `a = b` then `Σ_{t≠0} i_B(t)² ≤ Σ_{t≠0} i_A(t)²`. -/
  sq_label : A.card = B.card →
    ∑ t ∈ Finset.univ.erase (0 : ZMod p), ov B t ^ 2 ≤
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), ov A t ^ 2
  /-- 11. boundary sizes `a = R`, `b = R + 1`: a unique representation `x + y` forces
  `B \ {y}` to be a translate of `A`. -/
  boundary : A.card = r + 3 → B.card = r + 4 → ∀ x ∈ A, ∀ y ∈ B,
    rep A B (x + y) ≤ 1 → IsTranslate (B.erase y) A

/-- The finite proposition `FP_r`. -/
def FP (r : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 29 < p → ∀ A B : Finset (ZMod p), Q r A B →
    Solved (r : ℤ) A B (negCompl A B)

/-- The finite proposition for small primes: Conjecture 1.2 with excess `≤ 3` at `p ≤ 29`. -/
def FPsmall : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≤ 29 → ∀ A B : Finset (ZMod p),
    Hyp A B → excess A B ≤ 3 → Concl A B

/-- Sanity check: the table bounds every search range by `622`. -/
theorem thr_le (r a b : ℕ) : thr r a b ≤ 622 := by
  unfold thr
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    simp only [thrTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h <;> subst h <;> norm_num
  · norm_num

end LowDensity.SmallExcess
