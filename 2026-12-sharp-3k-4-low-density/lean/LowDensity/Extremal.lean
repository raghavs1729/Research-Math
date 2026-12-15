/-
Extremal failures and the exchange lemma (steps S2, S5 of PROOF-OUTLINE; source: the working notes
DENSITY §1 and EXCHANGE, and an earlier blueprint file, which this file ports to mathlib).

The only outside input is `Prop211`:
  D. J. Grynkiewicz, arXiv:2402.15028v1, Proposition 2.11, implication (3) ⇒ (1).
-/
import LowDensity.Trio

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Two sets lie in progressions with difference `d` whose numbers of terms sum to at most `p+1`. -/
def PairCover (d : ZMod p) (Y Z : Finset (ZMod p)) : Prop :=
  ∃ (a b : ZMod p) (n m : ℕ), n + m ≤ p + 1 ∧
    Y ⊆ (Finset.range n).image (fun i : ℕ => a + (i : ZMod p) * d) ∧
    Z ⊆ (Finset.range m).image (fun i : ℕ => b + (i : ZMod p) * d)

/-- WORKING HYPOTHESIS (not itself the published statement).  For excess `r ≥ 0` this is
arXiv:2402.15028v1, Proposition 2.11, (3) ⇒ (1), for the pair `(B, C)` of an admissible trio
(`Admissible` then assumes at least as much as the proposition).  For `r = -1` the proposition's own
δ is larger than ours, so those instances are NOT covered by the citation; they follow from
Vosper's theorem.  `Inputs.lean` derives this hypothesis from the published form
`Prop211Published` (r ≥ 0 only) together with `KnownSmallExcess`; the final theorems assume only
those two. -/
def Prop211 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B C : Finset (ZMod p), Admissible A B C →
    (∃ d : ZMod p, d ≠ 0 ∧ PairCover d B C) → Solved (trioR A B C) A B C

/-- A failure of the trio form. -/
def Bad (A B C : Finset (ZMod p)) : Prop :=
  Admissible A B C ∧ ¬ Solved (trioR A B C) A B C

def squares (A B C : Finset (ZMod p)) : ℤ :=
  (A.card : ℤ) ^ 2 + (B.card : ℤ) ^ 2 + (C.card : ℤ) ^ 2

/-- A failure with least `r`, and among those the largest sum of squared sizes. -/
structure Extremal (A B C : Finset (ZMod p)) : Prop where
  bad : Bad A B C
  least : ∀ S U V : Finset (ZMod p), Bad S U V → trioR A B C ≤ trioR S U V
  greatest : ∀ S U V : Finset (ZMod p), Bad S U V → trioR S U V = trioR A B C →
    squares S U V ≤ squares A B C

theorem delta_swap (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z = delta r X Z Y := by
  have key : ((0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
      (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)) ↔
      ((0 ≤ r ∧ (IsTranslate X Z ∨ IsTranslate X Y)) ∨
      (2 ≤ r ∧ IsTranslate Z Y ∧ (Z.card : ℤ) = r + 4 ∧ (Y.card : ℤ) = r + 4)) := by
    constructor
    · rintro (⟨h, h1⟩ | ⟨h, t, a, b⟩)
      · exact Or.inl ⟨h, h1.symm⟩
      · exact Or.inr ⟨h, t.symm, b, a⟩
    · rintro (⟨h, h1⟩ | ⟨h, t, a, b⟩)
      · exact Or.inl ⟨h, h1.symm⟩
      · exact Or.inr ⟨h, t.symm, b, a⟩
  unfold delta
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl

theorem Admissible.rotate {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B C A := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h
  have hr : trioR B C A = trioR A B C := by unfold trioR; ring
  refine ⟨hB, hC, hA, ?_, ?_, ?_, ?_⟩
  · intro b hb c hc a ha h0
    exact hav a ha b hb c hc (by linear_combination h0)
  · rw [hr, delta_swap]; exact cB
  · rw [hr, delta_swap]; exact cC
  · rw [hr]; exact cA

theorem Admissible.swap {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B A C := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h
  have hr : trioR B A C = trioR A B C := by unfold trioR; ring
  refine ⟨hB, hA, hC, ?_, ?_, ?_, ?_⟩
  · intro b hb a ha c hc h0
    exact hav a ha b hb c hc (by linear_combination h0)
  · rw [hr]; exact cB
  · rw [hr]; exact cA
  · rw [hr, delta_swap]; exact cC

theorem Bad.rotate {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B C A := by
  have hr : trioR B C A = trioR A B C := by unfold trioR; ring
  refine ⟨h.1.rotate, fun s => h.2 ?_⟩
  rw [hr] at s
  obtain ⟨d, hd, b, c, a⟩ := s
  exact ⟨d, hd, a, b, c⟩

theorem Bad.swap {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B A C := by
  have hr : trioR B A C = trioR A B C := by unfold trioR; ring
  refine ⟨h.1.swap, fun s => h.2 ?_⟩
  rw [hr] at s
  obtain ⟨d, hd, b, a, c⟩ := s
  exact ⟨d, hd, a, b, c⟩

theorem Extremal.rotate {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B C A := by
  have hr : trioR B C A = trioR A B C := by unfold trioR; ring
  have hs : squares B C A = squares A B C := by unfold squares; ring
  refine ⟨h.bad.rotate, fun S U V b => ?_, fun S U V b e => ?_⟩
  · rw [hr]; exact h.least S U V b
  · rw [hs]; exact h.greatest S U V b (e.trans hr)

theorem Extremal.swap {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B A C := by
  have hr : trioR B A C = trioR A B C := by unfold trioR; ring
  have hs : squares B A C = squares A B C := by unfold squares; ring
  refine ⟨h.bad.swap, fun S U V b => ?_, fun S U V b e => ?_⟩
  · rw [hr]; exact h.least S U V b
  · rw [hs]; exact h.greatest S U V b (e.trans hr)

/-- From any failure one gets an extremal failure with no larger `r`. -/
theorem exists_extremal {A B C : Finset (ZMod p)} (h : Bad A B C) :
    ∃ A' B' C' : Finset (ZMod p), Extremal A' B' C' ∧ trioR A' B' C' ≤ trioR A B C := by
  classical
  let T := (Finset.univ : Finset (Finset (ZMod p) × Finset (ZMod p) × Finset (ZMod p))).filter
    (fun t => Bad t.1 t.2.1 t.2.2)
  have hne : T.Nonempty := ⟨(A, B, C), by simpa [T] using h⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image T (fun t => trioR t.1 t.2.1 t.2.2) hne
  let T2 := T.filter (fun s => trioR s.1 s.2.1 s.2.2 = trioR t.1 t.2.1 t.2.2)
  have hne2 : T2.Nonempty := ⟨t, by simp [T2, ht]⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image T2 (fun s => squares s.1 s.2.1 s.2.2) hne2
  have hu' : Bad u.1 u.2.1 u.2.2 ∧ trioR u.1 u.2.1 u.2.2 = trioR t.1 t.2.1 t.2.2 := by
    simpa [T2, T] using hu
  refine ⟨u.1, u.2.1, u.2.2, ⟨hu'.1, fun S U V b => ?_, fun S U V b e => ?_⟩, ?_⟩
  · rw [hu'.2]
    exact hmin (S, U, V) (by simpa [T] using b)
  · exact hmax (S, U, V) (by simp [T2, T, b, e, hu'.2])
  · rw [hu'.2]
    exact hmin (A, B, C) (by simpa [T] using h)

/-- Replace `X` by a nonempty proper subset `S` and enlarge `Y, Z` to `U, V`, keeping `0 ∉ S+U+V`. -/
structure Exchange (X Y Z S U V : Finset (ZMod p)) : Prop where
  sub : S ⊆ X
  proper : S ≠ X
  ne : S.Nonempty
  left : Y ⊆ U
  right : Z ⊆ V
  avoid : Avoids S U V

def gain (Y Z U V : Finset (ZMod p)) : ℤ :=
  ((U.card : ℤ) - Y.card) + ((V.card : ℤ) - Z.card)

theorem Exchange.card_lt {X Y Z S U V : Finset (ZMod p)} (e : Exchange X Y Z S U V) :
    S.card < X.card :=
  Finset.card_lt_card (e.sub.ssubset_of_ne e.proper)

/-- The exchanged trio is again a failure, provided `S` is large enough and either `r` drops
or there is a tie with `X` smallest. -/
theorem Exchange.bad {X Y Z S U V : Finset (ZMod p)} (e : Exchange X Y Z S U V)
    (P : Prop211 p) (h : Bad X Y Z) (enough : trioR S U V + 3 ≤ S.card)
    (improve : trioR S U V < trioR X Y Z ∨
      (trioR S U V = trioR X Y Z ∧ X.card ≤ Y.card ∧ X.card ≤ Z.card)) :
    Bad S U V := by
  obtain ⟨hX, hY, hZ, hav, cX, cY, cZ⟩ := h.1
  have dy0 := delta_nonneg (trioR X Y Z) Y X Z
  have dz0 := delta_nonneg (trioR X Y Z) Z X Y
  have lt := e.card_lt
  have yu := Finset.card_le_card e.left
  have zv := Finset.card_le_card e.right
  have hr : trioR S U V = (p : ℤ) - S.card - U.card - V.card := rfl
  have hr0 : trioR X Y Z = (p : ℤ) - X.card - Y.card - Z.card := rfl
  have y4 : trioR S U V + 4 ≤ Y.card := by
    rcases improve with h1 | ⟨h1, h2, h3⟩ <;> omega
  have z4 : trioR S U V + 4 ≤ Z.card := by
    rcases improve with h1 | ⟨h1, h2, h3⟩ <;> omega
  have pos : (Y.card : ℤ) + Z.card < U.card + V.card := by
    rcases improve with h1 | ⟨h1, h2, h3⟩ <;> omega
  refine ⟨⟨e.ne, hY.mono e.left, hZ.mono e.right, e.avoid, ?_, ?_, ?_⟩, ?_⟩
  · rcases delta_cases (trioR S U V) S U V with h0 | ⟨_, t | t⟩ | ⟨_, _, u, v⟩
    · rw [h0]; omega
    · have := t.card_eq
      have := delta_le_one (trioR S U V) S U V
      omega
    · have := t.card_eq
      have := delta_le_one (trioR S U V) S U V
      omega
    · omega
  · have := delta_le_one (trioR S U V) U S V
    omega
  · have := delta_le_one (trioR S U V) V S U
    omega
  · intro s
    apply h.2
    obtain ⟨d, hd, _, ⟨a, n, hn, hu⟩, ⟨b, m, hm, hv⟩⟩ := s
    exact P X Y Z h.1 ⟨d, hd, a, b, n, m, by omega, e.left.trans hu, e.right.trans hv⟩

theorem Exchange.increase {X Y Z S U V : Finset (ZMod p)} (e : Exchange X Y Z S U V)
    (tie : trioR S U V = trioR X Y Z) (xy : X.card ≤ Y.card) (xz : X.card ≤ Z.card) :
    squares X Y Z < squares S U V := by
  have lt : (S.card : ℤ) < X.card := by exact_mod_cast e.card_lt
  have yu : (Y.card : ℤ) ≤ U.card := by exact_mod_cast Finset.card_le_card e.left
  have zv : (Z.card : ℤ) ≤ V.card := by exact_mod_cast Finset.card_le_card e.right
  have xy' : (X.card : ℤ) ≤ Y.card := by exact_mod_cast xy
  have xz' : (X.card : ℤ) ≤ Z.card := by exact_mod_cast xz
  have hs : (0 : ℤ) ≤ S.card := Int.natCast_nonneg _
  have balance : (X.card : ℤ) - S.card = ((U.card : ℤ) - Y.card) + ((V.card : ℤ) - Z.card) := by
    unfold trioR at tie; linarith
  have loss : ((X.card : ℤ) - S.card) * (X.card + S.card) < ((X.card : ℤ) - S.card) * (2 * X.card) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have left : ((U.card : ℤ) - Y.card) * (2 * X.card) ≤ ((U.card : ℤ) - Y.card) * (U.card + Y.card) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have right : ((V.card : ℤ) - Z.card) * (2 * X.card) ≤ ((V.card : ℤ) - Z.card) * (V.card + Z.card) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [balance, add_mul] at loss
  unfold squares
  nlinarith [loss, left, right]

/-- EXCHANGE (1): for any member `X` of an extremal failure,
`g ≤ t - 1 + max(1, R - m)` with `t = |X| - |S|`, `m = |S|`, `R = r + 3`. -/
theorem Extremal.exchange {X Y Z S U V : Finset (ZMod p)} (h : Extremal X Y Z)
    (P : Prop211 p) (e : Exchange X Y Z S U V) :
    gain Y Z U V ≤ (X.card : ℤ) - S.card + max 1 (trioR X Y Z + 3 - S.card) - 1 := by
  by_contra large
  have lt := e.card_lt
  have hr : trioR S U V = (p : ℤ) - S.card - U.card - V.card := rfl
  have hr0 : trioR X Y Z = (p : ℤ) - X.card - Y.card - Z.card := rfl
  have hg : gain Y Z U V = ((U.card : ℤ) - Y.card) + ((V.card : ℤ) - Z.card) := rfl
  have enough : trioR S U V + 3 ≤ S.card := by omega
  have drop : trioR S U V < trioR X Y Z := by omega
  have := h.least S U V (e.bad P h.bad enough (Or.inl drop))
  omega

/-- EXCHANGE (2): if `X` is a smallest member, `g ≤ t - 1 + max(0, R - m)`. -/
theorem Extremal.exchange_smallest {X Y Z S U V : Finset (ZMod p)} (h : Extremal X Y Z)
    (P : Prop211 p) (xy : X.card ≤ Y.card) (xz : X.card ≤ Z.card)
    (e : Exchange X Y Z S U V) :
    gain Y Z U V ≤ (X.card : ℤ) - S.card + max 0 (trioR X Y Z + 3 - S.card) - 1 := by
  by_contra large
  have lt := e.card_lt
  have hr : trioR S U V = (p : ℤ) - S.card - U.card - V.card := rfl
  have hr0 : trioR X Y Z = (p : ℤ) - X.card - Y.card - Z.card := rfl
  have hg : gain Y Z U V = ((U.card : ℤ) - Y.card) + ((V.card : ℤ) - Z.card) := rfl
  have enough : trioR S U V + 3 ≤ S.card := by omega
  have le : trioR S U V ≤ trioR X Y Z := by omega
  rcases lt_or_eq_of_le le with drop | tie
  · have := h.least S U V (e.bad P h.bad enough (Or.inl drop))
    omega
  · have := h.greatest S U V (e.bad P h.bad enough (Or.inr ⟨tie, xy, xz⟩)) tie
    have := e.increase tie xy xz
    omega

end LowDensity

#print axioms LowDensity.exists_extremal
#print axioms LowDensity.Extremal.exchange
#print axioms LowDensity.Extremal.exchange_smallest
