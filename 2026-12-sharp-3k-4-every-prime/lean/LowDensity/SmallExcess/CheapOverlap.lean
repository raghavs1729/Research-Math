/-
Cheap consequences of the exchange lemma for an extremal failure (smallexcess/notes/lean-plan.md,
step 5, "caps"): run relations along a fixed nonzero step `t`, the overlap cap `R - 1` for a
smallest member and the cap `R` (or `R - 1`) for the middle member.

Notation: `R = trioR + 3`, `ov X t = |X ∩ (X + t)|`, `runs X t = |(X + t) \ X| = |X| - ov X t`.

Main results (namespace `LowDensity.SmallExcess`):
* `Extremal.runs_le` — for any member `X` with `ov X t ≥ 1`:
  `runs Y t, runs Z t ≤ runs X t - 1 + max 1 (R - ov X t)`;
* `Extremal.runs_le_smallest` — the same with `max 0` when `X` is a smallest member;
* `Extremal.ov_le_smallest` — `ov A t ≤ R - 1` for a smallest member `A`;
* `Extremal.ov_le_second` — `ov B t ≤ R` for the middle member;
  `Extremal.ov_le_second_of_eq` — `ov B t ≤ R - 1` when moreover `|A| = |B|`.
-/
import LowDensity.SmallExcess.Defs
import LowDensity.Density

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

variable {p : ℕ} [Fact p.Prime]

/-- `|Y ∪ (Y - t)| = |Y| + runs Y t`. -/
theorem card_union_image_sub_eq (Y : Finset (ZMod p)) (t : ZMod p) :
    ((Y ∪ Y.image (fun x => x - t)).card : ℤ) = Y.card + runs Y t := by
  have h1 := card_union_image_sub Y t
  have h2 := ov_add_runs Y t
  unfold ov at h2
  have h3 : ((Y ∩ Y.image (fun x => x + t)).card : ℤ) + runs Y t = Y.card := by
    exact_mod_cast h2
  linarith

/-- An exchange with the roles of the two enlarged sets interchanged. -/
theorem exchange_flip {X Y Z S U V : Finset (ZMod p)} (e : Exchange X Y Z S U V) :
    Exchange X Z Y S V U :=
  ⟨e.sub, e.proper, e.ne, e.right, e.left,
    fun s hs v hv u hu h0 => e.avoid s hs u hu v hv (by linear_combination h0)⟩

/-- The two overlap exchanges of a member `X` along a step `t` (Density.lean, `overlap_exchange`):
`S = X ∩ (X + t)` against `Y ∪ (Y - t), Z` and against `Y, Z ∪ (Z - t)`. -/
theorem overlap_exchanges {X Y Z : Finset (ZMod p)} (hadm : Admissible X Y Z) {t : ZMod p}
    (ht : t ≠ 0) (h1 : 1 ≤ ov X t) :
    Exchange X Y Z (X ∩ X.image (fun x => x + t)) (Y ∪ Y.image (fun x => x - t)) Z ∧
    Exchange X Y Z (X ∩ X.image (fun x => x + t)) Y (Z ∪ Z.image (fun x => x - t)) := by
  obtain ⟨hX, hY, hZ, hav, -, -, -⟩ := hadm
  have hXu : X ≠ Finset.univ := ne_univ_of_avoids hY hZ hav
  have hS : (X ∩ X.image (fun x => x + t)).Nonempty := by
    apply Finset.card_pos.mp
    unfold ov at h1
    omega
  have hav' : Avoids X Z Y := fun a ha c hc b hb h0 =>
    hav a ha b hb c hc (by linear_combination h0)
  exact ⟨exchange_flip (overlap_exchange ht hX hXu hav' hS), overlap_exchange ht hX hXu hav hS⟩

/-- EXCHANGE (1) along a step: for any member `X` of an extremal failure with `ov X t ≥ 1`,
`runs Y t, runs Z t ≤ runs X t - 1 + max 1 (R - ov X t)`. -/
theorem Extremal.runs_le {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z) (P : Prop211 p)
    (t : ZMod p) (ht : t ≠ 0) (h1 : 1 ≤ ov X t) :
    (runs Y t : ℤ) ≤ runs X t - 1 + max 1 (trioR X Y Z + 3 - ov X t) ∧
    (runs Z t : ℤ) ≤ runs X t - 1 + max 1 (trioR X Y Z + 3 - ov X t) := by
  obtain ⟨e1, e2⟩ := overlap_exchanges h.bad.1 ht h1
  have g1 := h.exchange P e1
  have g2 := h.exchange P e2
  unfold gain at g1 g2
  have hSc : ((X ∩ X.image (fun x => x + t)).card : ℤ) = ov X t := rfl
  rw [hSc] at g1 g2
  have cy := card_union_image_sub_eq Y t
  have cz := card_union_image_sub_eq Z t
  have hx : (ov X t : ℤ) + runs X t = X.card := by exact_mod_cast ov_add_runs X t
  constructor <;> linarith

/-- EXCHANGE (2) along a step: if `X` is a smallest member and `ov X t ≥ 1`,
`runs Y t, runs Z t ≤ runs X t - 1 + max 0 (R - ov X t)`. -/
theorem Extremal.runs_le_smallest {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z)
    (P : Prop211 p) (xy : X.card ≤ Y.card) (xz : X.card ≤ Z.card)
    (t : ZMod p) (ht : t ≠ 0) (h1 : 1 ≤ ov X t) :
    (runs Y t : ℤ) ≤ runs X t - 1 + max 0 (trioR X Y Z + 3 - ov X t) ∧
    (runs Z t : ℤ) ≤ runs X t - 1 + max 0 (trioR X Y Z + 3 - ov X t) := by
  obtain ⟨e1, e2⟩ := overlap_exchanges h.bad.1 ht h1
  have g1 := h.exchange_smallest P xy xz e1
  have g2 := h.exchange_smallest P xy xz e2
  unfold gain at g1 g2
  have hSc : ((X ∩ X.image (fun x => x + t)).card : ℤ) = ov X t := rfl
  rw [hSc] at g1 g2
  have cy := card_union_image_sub_eq Y t
  have cz := card_union_image_sub_eq Z t
  have hx : (ov X t : ℤ) + runs X t = X.card := by exact_mod_cast ov_add_runs X t
  constructor <;> linarith

/-- For a smallest member `A`, every nontrivial self-overlap is at most `R - 1 = r + 2`. -/
theorem Extremal.ov_le_smallest {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) (hac : A.card ≤ C.card) (t : ZMod p) (ht : t ≠ 0) :
    (ov A t : ℤ) ≤ trioR A B C + 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hB, hC, hav, -, -, -⟩ := h.bad.1
  have hr := trioR_ge_neg_one hA hB hC hav
  obtain ⟨gB, gC⟩ := Extremal.runs_le_smallest h P hab hac t ht (by omega)
  have hmax : max 0 (trioR A B C + 3 - ov A t) = 0 := max_eq_left (by linarith)
  rw [hmax] at gB gC
  have hxA : (ov A t : ℤ) + runs A t = A.card := by exact_mod_cast ov_add_runs A t
  have hxB : (ov B t : ℤ) + runs B t = B.card := by exact_mod_cast ov_add_runs B t
  have hxC : (ov C t : ℤ) + runs C t = C.card := by exact_mod_cast ov_add_runs C t
  have hab' : (A.card : ℤ) ≤ B.card := by exact_mod_cast hab
  have hac' : (A.card : ℤ) ≤ C.card := by exact_mod_cast hac
  rcases le_total B.card C.card with hbc | hcb
  · have hB' := h.swap.overlap_le P hbc t ht
    have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
    have hov : ((B ∩ B.image (fun x => x + t)).card : ℤ) = ov B t := rfl
    rw [hsw, hov] at hB'
    linarith
  · have hC' := h.rotate.rotate.overlap_le P hcb t ht
    have hrot : trioR C A B = trioR A B C := by unfold trioR; ring
    have hov : ((C ∩ C.image (fun x => x + t)).card : ℤ) = ov C t := rfl
    rw [hrot, hov] at hC'
    linarith

/-- For the middle member `B` (`|A| ≤ |B| ≤ |C|`), every nontrivial self-overlap is at most
`R = r + 3` (only `|B| ≤ |C|` is used). -/
theorem Extremal.ov_le_second {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (t : ZMod p) (ht : t ≠ 0) :
    (ov B t : ℤ) ≤ trioR A B C + 3 := by
  have _ := hab
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  have hB' := h.swap.overlap_le P hbc t ht
  rw [hsw] at hB'
  exact hB'

/-- If moreover `|A| = |B|`, then `B` is a smallest member and its overlaps are at most `R - 1`. -/
theorem Extremal.ov_le_second_of_eq {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (P : Prop211 p) (hab : A.card = B.card) (hbc : B.card ≤ C.card) (t : ZMod p) (ht : t ≠ 0) :
    (ov B t : ℤ) ≤ trioR A B C + 2 := by
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  have := Extremal.ov_le_smallest h.swap P hab.ge hbc t ht
  rw [hsw] at this
  exact this

/-- Both middle-member caps in one statement. -/
theorem Extremal.ov_le_second_and {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (t : ZMod p) (ht : t ≠ 0) :
    (ov B t : ℤ) ≤ trioR A B C + 3 ∧ (A.card = B.card → (ov B t : ℤ) ≤ trioR A B C + 2) :=
  ⟨Extremal.ov_le_second h P hab hbc t ht,
    fun heq => Extremal.ov_le_second_of_eq h P heq hbc t ht⟩

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.Extremal.runs_le
#print axioms LowDensity.SmallExcess.Extremal.runs_le_smallest
#print axioms LowDensity.SmallExcess.Extremal.ov_le_smallest
#print axioms LowDensity.SmallExcess.Extremal.ov_le_second
#print axioms LowDensity.SmallExcess.Extremal.ov_le_second_of_eq
#print axioms LowDensity.SmallExcess.Extremal.ov_le_second_and
