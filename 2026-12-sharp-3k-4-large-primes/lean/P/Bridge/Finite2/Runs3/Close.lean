import P.Bridge.Finite2.Runs3.GoodB2
import P.Bridge.Finite2.Runs3.GoodB4

/-!
# An accepted tree excludes a table (part (b))

`no_tree`: let `(A, B, C)` be an extremal failure with `1 ≤ r`, `e_A ≤ 5 - c`, lifts `RW` of `-A` (3 runs),
`RB` (`b` runs), `RC` (`c` runs), and `F` a table equal to the gap table everywhere. If a tree is accepted
for `S'(F)` with the disjunctions `disjB b c F ++ E`, where every disjunction of `E` holds at the model
point, we have a contradiction.
-/

open Finset

set_option linter.deprecated false

namespace BridgePlan.Finite2

open LowDensity SysB Cert

variable {p : ℕ} [Fact p.Prime]

theorem pt_succ (N : ℕ) (v : ℕ → ℤ) : pt (N + 1) v = v 0 :: (List.range N).map (fun i => v (i + 1)) := by
  unfold pt; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

/-- The model point of three lifts. -/
abbrev modelPt {A B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
    (RB : RunLift B b) (RC : RunLift C c) : List ℤ :=
  mpt b c (stOf RW RB RC) (lnOf RW RB RC) p (((p : ℤ) - 1) / 2) ((p : ℤ) / 5)

theorem goodB_of {A B C : Finset (ZMod p)} (hD : DiamPairH) (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c) (F : Table)
    (hF : ∀ j l : ℤ, tget b c F j l = gtab RW RB RC (by norm_num) j l) (h13 : 13 ≤ p) :
    GoodB b c F (modelPt RW RB RC) := by
  refine ⟨goodPrime (Fact.out) h13, fun side t i hs ht hi => goodB1 h hb hc RW RB RC F hF _ _ side t i hs ht hi,
    fun side t i i' hs ht hii hi' => ?_, ?_⟩
  · rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl
    · exact goodB2_side0 hD h hr hb hc RW RB RC F hF _ _ t i i' ht hii hi'
    · exact goodB2_side1 hD h hr hb hc RW RB RC F hF _ _ t i i' ht hii hi'
  · by_cases hbc : b = c
    · subst hbc
      exact goodB4 hb h.bad.1 (by omega) RW RB RC _ _
    · intro d hd
      unfold disjB4 at hd
      rw [if_neg (by simpa using hbc)] at hd
      simp at hd

/-- **An accepted tree excludes the table.** -/
theorem no_tree {A B C : Finset (ZMod p)} (hD : DiamPairH) (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) (hr10 : 10 ≤ trioR A B C) {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c) (F : Table)
    (hF : ∀ j l : ℤ, tget b c F j l = gtab RW RB RC (by norm_num) j l)
    (heA : (A.card : ℤ) - trioR A B C - 3 ≤ 5 - c)
    (E : List (List (List Form))) (hE : ∀ d ∈ E, ∃ A' ∈ d, Sat A' (modelPt RW RB RC))
    (T : Tree) (hT : check (disjB b c F ++ E) (fun _ => false) (sysB b c F) T = true) : False := by
  have hav : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x) := by
    intro x hx y hy hm
    obtain ⟨a, ha, e⟩ := mem_image.1 hm
    exact avoids_of h a ha x hx y hy (by linear_combination -e)
  obtain ⟨⟨-, -, -, -, cA, cB, cC⟩, -⟩ := h.bad
  have hδA := Finite.delta_nonneg' (trioR A B C) A B C
  have hδB := Finite.delta_nonneg' (trioR A B C) B A C
  have hδC := Finite.delta_nonneg' (trioR A B C) C A B
  have h13 : 13 ≤ p := by
    have : (p : ℤ) = trioR A B C + A.card + B.card + C.card := by unfold trioR; ring
    omega
  have hM : ModelB b c F (stOf RW RB RC) (lnOf RW RB RC) p :=
    realize hb hc RW RB RC hav F (fun j hj l hl => hF j l) hr10 (by omega) (by omega) (by omega) heA
  have hsat := sat_sysB (Q := ((p : ℤ) - 1) / 2) (P := (p : ℤ) / 5) hM
  have hG := disjB_sat (goodB_of hD h hr hb hc RW RB RC F hF h13)
  obtain ⟨xs, hxs⟩ : ∃ xs, modelPt RW RB RC = 1 :: xs := by
    refine ⟨(List.range (2 * nv b c + 3)).map
      (fun i => mval b c (stOf RW RB RC) (lnOf RW RB RC) p (((p : ℤ) - 1) / 2) ((p : ℤ) / 5) (i + 1)), ?_⟩
    rw [modelPt, mpt, show NL b c = (2 * nv b c + 3) + 1 by unfold NL; ring, pt_succ, mval_zero]
  refine no_point (D := disjB b c F ++ E) (leafOK := fun _ => false)
    (fun xs => ∀ d ∈ disjB b c F ++ E, ∃ A' ∈ d, Sat A' xs)
    (fun L xs h _ _ => by simp at h) (fun xs h => h) hT ⟨xs, hxs ▸ hsat, ?_⟩
  rw [← hxs]
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · exact hG d hd
  · exact hE d hd

end BridgePlan.Finite2
