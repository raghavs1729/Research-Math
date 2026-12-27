import P.Bridge.Finite2.Runs3.SysB
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Points as valuations, and the value of the builder forms

`pt N v = [v 0, …, v (N-1)]`. For forms built by `SysB` (all of length `N = NL b c`), `dot f (pt N v)` is the
expected linear expression in `v` (`dot_uvec`, `dot_sub`, `dot_sumF`).
-/

open Finset

namespace BridgePlan.Finite2.SysB

open Cert

def pt (N : ℕ) (v : ℕ → ℤ) : List ℤ := (List.range N).map v

theorem dot_append {a b : List ℤ} (c d : List ℤ) (h : a.length = b.length) :
    dot (a ++ c) (b ++ d) = dot a b + dot c d := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simp
    | cons _ _ => simp at h
  | cons x xs ih => cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append, dot_cons, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
      rw [ih h]; ring

theorem dot_range_map (N : ℕ) (f g : ℕ → ℤ) :
    dot ((List.range N).map f) ((List.range N).map g) = ∑ j ∈ range N, f j * g j := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, dot_append _ _ (by simp), ih,
      Finset.sum_range_succ]
    simp [dot_cons]

theorem dot_uvec (N i : ℕ) (v : ℕ → ℤ) (hi : i < N) : dot (uvec N i) (pt N v) = v i := by
  unfold uvec pt
  rw [dot_range_map, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

theorem dot_sub (f g x : List ℤ) : dot (sub f g) x = dot f x - dot g x := by
  unfold sub; rw [dot_addF, dot_smul]; ring

theorem dot_zeroF (N : ℕ) (x : List ℤ) : dot (zeroF N) x = 0 := by
  induction N generalizing x with
  | zero => simp [zeroF]
  | succ n ih =>
    cases x with
    | nil => simp
    | cons a as => simp only [zeroF, List.replicate_succ, dot_cons] at ih ⊢; rw [ih]; ring

theorem dot_sumF (N : ℕ) (l : List Form) (x : List ℤ) :
    dot (sumF N l) x = (l.map fun f => dot f x).sum := by
  induction l with
  | nil => simp [sumF, dot_zeroF]
  | cons f l ih => simp only [sumF, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢; rw [dot_addF, ih]

end BridgePlan.Finite2.SysB
