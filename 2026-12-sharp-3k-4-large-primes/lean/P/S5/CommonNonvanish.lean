import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/-!
# S5/CommonNonvanish — finitely many functions, polynomial along lines, nonzero somewhere on a
subspace, are simultaneously nonzero at one point of it

The "generic point" step of focalroots.md l.58–59 and graphroots.md (one condition at a time, then
all together): on a line through two points the conditions are univariate polynomials, nonzero at one
of the two ends, and a nonzero univariate polynomial has finitely many roots.
-/

open Polynomial

noncomputable section

namespace Circle.S5

theorem exists_common_ne {V ι : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V)
    (P : ι → V → ℂ) (hpoly : ∀ i (y₀ y₁ : V), ∃ p : ℂ[X], ∀ t : ℂ, P i (y₀ + t • y₁) = p.eval t)
    (S : Finset ι) (hne : ∀ i ∈ S, ∃ y ∈ W, P i y ≠ 0) : ∃ y ∈ W, ∀ i ∈ S, P i y ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | insert j S hj ih =>
    obtain ⟨y₀, hy₀W, hy₀⟩ := ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))
    obtain ⟨y₁, hy₁W, hy₁⟩ := hne j (Finset.mem_insert_self j S)
    choose p hp using fun i => hpoly i y₀ (y₁ - y₀)
    have hp0 : ∀ i ∈ insert j S, p i ≠ 0 := by
      intro i hi h
      rcases Finset.mem_insert.mp hi with rfl | hi
      · apply hy₁; have := hp i 1; rw [h, eval_zero, one_smul, add_sub_cancel] at this; exact this
      · apply hy₀ i hi; have := hp i 0; rw [h, eval_zero, zero_smul, add_zero] at this; exact this
    set q := ∏ i ∈ insert j S, p i
    have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr hp0
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    have hqt : q.eval t ≠ 0 := by
      intro h; apply ht; simp [Multiset.mem_toFinset, mem_roots hq, IsRoot, h]
    refine ⟨y₀ + t • (y₁ - y₀), W.add_mem hy₀W (W.smul_mem t (W.sub_mem hy₁W hy₀W)), ?_⟩
    intro i hi
    rw [hp i]
    rw [eval_prod] at hqt
    exact (Finset.prod_ne_zero_iff.mp hqt) i hi

end Circle.S5
