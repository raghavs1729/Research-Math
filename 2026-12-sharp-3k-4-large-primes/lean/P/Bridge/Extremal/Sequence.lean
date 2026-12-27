import P.Bridge.Extremal.Port
import P.Bridge.Extremal.Hyps
import Mathlib.Data.Nat.Nth

/-!
# B1 items 1.1, 1.2, 1.4: the extremal sequence

* `largePrime_of_trio'` deduces the large-prime theorem from the trio form.
* `failSeq_of_infinite'` extracts a failure sequence from an infinite set of failing primes.
* `density_window'` bounds the density under the named hypothesis `T63Hyp`
  (lowdensity `trio_T63`); the lower bound `4R − 3 ≤ p` needs nothing.
-/

set_option linter.unusedSectionVars false

open Finset Filter
open scoped Pointwise

namespace BridgePlan

open LowDensity

/-- 1.1: the final theorem follows from the trio form at all large primes. -/
theorem largePrime_of_trio' (h : ∃ P0 : ℕ, ∀ (p : ℕ) (hp : p.Prime), P0 ≤ p →
    @TrioConjecture p ⟨hp⟩) : LargePrimeTheorem := by
  obtain ⟨P0, h⟩ := h
  refine ⟨P0, fun p hp hP => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  intro A B hyp
  exact Port.concl_of_trio_cond (fun p _ => P0 ≤ p)
    (fun p hp' A B C hadm hq => h p hp'.out hq A B C hadm) p A B hyp hP

/-- 1.2: sorting the sides of an extremal failure by size. -/
theorem exists_sorted {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    ∃ A' B' C' : Finset (ZMod p), Extremal A' B' C' ∧ A'.card ≤ B'.card ∧ B'.card ≤ C'.card := by
  rcases le_total A.card B.card with h1 | h1 <;> rcases le_total B.card C.card with h2 | h2 <;>
    rcases le_total A.card C.card with h3 | h3
  · exact ⟨A, B, C, h, h1, h2⟩
  · exact ⟨A, B, C, h, h1, h2⟩
  · exact ⟨A, C, B, Port.extremal_rotate (Port.extremal_swap h), h3, h2⟩
  · exact ⟨C, A, B, Port.extremal_rotate (Port.extremal_rotate h), h3, h1⟩
  · exact ⟨B, A, C, Port.extremal_swap h, h1, h3⟩
  · exact ⟨B, C, A, Port.extremal_rotate h, h2, h3⟩
  · exact ⟨C, B, A, Port.extremal_rotate (Port.extremal_rotate (Port.extremal_swap h)), h2, h1⟩
  · exact ⟨C, B, A, Port.extremal_rotate (Port.extremal_rotate (Port.extremal_swap h)), h2, h1⟩

/-- 1.1–1.2: infinitely many failing primes give a sequence of sorted extremal failures. -/
theorem failSeq_of_infinite'
    (h : Set.Infinite {p : ℕ | ∃ hp : p.Prime, ¬ @TrioConjecture p ⟨hp⟩}) :
    Nonempty FailSeq := by
  classical
  set S := {p : ℕ | ∃ hp : p.Prime, ¬ @TrioConjecture p ⟨hp⟩} with hS
  have hinf : {x | x ∈ S}.Infinite := h
  let q : ℕ → ℕ := Nat.nth (· ∈ S)
  have hq : ∀ n, q n ∈ S := fun n => Nat.nth_mem_of_infinite hinf n
  have hfact : ∀ n, Fact (q n).Prime := fun n => ⟨(hq n).1⟩
  have key : ∀ n, ∃ T : Finset (ZMod (q n)) × Finset (ZMod (q n)) × Finset (ZMod (q n)),
      @Extremal (q n) (hfact n) T.1 T.2.1 T.2.2 ∧ T.1.card ≤ T.2.1.card ∧
        T.2.1.card ≤ T.2.2.card := by
    intro n
    have := hfact n
    obtain ⟨_, hn⟩ := hq n
    simp only [TrioConjecture, not_forall] at hn
    obtain ⟨A, B, C, hadm, hns⟩ := hn
    obtain ⟨A', B', C', hext, -⟩ := Port.exists_extremal (⟨hadm, hns⟩ : Bad A B C)
    obtain ⟨A'', B'', C'', hext', h1, h2⟩ := exists_sorted hext
    exact ⟨(A'', B'', C''), hext', h1, h2⟩
  choose T hT using key
  exact ⟨FailSeq.mk q hfact (Nat.nth_strictMono hinf) (fun n => (T n).1) (fun n => (T n).2.1)
    (fun n => (T n).2.2) (fun n => (hT n).1) (fun n => (hT n).2.1) (fun n => (hT n).2.2)⟩

/-- The fixed ultrafilter is finer than `atTop`. -/
theorem uf_le_atTop : Uf ≤ (atTop : Filter ℕ) :=
  (hyperfilter_le_cofinite).trans Nat.cofinite_eq_atTop.le

/-- Primes of a failure sequence eventually exceed any bound, along `Uf`. -/
theorem FailSeq.eventually_ge (F : FailSeq) (N : ℕ) : ∀ᶠ n in Uf, N ≤ F.p n :=
  (F.mono.tendsto_atTop.eventually_ge_atTop N).filter_mono uf_le_atTop

/-- Lower bound of 1.4: `4R − 3 ≤ p`, the sum of the size tests. -/
theorem FailSeq.four_R_le (F : FailSeq) (n : ℕ) : 4 * (F.r n + 3) - 3 ≤ (F.p n : ℤ) := by
  have := F.fact n
  obtain ⟨⟨-, -, -, -, cA, cB, cC⟩, -⟩ := (F.extremal n).bad
  have d1 := Port.delta_nonneg (trioR (F.A n) (F.B n) (F.C n)) (F.A n) (F.B n) (F.C n)
  have d2 := Port.delta_nonneg (trioR (F.A n) (F.B n) (F.C n)) (F.B n) (F.A n) (F.C n)
  have d3 := Port.delta_nonneg (trioR (F.A n) (F.B n) (F.C n)) (F.C n) (F.A n) (F.B n)
  have hr : F.r n = (F.p n : ℤ) - (F.A n).card - (F.B n).card - (F.C n).card := rfl
  have hr' : trioR (F.A n) (F.B n) (F.C n) = F.r n := rfl
  rw [hr'] at cA cB cC d1 d2 d3
  linarith

/-- 1.4 under the named hypothesis `T63Hyp` (lowdensity `trio_T63`). -/
theorem density_window' (hT : T63Hyp) (F : FailSeq) :
    (∀ n, 4 * (F.r n + 3) - 3 ≤ (F.p n : ℤ)) ∧
    (∀ᶠ n in Uf, 4 * (F.p n : ℤ) < 63 * (F.r n + 3)) ∧
    Tendsto (fun n => F.r n) Uf atTop := by
  obtain ⟨P0, hT⟩ := hT
  have h2 : ∀ᶠ n in Uf, 4 * (F.p n : ℤ) < 63 * (F.r n + 3) := by
    filter_upwards [F.eventually_ge P0] with n hn
    have := F.fact n
    by_contra hc
    exact (F.extremal n).bad.2 (hT (F.p n) hn _ _ _ (F.extremal n).bad.1 (by
      have : trioR (F.A n) (F.B n) (F.C n) = F.r n := rfl
      rw [this]; linarith))
  refine ⟨F.four_R_le, h2, ?_⟩
  rw [tendsto_atTop]
  intro b
  filter_upwards [h2, F.eventually_ge (63 * (b.toNat + 3))] with n hn hp
  have hb := Int.self_le_toNat b
  have hp' : (63 * ((b.toNat : ℤ) + 3)) ≤ F.p n := by exact_mod_cast hp
  linarith

end BridgePlan

#print axioms BridgePlan.largePrime_of_trio'
#print axioms BridgePlan.failSeq_of_infinite'
#print axioms BridgePlan.density_window'
