import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# S3/GraphPtJoinB — general position on the moment curve; clearing the denominators of a polynomial
-/

noncomputable section

namespace S3.GPt

/-- finitely many linear forms on `ℂ^ι`, one of which vanishes at each of more than `|Δ| · |ι|` points of the
moment curve: one of them is zero -/
theorem exists_form_eq_zero {ι U : Type*} [Fintype ι] [DecidableEq ι] (Δ : Finset U)
    (m : U → (ι → ℂ) →ₗ[ℂ] ℂ) (idx : ι → ℕ) (hidx : Function.Injective idx)
    (hb : ∀ j, idx j < Fintype.card ι) (S : Finset ℂ) (hS : Δ.card * Fintype.card ι < S.card)
    (h : ∀ s ∈ S, ∃ u ∈ Δ, m u (fun j => s ^ idx j) = 0) : ∃ u ∈ Δ, m u = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let P : U → Polynomial ℂ := fun u =>
    ∑ j, Polynomial.monomial (idx j) (m u (fun b => if j = b then 1 else 0))
  have heval : ∀ u (s : ℂ), (P u).eval s = m u (fun j => s ^ idx j) := by
    intro u s
    rw [LinearMap.pi_apply_eq_sum_univ (m u) (fun j => s ^ idx j)]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, smul_eq_mul]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hne : ∀ u ∈ Δ, P u ≠ 0 := by
    intro u hu h0
    apply hcon u hu
    have hc : ∀ j, m u (fun b => if j = b then 1 else 0) = 0 := by
      intro j
      have := congrArg (fun q => q.coeff (idx j)) h0
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single j] at this
      · simpa using this
      · intro i _ hij
        exact Finsupp.single_eq_of_ne (fun h => hij (hidx h.symm))
      · intro hj; exact absurd (Finset.mem_univ j) hj
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ (m u) x]
    simp [hc]
  have hdeg : ∀ u, (P u).natDegree ≤ Fintype.card ι := by
    intro u
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (hb j).le
  have hprod : (∏ u ∈ Δ, P u) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  apply hprod
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
  · intro s hs
    obtain ⟨u, hu, hz⟩ := h s hs
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hu ((heval u s).trans hz)
  · calc (∏ u ∈ Δ, P u).natDegree ≤ ∑ u ∈ Δ, (P u).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _u ∈ Δ, Fintype.card ι := Finset.sum_le_sum (fun u _ => hdeg u)
      _ = Δ.card * Fintype.card ι := by simp
      _ < S.card := hS

/-- a polynomial over the fraction field, with the denominators cleared -/
theorem exists_presentation {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (Q : Polynomial K) :
    ∃ D : R, D ≠ 0 ∧ ∃ N : Polynomial R,
      N.map (algebraMap R K) = Polynomial.C (algebraMap R K D) * Q := by
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) Q
  refine ⟨b, nonZeroDivisors.ne_zero hbM, _, hb.trans ?_⟩
  rw [Polynomial.C_mul', algebraMap_smul]

end S3.GPt
