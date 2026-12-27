import P.QA.SU
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic

/-!
# QA/Blocks — two steps of `thm:w3-blocks` (w3-mono.tex l.252–315)

* `blocks_b`: (b) of the theorem, last step: a unitary matrix commuting with `su(n)` is a scalar of modulus one
  (`g_i⁻¹ T_ij⁻¹ g_j T_ij` in the source).
* `eq_one_of_smul_eq`: the multiplicity step of (c): if `c • A = B` and the fixed spaces of `A` and `B` have total
  dimension larger than the space, then `c = 1` (applied to `A = R_i`, `B = T_ij⁻¹ R_j T_ij`, whose eigenvalue `1`
  has multiplicity `m − 1`, with `2(m − 1) > m` for `m ≥ 3`).
-/

open Matrix Module

namespace QA

theorem blocks_b {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h : ∀ X ∈ suSet n, Commute X M) : ∃ c : ℂ, ‖c‖ = 1 ∧ M = c • 1 ∨ n = 0 := by
  obtain ⟨c, hc⟩ := commutant_su h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact ⟨0, Or.inr hn⟩
  refine ⟨c, Or.inl ⟨?_, ?_⟩⟩
  · have hu := (mem_unitaryGroup_iff.mp hM)
    rw [← hc] at hu
    have := congrFun (congrFun hu ⟨0, hn⟩) ⟨0, hn⟩
    simp only [scalar_apply, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_apply_eq, one_apply_eq, Pi.star_apply] at this
    have h2 : Complex.normSq c = 1 := by
      rw [Complex.star_def, Complex.mul_conj] at this; exact_mod_cast this
    rw [Complex.normSq_eq_norm_sq] at h2
    nlinarith [norm_nonneg c]
  · rw [← hc, scalar_apply, smul_one_eq_diagonal]

theorem eq_one_of_smul_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A B : V →ₗ[K] V} {c : K} (hAB : c • A = B)
    (hdim : finrank K V < finrank K (LinearMap.ker (A - 1)) + finrank K (LinearMap.ker (B - 1))) :
    c = 1 := by
  set P := LinearMap.ker (A - 1)
  set Q := LinearMap.ker (B - 1)
  have hPQ : P ⊓ Q ≠ ⊥ := by
    intro h
    have := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [h, finrank_bot, add_zero] at this
    have := Submodule.finrank_le (P ⊔ Q)
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hPQ
  have hA : A v = v := by
    have := (Submodule.mem_inf.mp hv).1
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this; simpa using this
  have hB : B v = v := by
    have := (Submodule.mem_inf.mp hv).2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this; simpa using this
  have : (c - 1) • v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    calc c • v = (c • A) v := by rw [LinearMap.smul_apply, hA]
      _ = v := by rw [hAB, hB]
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv0)

end QA
