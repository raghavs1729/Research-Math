import P.Bridge.Finite2.Runs3.DisjSat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

/-!
# The prime cases (B3) at a model point

With `Q = (p - 1) / 2` and `P = p / 5`, a prime `p ≥ 13` satisfies one alternative of `primeCases`:
`p ∈ {13, 17, 19, 23, 29}`, or `p ≥ 31` with `p = 5P + s` (`s = p mod 5 ∈ {1, …, 4}`) and `p = 2Q + 1`.
-/

namespace BridgePlan.Finite2.SysB

open Cert

theorem prime_cases {p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p) :
    p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ 31 ≤ p := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  interval_cases p <;> first | omega | norm_num at hp

theorem goodPrime {b c : ℕ} {st ln : ℕ → ℕ → ℤ} {p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p) :
    ∃ A ∈ primeCases b c, Sat A (mpt b c st ln p (((p : ℤ) - 1) / 2) ((p : ℤ) / 5)) := by
  set x := mpt b c st ln p (((p : ℤ) - 1) / 2) ((p : ℤ) / 5)
  have small : ∀ P : ℤ, (p : ℤ) = P → P ∈ ([13, 17, 19, 23, 29] : List ℤ) →
      ∃ A ∈ primeCases b c, Sat A x := by
    intro P hP hmem
    refine ⟨[sub (vP b c) (cst b c P), sub (cst b c P) (vP b c)], ?_, ?_⟩
    · unfold primeCases
      exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨P, hmem, rfl⟩))
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> rw [dot_sub, dot_vP, dot_cst] <;> omega
  rcases prime_cases hp h13 with h | h | h | h | h | h
  · exact small 13 (by rw [h]; norm_num) (by simp)
  · exact small 17 (by rw [h]; norm_num) (by simp)
  · exact small 19 (by rw [h]; norm_num) (by simp)
  · exact small 23 (by rw [h]; norm_num) (by simp)
  · exact small 29 (by rw [h]; norm_num) (by simp)
  · have h5 : (p : ℤ) % 5 ≠ 0 := by
      intro h0
      have : (5 : ℕ) ∣ p := by exact_mod_cast Int.dvd_of_emod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 this
      omega
    have h2 : (p : ℤ) % 2 = 1 := by
      have := hp.eq_one_or_self_of_dvd 2
      rcases Int.emod_two_eq_zero_or_one (p : ℤ) with h0 | h1
      · have : (2 : ℕ) ∣ p := by exact_mod_cast Int.dvd_of_emod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 this
        omega
      · exact h1
    have hs0 := Int.emod_nonneg (p : ℤ) (by norm_num : (5 : ℤ) ≠ 0)
    have hs1 := Int.emod_lt_of_pos (p : ℤ) (by norm_num : (0 : ℤ) < 5)
    have hd5 := Int.emod_add_ediv_mul (p : ℤ) 5
    have hd2 := Int.emod_add_ediv_mul (p : ℤ) 2
    have hQ : ((p : ℤ) - 1) / 2 = (p : ℤ) / 2 := by omega
    set s := (p : ℤ) % 5
    refine ⟨[sub (cst b c 31) (vP b c), sub (sub (vP b c) (smul 5 (vP5 b c))) (cst b c s),
      smul (-1) (sub (sub (vP b c) (smul 5 (vP5 b c))) (cst b c s)),
      sub (sub (vP b c) (smul 2 (vQ b c))) (one b c),
      smul (-1) (sub (sub (vP b c) (smul 2 (vQ b c))) (one b c))], ?_, ?_⟩
    · unfold primeCases
      have hsm : s ∈ ([1, 2, 3, 4] : List ℤ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hsm, rfl⟩))
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · rw [dot_sub, dot_vP, dot_cst]; omega
      · rw [dot_sub, dot_sub, dot_vP, dot_smul, dot_vP5, dot_cst]; omega
      · rw [dot_smul, dot_sub, dot_sub, dot_vP, dot_smul, dot_vP5, dot_cst]; omega
      · rw [dot_sub, dot_sub, dot_vP, dot_smul, dot_vQ, dot_one]; omega
      · rw [dot_smul, dot_sub, dot_sub, dot_vP, dot_smul, dot_vQ, dot_one]; omega

end BridgePlan.Finite2.SysB
