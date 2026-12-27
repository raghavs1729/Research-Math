import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# QA/DimCheck — DC2, the arithmetic core of the dimension check of the second variation

LARGEPRIMES §9 (9.3); paper part w3-second.tex, end of the proof of `thm:w3-second`.
-/

namespace QA

/-- **DC2** as stated in `Circle/QSmallStatements.lean` (`dimCheck2`). -/
theorem dimCheck2_proof : (∀ M : ℕ, 9 < M → (8 : ℝ) < 9 * ((M : ℝ) - 1) / M) ∧
    ∀ k : ℕ, ¬ (3 ∣ 8 * 2 ^ k) := by
  refine ⟨fun M hM => ?_, fun k h => ?_⟩
  · have h : (9 : ℝ) < M := by exact_mod_cast hM
    rw [lt_div_iff₀ (by linarith)]; linarith
  · have h2 : 8 * 2 ^ k = 2 ^ (k + 3) := by rw [pow_add]; ring
    rw [h2] at h
    have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
    omega

theorem add_div_add_ge_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
  nlinarith [sq_nonneg (a - b)]

/-- `(a + b + c)(1/a + 1/b + 1/c) ≥ 9` -/
theorem sum_mul_sum_inv_ge {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    9 ≤ (a + b + c) * (1 / a + 1 / b + 1 / c) := by
  have e : (a + b + c) * (1 / a + 1 / b + 1 / c) =
      3 + (a / b + b / a) + (a / c + c / a) + (b / c + c / b) := by
    field_simp; ring
  rw [e]
  linarith [add_div_add_ge_two ha hb, add_div_add_ge_two ha hc, add_div_add_ge_two hb hc]

/-- **the count at the end of the second variation** (w3-second.tex, proof of `thm:w3-second`):
weight `q Σ 1/m_i ≤ 8ν` and `q ≥ (M − 1)ν` with all `m_i ≥ 3` force `M = 9`, `m_i = 3`, `q = 8ν`. -/
theorem weights_count {m₁ m₂ m₃ ν q : ℕ} (h₁ : 3 ≤ m₁) (h₂ : 3 ≤ m₂) (h₃ : 3 ≤ m₃) (hν : 0 < ν)
    (hq : (m₁ + m₂ + m₃ - 1) * ν ≤ q)
    (hw : (q : ℝ) * (1 / m₁ + 1 / m₂ + 1 / m₃) ≤ 8 * ν) :
    m₁ = 3 ∧ m₂ = 3 ∧ m₃ = 3 ∧ q = 8 * ν := by
  have a1 : (3 : ℝ) ≤ m₁ := by exact_mod_cast h₁
  have a2 : (3 : ℝ) ≤ m₂ := by exact_mod_cast h₂
  have a3 : (3 : ℝ) ≤ m₃ := by exact_mod_cast h₃
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν
  have hcs := sum_mul_sum_inv_ge (a := m₁) (b := m₂) (c := m₃) (by linarith) (by linarith)
    (by linarith)
  set M : ℝ := (m₁ : ℝ) + m₂ + m₃
  set s : ℝ := 1 / (m₁ : ℝ) + 1 / m₂ + 1 / m₃
  have hM : (0 : ℝ) < M := by positivity
  have hq' : (M - 1) * ν ≤ q := by
    have : ((m₁ + m₂ + m₃ - 1 : ℕ) : ℝ) = M - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast hq
  -- `9 q ≤ 8 ν M`
  have h9 : 9 * (q : ℝ) ≤ 8 * ν * M := by
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcs hq0, mul_le_mul_of_nonneg_left hw hM.le]
  have hM9 : M ≤ 9 := by nlinarith
  have e1 : m₁ = 3 := by
    have : (m₁ : ℝ) ≤ 3 := by simp only [M] at hM9; linarith
    exact_mod_cast le_antisymm this a1
  have e2 : m₂ = 3 := by
    have : (m₂ : ℝ) ≤ 3 := by simp only [M] at hM9; linarith
    exact_mod_cast le_antisymm this a2
  have e3 : m₃ = 3 := by
    have : (m₃ : ℝ) ≤ 3 := by simp only [M] at hM9; linarith
    exact_mod_cast le_antisymm this a3
  subst e1 e2 e3
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hw' : (q : ℝ) ≤ 8 * ν := by norm_num at hw; linarith
  have h1 : q ≤ 8 * ν := by exact_mod_cast hw'
  omega

/-- **the contradiction of the second variation**: in the situation of `weights_count`, a block of one list
forces `3 ∣ q` (its weight is `q/3`), impossible for `ν = 2^{n₀}`. -/
theorem weights_contra {m₁ m₂ m₃ q n₀ : ℕ} (h₁ : 3 ≤ m₁) (h₂ : 3 ≤ m₂) (h₃ : 3 ≤ m₃)
    (hq : (m₁ + m₂ + m₃ - 1) * 2 ^ n₀ ≤ q)
    (hw : (q : ℝ) * (1 / m₁ + 1 / m₂ + 1 / m₃) ≤ 8 * (2 ^ n₀ : ℕ)) (h3 : 3 ∣ q) : False := by
  obtain ⟨-, -, -, hq8⟩ := weights_count h₁ h₂ h₃ (by positivity) hq hw
  rw [hq8] at h3
  exact dimCheck2_proof.2 n₀ h3

end QA
