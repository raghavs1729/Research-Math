import Mathlib

/-!
# Shift-monotone interval functions: chord inequality and the dichotomy of w5 Step 6

An interval function `m a b` on `[0,D]` that is additive, bounded by the length, nonnegative and
shift-monotone (`m a (a+h) ≤ m b (b+h)` for `a ≤ b`) satisfies the chord inequality
`m a b * (c - b) ≤ (b - a) * m b c` (`chord`), proved by tiling `[a,b]` and `[b,c]` with intervals of a
common small length. Hence (`dichotomy`), if `m 0 D = D/2`: either `m a b = (b - a)/2` throughout, or
`2 * m s D > D - s` for every `s ∈ (0,D)` (w5 Step 6: a nondecreasing nonconstant profile of mean `1/2`
has average `> 1/2` on every terminal interval).
-/

namespace BridgePlan.Windows.Profile

open Finset

variable {m : ℝ → ℝ → ℝ} {D : ℝ}

structure Hyp (m : ℝ → ℝ → ℝ) (D : ℝ) : Prop where
  add : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ D → m a c = m a b + m b c
  nn : ∀ a b, 0 ≤ a → a ≤ b → b ≤ D → 0 ≤ m a b
  len : ∀ a b, 0 ≤ a → a ≤ b → b ≤ D → m a b ≤ b - a
  mono : ∀ a b h, 0 ≤ a → a ≤ b → 0 < h → b + h < D → m a (a + h) ≤ m b (b + h)

namespace Hyp

variable (H : Hyp m D)
include H

lemma zero {a : ℝ} (ha : 0 ≤ a) (haD : a ≤ D) : m a a = 0 :=
  le_antisymm (by linarith [H.len a a ha le_rfl haD]) (H.nn a a ha le_rfl haD)

lemma mono' {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hbD : b + h ≤ D) :
    m a (a + h) ≤ m b (b + h) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set h' := h - min ε h / 2 with hh'
  have hmin : 0 < min ε h := lt_min hε hh
  have hh'0 : 0 < h' := by have := min_le_right ε h; linarith
  have hh'h : h' < h := by linarith
  have h1 := H.mono a b h' ha hab hh'0 (by linarith)
  have h2 := H.add a (a + h') (a + h) ha (by linarith) (by linarith) (by linarith)
  have h3 := H.len (a + h') (a + h) (by linarith) (by linarith) (by linarith)
  have h4 := H.add b (b + h') (b + h) (by linarith) (by linarith) (by linarith) hbD
  have h5 := H.nn (b + h') (b + h) (by linarith) (by linarith) hbD
  have : min ε h ≤ ε := min_le_left _ _
  linarith

lemma tele {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    ∀ n : ℕ, a + n * h ≤ D →
      ∑ k ∈ range n, m (a + k * h) (a + (k + 1) * h) = m a (a + n * h) := by
  intro n
  induction n with
  | zero => intro hD; simp [H.zero ha (by simpa using hD)]
  | succ n ih =>
    intro hD
    push_cast at hD ⊢
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [sum_range_succ, ih (by nlinarith)]
    rw [H.add a (a + n * h) (a + (n + 1) * h) ha (by nlinarith) (by nlinarith) hD]

/-- **Chord inequality.** -/
theorem chord {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcD : c ≤ D) :
    m a b * (c - b) ≤ (b - a) * m b c := by
  have hAB0 := H.nn a b ha hab (by linarith)
  have hAB1 := H.len a b ha hab (by linarith)
  have hBC0 := H.nn b c (by linarith) hbc hcD
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- tiles of length `h`
  set K := c - a + 1 with hK
  have hK0 : 0 < K := by linarith
  set h := ε / K with hhdef
  have hh : 0 < h := div_pos hε hK0
  have hhK : h * K = ε := by rw [hhdef]; field_simp
  set n₁ := ⌊(b - a) / h⌋₊
  set n₂ := ⌊(c - b) / h⌋₊
  have hn₁ : (n₁ : ℝ) * h ≤ b - a := by
    have := Nat.floor_le (div_nonneg (by linarith : (0:ℝ) ≤ b - a) hh.le)
    rwa [le_div_iff₀ hh] at this
  have hn₁' : b - a < (n₁ + 1) * h := by
    have := Nat.lt_floor_add_one ((b - a) / h); rw [div_lt_iff₀ hh] at this; linarith
  have hn₂ : (n₂ : ℝ) * h ≤ c - b := by
    have := Nat.floor_le (div_nonneg (by linarith : (0:ℝ) ≤ c - b) hh.le)
    rwa [le_div_iff₀ hh] at this
  have hn₂' : c - b < (n₂ + 1) * h := by
    have := Nat.lt_floor_add_one ((c - b) / h); rw [div_lt_iff₀ hh] at this; linarith
  have hn₁0 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
  have hn₂0 : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
  set L := fun k : ℕ => m (a + k * h) (a + (k + 1) * h)
  set R := fun j : ℕ => m (b + j * h) (b + (j + 1) * h)
  have hLR : ∀ k ∈ range n₁, ∀ j ∈ range n₂, L k ≤ R j := by
    intro k hk j hj
    have hk' : (k : ℝ) + 1 ≤ n₁ := by exact_mod_cast mem_range.1 hk
    have hj' : (j : ℝ) + 1 ≤ n₂ := by exact_mod_cast mem_range.1 hj
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have := H.mono' (a := a + k * h) (b := b + j * h) (h := h) (by nlinarith) (by nlinarith) hh
      (by nlinarith)
    simpa [L, R, add_mul, one_mul, add_assoc] using this
  have hdouble : ∑ k ∈ range n₁, ∑ j ∈ range n₂, L k ≤ ∑ k ∈ range n₁, ∑ j ∈ range n₂, R j :=
    sum_le_sum fun k hk => sum_le_sum fun j hj => hLR k hk j hj
  simp only [sum_const, card_range, nsmul_eq_mul] at hdouble
  rw [← mul_sum] at hdouble
  have hSL : ∑ k ∈ range n₁, L k = m a (a + n₁ * h) := H.tele ha hh.le n₁ (by linarith)
  have hSR : ∑ j ∈ range n₂, R j = m b (b + n₂ * h) := H.tele (by linarith) hh.le n₂ (by linarith)
  rw [hSL, hSR] at hdouble
  -- `m a (a + n₁ h) ≥ m a b - h`, `m b (b + n₂ h) ≤ m b c`
  have e1 := H.add a (a + n₁ * h) b ha (by nlinarith) (by linarith) (by linarith)
  have e2 := H.len (a + n₁ * h) b (by nlinarith) (by linarith) (by linarith)
  have e3 := H.add b (b + n₂ * h) c (by linarith) (by nlinarith) (by linarith) hcD
  have e4 := H.nn (b + n₂ * h) c (by nlinarith) (by linarith) hcD
  have hA : m a b - h ≤ m a (a + n₁ * h) := by linarith
  have hB : m b (b + n₂ * h) ≤ m b c := by linarith
  -- combine
  have key : (n₂ : ℝ) * (m a b - h) ≤ n₁ * m b c := by
    calc (n₂ : ℝ) * (m a b - h) ≤ n₂ * m a (a + n₁ * h) := mul_le_mul_of_nonneg_left hA hn₂0
      _ ≤ n₁ * m b (b + n₂ * h) := hdouble
      _ ≤ n₁ * m b c := mul_le_mul_of_nonneg_left hB hn₁0
  -- multiply by `h`
  have key' : (n₂ * h) * (m a b - h) ≤ (n₁ * h) * m b c := by nlinarith
  have hε' : ε = h * K := hhK.symm
  rcases le_or_gt h (m a b) with hmh | hmh
  · have : (c - b - h) * (m a b - h) ≤ (n₂ * h) * (m a b - h) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have : (n₁ * h) * m b c ≤ (b - a) * m b c := mul_le_mul_of_nonneg_right hn₁ hBC0
    nlinarith
  · have : m a b * (c - b) ≤ h * (c - b) := mul_le_mul_of_nonneg_right hmh.le (by linarith)
    have : 0 ≤ (b - a) * m b c := mul_nonneg (by linarith) hBC0
    nlinarith

/-- **Dichotomy** (w5 Step 6). -/
theorem dichotomy (hD : 0 ≤ D) (htot : m 0 D = D / 2) :
    (∀ a b, 0 ≤ a → a ≤ b → b ≤ D → m a b = (b - a) / 2) ∨
      (∀ s, 0 < s → s < D → D - s < 2 * m s D) := by
  by_cases hs : ∀ s, 0 < s → s < D → D - s < 2 * m s D
  · exact Or.inr hs
  left
  push_neg at hs
  obtain ⟨s₀, hs₀, hs₀D, hle⟩ := hs
  -- `F x = m 0 x`; first `F s₀ = s₀ / 2`
  have hsplit := H.add 0 s₀ D le_rfl hs₀.le hs₀D.le le_rfl
  have hc0 := H.chord le_rfl hs₀.le hs₀D.le le_rfl
  have hF0 : m 0 s₀ = s₀ / 2 := by nlinarith
  -- `F x = x / 2` on `[0,D]`
  have hF : ∀ x, 0 ≤ x → x ≤ D → m 0 x = x / 2 := by
    intro x hx hxD
    rcases lt_trichotomy x s₀ with hxs | rfl | hxs
    · rcases hx.eq_or_lt with rfl | hx0
      · rw [H.zero le_rfl hD]; ring
      have c1 := H.chord le_rfl hx hxs.le hs₀D.le
      have c2 := H.chord hx hxs.le hs₀D.le le_rfl
      have a1 := H.add 0 x s₀ le_rfl hx hxs.le hs₀D.le
      have hC : m s₀ D = (D - s₀) / 2 := by linarith
      rw [hC] at c2
      have hB : m x s₀ ≤ (s₀ - x) / 2 := by nlinarith
      have hA1 : x / 2 ≤ m 0 x := by linarith
      have hA2 : m 0 x ≤ x / 2 := by nlinarith
      linarith
    · exact hF0
    · rcases hxD.eq_or_lt with rfl | hxD'
      · exact htot
      have c1 := H.chord le_rfl hs₀.le hxs.le hxD
      have c2 := H.chord le_rfl hx hxD le_rfl
      have a1 := H.add 0 s₀ x le_rfl hs₀.le hxs.le hxD
      have a2 := H.add 0 x D le_rfl hx hxD le_rfl
      have hA1 : x / 2 ≤ m 0 x := by nlinarith
      have hA2 : m 0 x ≤ x / 2 := by nlinarith
      linarith
  intro a b ha hab hbD
  have := H.add 0 a b le_rfl ha hab hbD
  rw [hF a ha (by linarith), hF b (by linarith) hbD] at this
  linarith

end Hyp

end BridgePlan.Windows.Profile
