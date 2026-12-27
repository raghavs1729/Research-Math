import P.Bridge.Finite.LF2

/-!
# Lemma L, a neighbour of an endpoint in `B`, Case 1: `1 ∈ B` is inner (w4b l.991–1004)

Then `L = F ∩ [0, q) = [0, z]` with `2 ≤ z < q`, `2` is outer, and `A` has at most three runs in
step `1` (if `m − 1 ∈ F`) or in step `2` (otherwise).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace LQ

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : LQ l m a b p q A B)
include h

theorem case1 (h1B : 1 ∈ B) (hin : ¬ outer q m A B 1) : FewRuns A B m := by
  obtain ⟨z, hzF, hzB, hz0, hzu⟩ := h.exists_z
  have hq1 := h.hq1; have hq2 := h.hq2; have hmg := h.ld.m_ge
  have hFB : ∀ x, inF q m A x → x ≠ z → x ∈ B := fun x hx hxz => by
    by_contra hb; exact hxz (hzu x hx hb)
  have h0F : inF q m A 0 := h.inF_of_B h.ld.h0B (by omega)
  have h1F : inF q m A 1 := h.inF_of_B h1B (by omega)
  have hq2' : 2 ≤ q := by
    by_contra hc
    have : q = 1 := by omega
    rw [← this] at h1F; exact h.q_notF h1F
  have hsucc : ∀ y, inF q m A y → y ≠ z → 0 ≤ y → y < q → y + 1 < q ∧ inF q m A (y + 1) := by
    intro y hy hyz hy0 hyq
    have hyB := hFB y hy hyz
    have := h.F2_inner h1F (by norm_num) hin hyB (by omega) (Or.inl (by omega))
    rw [Int.emod_eq_of_lt (by omega) (by omega), add_comm] at this
    have hne : y + 1 ≠ q := fun e => h.q_notF (e ▸ this)
    exact ⟨by omega, this⟩
  have hzq : z < q := by
    by_contra hzq
    have hzq' : q ≠ z := fun e => h.q_notF (e ▸ hzF)
    have := pred_up (fun t => inF q m A t) 0 (q - 1) h0F
      (fun w hw hw0 hwq => (hsucc w hw (by omega) hw0 (by omega)).2) (q - 1) (by omega) le_rfl
    have := (hsucc (q - 1) this (by omega) (by omega) (by omega)).1
    omega
  have hL : ∀ y, 0 ≤ y → y < q → (inF q m A y ↔ y ≤ z) := by
    intro y hy0 hyq; constructor
    · intro hy; by_contra hyz; push Not at hyz
      have := pred_up (fun t => inF q m A t) y (q - 1) hy
        (fun w hw hw0 hwq => (hsucc w hw (by omega) (by omega) (by omega)).2) (q - 1) (by omega) le_rfl
      have := (hsucc (q - 1) this (by omega) (by omega) (by omega)).1; omega
    · intro hyz
      exact pred_up (fun t => inF q m A t) 0 z h0F
        (fun w hw hw0 hwz => (hsucc w hw (by omega) hw0 (by omega)).2) y hy0 hyz
  have hz2 : 2 ≤ z := by
    by_contra hc
    have : z = 1 := by omega
    exact hzB (this ▸ h1B)
  have h2F : inF q m A 2 := (hL 2 (by norm_num) (by omega)).2 hz2
  have ho2 : outer q m A B 2 := by
    by_contra hin2
    have hzB' : z - 1 ∈ B := hFB (z - 1) ((hL _ (by omega) (by omega)).2 (by omega)) (by omega)
    have := h.F2_inner h2F (by norm_num) hin2 hzB' (by omega) (Or.inl (by omega))
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    rcases lt_or_eq_of_le (show 2 + (z - 1) ≤ q by omega) with hlt | heq
    · have := (hL _ (by omega) hlt).1 this; omega
    · rw [heq] at this; exact h.q_notF this
  have hAlow : ∀ s, 0 ≤ s → s < q → (s ∈ A ↔ s < q - z) := by
    intro s hs0 hsq
    have h5 := h.F5_low hs0 hsq
    by_cases hs : s = 0
    · subst hs; simp only [sub_zero] at h5
      constructor
      · intro _; omega
      · intro _; by_contra hA; exact h.q_notF (h5.2 hA)
    · rw [← not_iff_not, ← h5, hL _ (by omega) (by omega)]; omega
  have hAup : ∀ t, 1 ≤ t → t < m - q → (q + t ∈ A ↔ ¬ inF q m A (m - t)) := by
    intro t h1 h2; rw [h.F5_up h1 h2, not_not]
  have hUB : ∀ t, 1 ≤ t → t < m - q → inF q m A (m - t) → m - t ∈ B :=
    fun t h1 h2 ht => hFB _ ht (by omega)
  have h5a : ∀ t, 3 ≤ t → t < m - q → inF q m A (m - t) → inF q m A (m - (t - 2)) := by
    intro t ht3 htM ht
    have := h.F4a h2F (by omega) ho2 (hUB t (by omega) htM ht) (by omega) htM
    rwa [show 2 - t = -(t - 2) by ring, emod_neg_add (by omega) (by omega)] at this
  have hqA : q ∉ A := h.q_notA
  have hAm : ∀ w ∈ A, w ≤ m - 1 := fun w hw => (h.ld.A_bd hw).2
  have hA0 : ∀ w ∈ A, 0 ≤ w := fun w hw => (h.ld.A_bd hw).1
  by_cases hU1 : inF q m A (m - 1)
  · -- `1 ∈ U`: at most three `1`-runs
    have hqm1 : q < m - 1 := by
      by_contra hc
      have : m - 1 = q := by omega
      rw [this] at hU1; exact h.q_notF hU1
    have hm1B : m - 1 ∈ B := hUB 1 le_rfl (by omega) hU1
    have claim : ∀ t, 2 ≤ t → t ≤ m - q - 2 → inF q m A (m - t) → inF q m A (m - (t - 1)) := by
      intro t ht2 htM ht
      by_contra hn
      by_cases ho : outer q m A B (m - t)
      · have := h.F4b ht ho (by omega) (by omega) h1B (by norm_num) (by omega)
        rw [show 1 - t = -(t - 1) by ring, emod_neg_add (by omega) (by omega)] at this
        exact hn this
      · have h3 := h.F4c ht ho (by omega) (show m - 1 ∈ B from hm1B) le_rfl (by omega)
        have := h5a (t + 1) (by omega) (by omega) h3
        rw [show t + 1 - 2 = t - 1 by ring] at this
        exact hn this
    -- starts above `q + 1` are unique
    have hst : ∀ w ∈ A, w - 1 ∉ A → q + 2 ≤ w → ∀ w' ∈ A, w' - 1 ∉ A → q + 2 ≤ w' → w = w' := by
      have key : ∀ w ∈ A, w - 1 ∉ A → q + 2 ≤ w → ∀ w' ∈ A, w' - 1 ∉ A → q + 2 ≤ w' → ¬ w < w' := by
        intro w hw hw1 hwq w' hw' hw1' hwq' hlt
        have hw'm := hAm w' hw'
        have e1 : inF q m A (m - (w' - q - 1)) := by
          have := (hAup (w' - q - 1) (by omega) (by omega)).not.1 (by rwa [show q + (w' - q - 1) = w' - 1 by ring])
          exact not_not.1 this
        have e2 := pred_down (fun t => inF q m A (m - t)) (w' - q - 1) (w - q - 1) e1
          (fun t ht h1 h2 => by
            have := claim t (by omega) (by omega) ht
            exact this) (w - q) (by omega) (by omega)
        exact (hAup (w - q) (by omega) (by omega)).1 (by rwa [show q + (w - q) = w by ring]) e2
      intro w hw hw1 hwq w' hw' hw1' hwq'
      rcases lt_trichotomy w w' with hlt | heq | hgt
      · exact absurd hlt (key w hw hw1 hwq w' hw' hw1' hwq')
      · exact heq
      · exact absurd hgt (key w' hw' hw1' hwq' w hw hw1 hwq)
    have hlow : ∀ w ∈ A, w - 1 ∉ A → w ≤ q + 1 → w = 0 ∨ w = q + 1 := by
      intro w hw hw1 hwq
      have := hA0 w hw
      by_cases hw0 : w = 0
      · left; exact hw0
      · right
        by_contra hne
        have hwq' : w < q := by
          rcases lt_or_eq_of_le (show w ≤ q by omega) with h' | h'
          · exact h'
          · exact absurd (h' ▸ hw) hqA
        have := (hAlow w (by omega) hwq').1 hw
        exact hw1 ((hAlow (w - 1) (by omega) (by omega)).2 (by omega))
    refine ⟨1, le_rfl, by omega, Or.inl ?_⟩
    by_cases hex : ∃ w ∈ A, w - 1 ∉ A ∧ q + 2 ≤ w
    · obtain ⟨w0, hw0, hw01, hw0q⟩ := hex
      apply zruns_le_three' A 1 0 (q + 1) w0
      intro w hw hw1
      by_cases hwq : w ≤ q + 1
      · rcases hlow w hw hw1 hwq with e | e
        · left; exact e
        · right; left; exact e
      · right; right; exact hst w hw hw1 (by omega) w0 hw0 hw01 hw0q
    · push Not at hex
      apply zruns_le_three' A 1 0 (q + 1) 0
      intro w hw hw1
      have := hex w hw hw1
      rcases hlow w hw hw1 (by omega) with e | e
      · left; exact e
      · right; left; exact e
  · -- `1 ∉ U`: `U` is even
    have heven : ∀ t, 1 ≤ t → t < m - q → inF q m A (m - t) → t % 2 = 0 := by
      intro t ht1 htM ht
      have := pred_down2 (fun t => 1 ≤ t ∧ t < m - q ∧ inF q m A (m - t)) 1
        (fun w ⟨h1, h2, h3⟩ hw => ⟨by omega, by omega, h5a w (by omega) h2 h3⟩) t ht1 ⟨ht1, htM, ht⟩
      by_contra hodd
      rw [show (t - 1) % 2 = 0 by omega, add_zero] at this
      exact hU1 this.2.2
    have hlow2 : ∀ w ∈ A, w < q → 2 ≤ w → w - 2 ∈ A := by
      intro w hw hwq hw2
      exact (hAlow (w - 2) (by omega) (by omega)).2 (by have := (hAlow w (by omega) hwq).1 hw; omega)
    by_cases hU : ∃ t, 1 ≤ t ∧ t < m - q ∧ inF q m A (m - t)
    · obtain ⟨t0, ht01, ht0M, ht0⟩ := hU
      have ht0e := heven t0 ht01 ht0M ht0
      have hU2 : inF q m A (m - 2) := by
        have := pred_down2 (fun t => 2 ≤ t ∧ t < m - q ∧ inF q m A (m - t)) 2
          (fun w ⟨h1, h2, h3⟩ hw => ⟨by omega, by omega, h5a w (by omega) h2 h3⟩) t0 (by omega)
          ⟨by omega, ht0M, ht0⟩
        rw [show (t0 - 2) % 2 = 0 by omega, add_zero] at this
        exact this.2.2
      have hin2 : ¬ outer q m A B (m - 2) := by
        intro ho
        have := h.F4b hU2 ho (by norm_num) (by omega) h1B (by norm_num) (by omega)
        rw [show (1 : ℤ) - 2 = -1 by norm_num, emod_neg_add (by norm_num) (by omega)] at this
        exact hU1 this
      have hall : ∀ n : ℕ, 2 ≤ 2 * (n : ℤ) + 2 → 2 * (n : ℤ) + 2 < m - q →
          inF q m A (m - (2 * n + 2)) := by
        intro n
        induction n with
        | zero => intro _ _; simpa using hU2
        | succ n ih =>
          intro _ hlt
          push_cast at hlt ⊢
          have := ih (by omega) (by omega)
          have h3 := h.F4c hU2 hin2 (by norm_num) (hUB _ (by omega) (by omega) this) (by omega)
            (by omega)
          rwa [show 2 + (2 * (n : ℤ) + 2) = 2 * ((n : ℤ) + 1) + 2 by ring] at h3
      have hUe : ∀ t, 1 ≤ t → t < m - q → (inF q m A (m - t) ↔ t % 2 = 0) := by
        intro t h1 h2
        constructor
        · exact heven t h1 h2
        · intro he
          have := hall ((t - 2) / 2).toNat (by omega) (by omega)
          rwa [show 2 * (((t - 2) / 2).toNat : ℤ) + 2 = t by omega] at this
      refine ⟨2, by norm_num, by omega, Or.inl ?_⟩
      apply zruns_le_three' A 2 0 1 (q + 1)
      intro w hw hw2
      have := hA0 w hw; have := hAm w hw
      by_cases hwq : w < q
      · by_cases hw' : 2 ≤ w
        · exact absurd (hlow2 w hw hwq hw') hw2
        · omega
      · have hwq' : q < w := lt_of_le_of_ne (not_lt.1 hwq) (fun e => hqA (e ▸ hw))
        by_cases hw1 : w = q + 1
        · right; right; exact hw1
        · exfalso
          have hodd := (hAup (w - q) (by omega) (by omega)).1 (by rwa [show q + (w - q) = w by ring])
          rw [hUe _ (by omega) (by omega)] at hodd
          apply hw2
          have := (hAup (w - q - 2) (by omega) (by omega)).2 (by
            rw [hUe _ (by omega) (by omega)]; omega)
          rwa [show q + (w - q - 2) = w - 2 by ring] at this
    · push Not at hU
      refine ⟨1, le_rfl, by omega, Or.inl ?_⟩
      apply zruns_le_three' A 1 0 (q + 1) 0
      intro w hw hw1
      have := hA0 w hw; have := hAm w hw
      by_cases hwq : w < q
      · by_cases hw0 : w = 0
        · left; exact hw0
        · exfalso; have := (hAlow w (by omega) hwq).1 hw
          exact hw1 ((hAlow (w - 1) (by omega) (by omega)).2 (by omega))
      · have hwq' : q < w := lt_of_le_of_ne (not_lt.1 hwq) (fun e => hqA (e ▸ hw))
        by_cases hw2 : w = q + 1
        · right; left; exact hw2
        · exfalso; apply hw1
          have := (hAup (w - 1 - q) (by omega) (by omega)).2 (hU _ (by omega) (by omega))
          rwa [show q + (w - 1 - q) = w - 1 by ring] at this

end LQ

end BridgePlan.Finite
