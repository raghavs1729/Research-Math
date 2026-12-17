/-
(T63) with an explicit threshold: Conjecture 1.2 of arXiv:2402.15028v1 (both tentative corrections, as
formalised in `Statement.lean`) holds for every prime `p ≥ 690000` whenever `4p ≥ 63 (r + 3)`.

The proof does not use the triangle removal lemma. Its main step is Theorem E of
`largeprime/EFFECTIVE.md`: an extremal failure with `R = r + 3 ≥ 3000` and `a ≤ b ≤ c` has
`p < (63/4) R` or `p > 230 R`. Theorem E is the case analysis below over the scaled sizes
`(λ, μ) = (a/R, b/R)`, which lie in `Ω = {1 ≤ λ ≤ μ ≤ min(2λ, 3)}`; each of the 43 cells of
`Cells/C*.lean` (`cellN_false`) rules out its part of `Ω` by a certificate for `Extremal.adaptive_bound`
(`Cell.lean`), whose polynomial inequalities are discharged by exact Positivstellensatz identities
(`ring`, `positivity`, `nlinarith`) and by the kernel-checked Bernstein verifier `BernZ.lean`
(`decide +kernel`; no `native_decide`).
-/
import LowDensity.LargePrime.T63
import LowDensity.LargePrime.Cells.C0
import LowDensity.LargePrime.Cells.C1
import LowDensity.LargePrime.Cells.C2
import LowDensity.LargePrime.Cells.C3
import LowDensity.LargePrime.Cells.C4
import LowDensity.LargePrime.Cells.C5
import LowDensity.LargePrime.Cells.C6
import LowDensity.LargePrime.Cells.C7
import LowDensity.LargePrime.Cells.C8
import LowDensity.LargePrime.Cells.C9
import LowDensity.LargePrime.Cells.C10
import LowDensity.LargePrime.Cells.C11
import LowDensity.LargePrime.Cells.C12
import LowDensity.LargePrime.Cells.C13
import LowDensity.LargePrime.Cells.C14
import LowDensity.LargePrime.Cells.C15
import LowDensity.LargePrime.Cells.C16
import LowDensity.LargePrime.Cells.C17
import LowDensity.LargePrime.Cells.C18
import LowDensity.LargePrime.Cells.C19
import LowDensity.LargePrime.Cells.C20
import LowDensity.LargePrime.Cells.C21
import LowDensity.LargePrime.Cells.C22
import LowDensity.LargePrime.Cells.C23
import LowDensity.LargePrime.Cells.C24
import LowDensity.LargePrime.Cells.C25
import LowDensity.LargePrime.Cells.C26
import LowDensity.LargePrime.Cells.C27
import LowDensity.LargePrime.Cells.C28
import LowDensity.LargePrime.Cells.C29
import LowDensity.LargePrime.Cells.C30
import LowDensity.LargePrime.Cells.C31
import LowDensity.LargePrime.Cells.C32
import LowDensity.LargePrime.Cells.C33
import LowDensity.LargePrime.Cells.C34
import LowDensity.LargePrime.Cells.C35
import LowDensity.LargePrime.Cells.C36
import LowDensity.LargePrime.Cells.C37
import LowDensity.LargePrime.Cells.C38
import LowDensity.LargePrime.Cells.C39
import LowDensity.LargePrime.Cells.C40
import LowDensity.LargePrime.Cells.C41
import LowDensity.LargePrime.Cells.C42

open Finset
open scoped Pointwise

namespace LowDensity

/-- The region facts `R ≤ a ≤ b ≤ min(2a, 3R)` for a sorted extremal failure. -/
theorem Extremal.region_facts {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) :
    (trioR A B C : ℝ) + 3 ≤ A.card ∧ (A.card : ℝ) ≤ B.card ∧ (B.card : ℝ) ≤ 2 * A.card ∧
      (B.card : ℝ) ≤ 3 * ((trioR A B C : ℝ) + 3) := by
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  obtain ⟨_, _, _, _, cA, _, _⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  refine ⟨?_, by exact_mod_cast hab, by exact_mod_cast h.card_le_two_mul P hr0 hab hbc, ?_⟩
  · have h1 : trioR A B C + 3 ≤ (A.card : ℤ) := by linarith
    have h2 : ((trioR A B C + 3 : ℤ) : ℝ) ≤ ((A.card : ℤ) : ℝ) := Int.cast_le.2 h1
    push_cast at h2
    exact h2
  · have h1 := h.card_lt_three_mul P hr0 hab hbc
    have h2 : ((B.card : ℤ) : ℝ) < ((3 * (trioR A B C + 3) : ℤ) : ℝ) := Int.cast_lt.2 h1
    push_cast at h2
    linarith

set_option maxHeartbeats 4000000 in
/-- Theorem E (`largeprime/EFFECTIVE.md`): a sorted extremal failure with `R = r + 3 ≥ 3000` does
not have `63 R ≤ 4p ≤ 920 R`. -/
theorem Extremal.theoremE {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hR3000 : 3000 ≤ trioR A B C + 3)
    (h63 : 63 * (trioR A B C + 3) ≤ 4 * (p : ℤ)) (h230 : (p : ℤ) ≤ 230 * (trioR A B C + 3)) :
    False := by
  obtain ⟨hRa, hab', hb2a, hb3⟩ := h.region_facts hab hbc
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (trioR A B C : ℝ) + 3 := ⟨_, rfl⟩
  rw [← hRdef] at hRa hb3
  have hR : 1 ≤ (1/3000 : ℝ) * R := by
    have h1 : ((3000 : ℤ) : ℝ) ≤ ((trioR A B C + 3 : ℤ) : ℝ) := Int.cast_le.2 hR3000
    push_cast at h1
    rw [hRdef]
    linarith
  have hp1 : 63 * R ≤ 4 * (p : ℝ) := by
    have h1 : ((63 * (trioR A B C + 3) : ℤ) : ℝ) ≤ ((4 * (p : ℤ) : ℤ) : ℝ) := Int.cast_le.2 h63
    push_cast at h1
    rw [hRdef]
    exact h1
  have hp2 : (p : ℝ) ≤ 230 * R := by
    have h1 : ((p : ℤ) : ℝ) ≤ ((230 * (trioR A B C + 3) : ℤ) : ℝ) := Int.cast_le.2 h230
    push_cast at h1
    rw [hRdef]
    exact h1
  rcases le_total (A.card : ℝ) ((6 / 5 : ℝ) * R) with hx5 | hx5
  · rcases le_total (A.card : ℝ) ((51 / 50 : ℝ) * R) with hx2 | hx2
    · rcases le_total (A.card : ℝ) ((101 / 100 : ℝ) * R) with hx1 | hx1
      · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy0_5 | hy0_5
        · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy0_2 | hy0_2
          · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy0_1 | hy0_1
            · exact cell42_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · exact cell40_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy0_3 | hy0_3
            · exact cell3_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy0_4 | hy0_4
              · exact cell2_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exact cell0_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
        · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy0_7 | hy0_7
          · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy0_6 | hy0_6
            · exact cell1_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · exact cell4_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy0_8 | hy0_8
            · exact cell5_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy0_9 | hy0_9
              · exact cell6_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exfalso
                linarith
      · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy1_5 | hy1_5
        · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy1_2 | hy1_2
          · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy1_1 | hy1_1
            · exact cell40_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · exact cell41_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy1_3 | hy1_3
            · exact cell3_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy1_4 | hy1_4
              · exact cell2_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exact cell0_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
        · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy1_7 | hy1_7
          · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy1_6 | hy1_6
            · exact cell1_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · exact cell4_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy1_8 | hy1_8
            · exact cell5_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy1_9 | hy1_9
              · exact cell6_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exfalso
                linarith
    · rcases le_total (A.card : ℝ) ((21 / 20 : ℝ) * R) with hx3 | hx3
      · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy2_5 | hy2_5
        · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy2_2 | hy2_2
          · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy2_1 | hy2_1
            · exfalso
              linarith
            · exact cell3_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy2_3 | hy2_3
            · exact cell8_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy2_4 | hy2_4
              · exact cell10_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exact cell7_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
        · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy2_7 | hy2_7
          · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy2_6 | hy2_6
            · exact cell9_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · exact cell12_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy2_8 | hy2_8
            · exact cell13_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy2_9 | hy2_9
              · exact cell11_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exfalso
                linarith
      · rcases le_total (A.card : ℝ) ((11 / 10 : ℝ) * R) with hx4 | hx4
        · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy3_5 | hy3_5
          · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy3_2 | hy3_2
            · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy3_1 | hy3_1
              · exfalso
                linarith
              · exfalso
                linarith
            · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy3_3 | hy3_3
              · exact cell8_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy3_4 | hy3_4
                · exact cell15_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
                · exact cell17_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy3_7 | hy3_7
            · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy3_6 | hy3_6
              · exact cell16_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exact cell14_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy3_8 | hy3_8
              · exact cell19_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy3_9 | hy3_9
                · exact cell18_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
                · exfalso
                  linarith
        · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy4_5 | hy4_5
          · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy4_2 | hy4_2
            · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy4_1 | hy4_1
              · exfalso
                linarith
              · exfalso
                linarith
            · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy4_3 | hy4_3
              · exfalso
                linarith
              · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy4_4 | hy4_4
                · exact cell15_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
                · exact cell20_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy4_7 | hy4_7
            · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy4_6 | hy4_6
              · exact cell21_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exact cell22_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy4_8 | hy4_8
              · exact cell23_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy4_9 | hy4_9
                · exact cell24_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
                · exfalso
                  linarith
  · rcases le_total (A.card : ℝ) ((8 / 5 : ℝ) * R) with hx7 | hx7
    · rcases le_total (A.card : ℝ) ((7 / 5 : ℝ) * R) with hx6 | hx6
      · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy5_5 | hy5_5
        · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy5_2 | hy5_2
          · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy5_1 | hy5_1
            · exfalso
              linarith
            · exfalso
              linarith
          · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy5_3 | hy5_3
            · exfalso
              linarith
            · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy5_4 | hy5_4
              · exfalso
                linarith
              · exact cell20_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
        · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy5_7 | hy5_7
          · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy5_6 | hy5_6
            · exact cell28_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · exact cell25_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy5_8 | hy5_8
            · exact cell26_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy5_9 | hy5_9
              · exact cell27_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exact cell29_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
      · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy6_5 | hy6_5
        · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy6_2 | hy6_2
          · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy6_1 | hy6_1
            · exfalso
              linarith
            · exfalso
              linarith
          · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy6_3 | hy6_3
            · exfalso
              linarith
            · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy6_4 | hy6_4
              · exfalso
                linarith
              · exfalso
                linarith
        · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy6_7 | hy6_7
          · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy6_6 | hy6_6
            · exact cell25_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · exact cell30_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy6_8 | hy6_8
            · exact cell31_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy6_9 | hy6_9
              · exact cell33_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exact cell36_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
    · rcases le_total (A.card : ℝ) ((2 : ℝ) * R) with hx8 | hx8
      · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy7_5 | hy7_5
        · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy7_2 | hy7_2
          · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy7_1 | hy7_1
            · exfalso
              linarith
            · exfalso
              linarith
          · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy7_3 | hy7_3
            · exfalso
              linarith
            · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy7_4 | hy7_4
              · exfalso
                linarith
              · exfalso
                linarith
        · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy7_7 | hy7_7
          · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy7_6 | hy7_6
            · exfalso
              linarith
            · exact cell30_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
          · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy7_8 | hy7_8
            · exact cell34_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
            · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy7_9 | hy7_9
              · exact cell32_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · exact cell35_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
      · rcases le_total (A.card : ℝ) ((5 / 2 : ℝ) * R) with hx9 | hx9
        · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy8_5 | hy8_5
          · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy8_2 | hy8_2
            · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy8_1 | hy8_1
              · exfalso
                linarith
              · exfalso
                linarith
            · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy8_3 | hy8_3
              · exfalso
                linarith
              · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy8_4 | hy8_4
                · exfalso
                  linarith
                · exfalso
                  linarith
          · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy8_7 | hy8_7
            · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy8_6 | hy8_6
              · exfalso
                linarith
              · exfalso
                linarith
            · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy8_8 | hy8_8
              · exact cell32_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
              · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy8_9 | hy8_9
                · exact cell37_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
                · exact cell38_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
        · rcases le_total (B.card : ℝ) ((6 / 5 : ℝ) * R) with hy9_5 | hy9_5
          · rcases le_total (B.card : ℝ) ((51 / 50 : ℝ) * R) with hy9_2 | hy9_2
            · rcases le_total (B.card : ℝ) ((101 / 100 : ℝ) * R) with hy9_1 | hy9_1
              · exfalso
                linarith
              · exfalso
                linarith
            · rcases le_total (B.card : ℝ) ((21 / 20 : ℝ) * R) with hy9_3 | hy9_3
              · exfalso
                linarith
              · rcases le_total (B.card : ℝ) ((11 / 10 : ℝ) * R) with hy9_4 | hy9_4
                · exfalso
                  linarith
                · exfalso
                  linarith
          · rcases le_total (B.card : ℝ) ((8 / 5 : ℝ) * R) with hy9_7 | hy9_7
            · rcases le_total (B.card : ℝ) ((7 / 5 : ℝ) * R) with hy9_6 | hy9_6
              · exfalso
                linarith
              · exfalso
                linarith
            · rcases le_total (B.card : ℝ) ((2 : ℝ) * R) with hy9_8 | hy9_8
              · exfalso
                linarith
              · rcases le_total (B.card : ℝ) ((5 / 2 : ℝ) * R) with hy9_9 | hy9_9
                · exact cell37_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2
                · exact cell39_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2

/-- (T63) with the explicit threshold `690000`, trio form. -/
theorem trio_T63_eff {p : ℕ} [Fact p.Prime] (hp : 690000 ≤ p) (A B C : Finset (ZMod p))
    (hadm : Admissible A B C) (h63 : 63 * (trioR A B C + 3) ≤ 4 * (p : ℤ)) :
    Solved (trioR A B C) A B C := by
  by_contra hns
  obtain ⟨A', B', C', hext, hle⟩ := exists_extremal (⟨hadm, hns⟩ : Bad A B C)
  obtain ⟨A'', B'', C'', hext', hr, h1, h2⟩ := hext.exists_sorted
  -- every failure has `p < 230 (r + 3)` (the Lean theorem `trio_lowDensity_unconditional`)
  have h230 : (p : ℤ) < 230 * (trioR A'' B'' C'' + 3) := by
    by_contra hc
    push Not at hc
    exact hext'.bad.2 (trio_lowDensity_unconditional A'' B'' C'' hext'.bad.1 hc)
  have hR3000 : 3000 ≤ trioR A'' B'' C'' + 3 := by
    have : (690000 : ℤ) ≤ p := by exact_mod_cast hp
    omega
  have h63'' : 63 * (trioR A'' B'' C'' + 3) ≤ 4 * (p : ℤ) := by
    rw [hr]
    linarith
  exact hext'.theoremE h1 h2 hR3000 h63'' h230.le

/-- (T63) with the explicit threshold `690000`: Conjecture 1.2 of arXiv:2402.15028v1 for every prime
`p ≥ 690000` with `4p ≥ 63 (r + 3)`, `r = |A + B| - |A| - |B|`. -/
theorem conjecture12_T63_eff (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hyp : Hyp A B)
    (hp : 690000 ≤ p) (h63 : 63 * (excess A B + 3) ≤ 4 * (p : ℤ)) : Concl A B :=
  concl_of_trio_cond (fun p r => 690000 ≤ p ∧ 63 * (r + 3) ≤ 4 * (p : ℤ))
    (fun _ _ A B C hadm hq => trio_T63_eff hq.1 A B C hadm hq.2) p A B hyp ⟨hp, h63⟩

end LowDensity

#print axioms LowDensity.Extremal.theoremE
#print axioms LowDensity.trio_T63_eff
#print axioms LowDensity.conjecture12_T63_eff
