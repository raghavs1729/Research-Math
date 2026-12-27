import P.Bridge.Finite2.Runs3.SatSys
import P.Bridge.Finite2.Runs3.Gap

/-!
# Realization: run lifts of a trio give a model of `S'(F)` (Lemma `w9-pair3-system`, part (b))

For lifts `RW` of `W = -A` (3 runs), `RB` of `B` (`b` runs), `RC` of `C` (`c` runs) with `B + C` disjoint
from `W`, and a table `F` whose entries are the gap table, `realize` gives `ModelB` from the size facts
of the trio (`1 ≤ r`, `|X| ≥ r + 3`, `e_A ≤ 5 - c`).
-/

open Finset

set_option linter.deprecated false

namespace BridgePlan.Finite2

open LowDensity SysB

variable {p : ℕ} [Fact p.Prime]

/-- Starts of the three lifts, by set. -/
def stOf {W B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift W 3) (RB : RunLift B b) (RC : RunLift C c) :
    ℕ → ℕ → ℤ
  | 0, i => RW.S i
  | 1, i => RB.S i
  | _, i => RC.S i

/-- Lengths of the three lifts, by set. -/
def lnOf {W B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift W 3) (RB : RunLift B b) (RC : RunLift C c) :
    ℕ → ℕ → ℤ
  | 0, i => RW.L i
  | 1, i => RB.L i
  | _, i => RC.L i

theorem lsum_lnOf {W B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift W 3) (RB : RunLift B b)
    (RC : RunLift C c) (hb : 0 < b) (hc : 0 < c) :
    lsum b c (lnOf RW RB RC) 0 = W.card ∧ lsum b c (lnOf RW RB RC) 1 = B.card ∧
      lsum b c (lnOf RW RB RC) 2 = C.card := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold lsum
  · rw [RW.card_eq_sum (by norm_num)]; rfl
  · rw [RB.card_eq_sum hb]; rfl
  · rw [RC.card_eq_sum hc]; rfl

theorem realize {A B C : Finset (ZMod p)} {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c)
    (hav : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x))
    (F : Table) (hF : ∀ j < b, ∀ l < c, tget b c F j l = gtab RW RB RC (by norm_num) j l)
    (hr : 10 ≤ trioR A B C) (hsA : trioR A B C + 3 ≤ A.card) (hsB : trioR A B C + 3 ≤ B.card)
    (hsC : trioR A B C + 3 ≤ C.card) (heA : (A.card : ℤ) - trioR A B C - 3 ≤ 5 - c) :
    ModelB b c F (stOf RW RB RC) (lnOf RW RB RC) p := by
  obtain ⟨h0, h1, h2⟩ := lsum_lnOf RW RB RC hb hc
  have hWA : (A.image (fun x => -x)).card = A.card := card_image_of_injective _ neg_injective
  rw [hWA] at h0
  have hrv : rv b c (lnOf RW RB RC) p = trioR A B C := by
    unfold rv trioR; rw [h0, h1, h2]
  have hev : ∀ t, ev b c (lnOf RW RB RC) p t = lsum b c (lnOf RW RB RC) t - trioR A B C - 3 := by
    intro t; unfold ev; rw [hrv]
  have hgt : ∀ (k : ℕ) {U : Finset (ZMod p)} (R : RunLift U k) (i : ℕ), i + 1 = k →
      R.S i + R.L i + 1 ≤ R.S 0 + p := by
    intro k U R i hi
    have := R.gap i
    have h2 := R.perS 0
    rw [zero_add] at h2
    rw [show ((i : ℤ) + 1) = (k : ℤ) by exact_mod_cast hi, h2] at this
    omega
  refine ⟨by rw [hrv]; exact hr, fun t ht => ?_, ?_, fun t ht i hi => ?_, fun t ht i hi => ?_,
    fun t ht i hi => ?_, fun j hj l hl => ?_, fun j hj l hl => ?_⟩
  · rw [hev]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · rw [h0]; omega
    · rw [h1]; omega
    · rw [h2]; omega
  · rw [hev, h0]; omega
  · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact RW.pos _
    · exact RB.pos _
    · exact RC.pos _
  · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;>
      simp only [stOf, lnOf, Nat.cast_add, Nat.cast_one] <;>
      first | (have := RW.gap i; omega) | (have := RB.gap i; omega) | (have := RC.gap i; omega)
  · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;>
      simp only [stOf, lnOf, dim, Nat.cast_zero] at hi ⊢
    · exact hgt 3 RW i hi
    · exact hgt b RB i hi
    · exact hgt c RC i hi
  · -- lower end of the gap
    rw [hF j hj l hl]
    set v := gtab RW RB RC (by norm_num) j l
    have hlo := gtab_lo RW RB RC (by norm_num) hav j l
    have h3 : (0 : ℤ) ≤ (v - 1) % 3 := Int.emod_nonneg _ (by norm_num)
    have h3' : (v - 1) % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hdec : v - 1 = ((v - 1) % 3).toNat + 3 * ((v - 1) / 3) := by
      rw [Int.toNat_of_nonneg h3]; have := Int.emod_add_ediv_mul (v - 1) 3; linarith
    have hS := RW.perS_mul (((v - 1) % 3).toNat) ((v - 1) / 3)
    have hL := RW.perL_mul (((v - 1) % 3).toNat) ((v - 1) / 3)
    simp only [Nat.cast_ofNat] at hS hL
    rw [← hdec] at hS hL
    simp only [stOf, lnOf]
    rw [hS, hL] at hlo
    linarith
  · -- upper end of the gap
    rw [hF j hj l hl]
    set v := gtab RW RB RC (by norm_num) j l
    have hhi := gtab_hi RW RB RC (by norm_num) hav j l
    have h3 : (0 : ℤ) ≤ v % 3 := Int.emod_nonneg _ (by norm_num)
    have hdec : v = (v % 3).toNat + 3 * (v / 3) := by
      rw [Int.toNat_of_nonneg h3]; have := Int.emod_add_ediv_mul v 3; linarith
    have hS := RW.perS_mul ((v % 3).toNat) (v / 3)
    simp only [Nat.cast_ofNat] at hS
    rw [← hdec] at hS
    simp only [stOf, lnOf]
    rw [hS] at hhi
    linarith

end BridgePlan.Finite2
