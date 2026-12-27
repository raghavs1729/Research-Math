import P.Bridge.Finite2.Runs3.Firsts

/-!
# Contacts in the gap table (Lemma `w9-contact-table`)

Lifts `RW` of `W = -A` (3 runs), `RB`, `RC`, with `B + C` disjoint from `W`; `G = gtab RW RB RC`. The first
elements of the runs of `A`, `B`, `C` are `fA i = 1 - S_W i - L_W i`, `fB j = S_B j`, `fC l = S_C l`, the last
ones `lA i = -S_W i`, `lB j = S_B j + L_B j - 1`, `lC l`. A start contact `fA i + fB j + fC l = 1` holds iff
the cell `(j, l)` has `(G j l - 1) mod 3 = i` and zero slack `lo` (`cont0_iff`); then the cell is a
possible start contact (`cont0_possible`). Likewise for end contacts with `hi`.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

section

variable {A B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
  (RB : RunLift B b) (RC : RunLift C c)

/-- First element of run `i` of `A`. -/
def fA (i : ℤ) : ZMod p := ((1 - RW.S i - RW.L i : ℤ) : ZMod p)
/-- Last element of run `i` of `A`. -/
def lA (i : ℤ) : ZMod p := ((-RW.S i : ℤ) : ZMod p)

/-- Start contact of the runs `i, j, l` of `A, B, C`. -/
def Cont0 (i j l : ℤ) : Prop := fA RW i + ((RB.S j : ℤ) : ZMod p) + ((RC.S l : ℤ) : ZMod p) = 1
/-- End contact. -/
def Cont1 (i j l : ℤ) : Prop :=
  lA RW i + ((RB.S j + RB.L j - 1 : ℤ) : ZMod p) + ((RC.S l + RC.L l - 1 : ℤ) : ZMod p) = -1

theorem dvd_of_cast_eq {n m : ℤ} (e : (n : ZMod p) = (m : ZMod p)) : ∃ q : ℤ, n = m + p * q := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e.symm
  exact ⟨q, by linarith⟩

theorem decomp3 (v : ℤ) : v = ((v % 3).toNat : ℤ) + 3 * (v / 3) ∧ (v % 3).toNat < 3 := by
  have h0 := Int.emod_nonneg v (by norm_num : (3 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos v (by norm_num : (0 : ℤ) < 3)
  refine ⟨?_, by omega⟩
  rw [Int.toNat_of_nonneg h0]; have := Int.emod_add_ediv_mul v 3; linarith

variable (hav : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x))
include hav

/-- **Start contacts in the table.** -/
theorem cont0_iff {i : ℕ} (hi : i < 3) (j l : ℤ) :
    Cont0 RW RB RC i j l ↔
      ((gtab RW RB RC (by norm_num) j l - 1) % 3).toNat = i ∧
        RW.S (gtab RW RB RC (by norm_num) j l - 1) + RW.L (gtab RW RB RC (by norm_num) j l - 1) =
          RB.S j + RC.S l := by
  have hlo := gtab_lo RW RB RC (by norm_num) hav j l
  have hhi : RB.S j + RC.S l < RW.S (gtab RW RB RC (by norm_num) j l) :=
    (RW.ipos_spec (by norm_num) _).2
  set v := gtab RW RB RC (by norm_num) j l
  obtain ⟨hd, hd3⟩ := decomp3 (v - 1)
  constructor
  · intro hc
    have e : ((RB.S j + RC.S l : ℤ) : ZMod p) = ((RW.S i + RW.L i : ℤ) : ZMod p) := by
      unfold Cont0 fA at hc; push_cast at hc ⊢; linear_combination hc
    obtain ⟨q, hq⟩ := dvd_of_cast_eq e
    have hS := RW.perS_mul i q; have hL := RW.perL_mul i q
    simp only [Nat.cast_ofNat] at hS hL
    -- the gap index is `i + 3q + 1`
    have hi' : (i : ℤ) + 3 * q = v - 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := RW.gap (i + 3 * q)
        have := RW.S_le_iff.2 (show (i : ℤ) + 3 * q + 1 ≤ v - 1 by omega)
        have := RW.pos (v - 1); omega
      · have := RW.S_le_iff.2 (show v ≤ (i : ℤ) + 3 * q by omega)
        have := RW.pos (i + 3 * q); omega
    refine ⟨by omega, ?_⟩
    rw [← hi', hS, hL]; omega
  · rintro ⟨hv, heq⟩
    rw [hv] at hd
    have hS := RW.perS_mul i ((v - 1) / 3); have hL := RW.perL_mul i ((v - 1) / 3)
    simp only [Nat.cast_ofNat] at hS hL
    rw [← hd] at hS hL
    unfold Cont0 fA
    have : RB.S j + RC.S l = RW.S i + RW.L i + p * ((v - 1) / 3) := by rw [← heq, hS, hL]; ring
    have e : ((RB.S j + RC.S l : ℤ) : ZMod p) = ((RW.S i + RW.L i : ℤ) : ZMod p) := by
      rw [this]; push_cast; simp
    push_cast at e ⊢; linear_combination e

/-- A start contact cell is a possible start contact. -/
theorem cont0_possible {j l : ℤ}
    (heq : RW.S (gtab RW RB RC (by norm_num) j l - 1) + RW.L (gtab RW RB RC (by norm_num) j l - 1) =
      RB.S j + RC.S l) :
    gtab RW RB RC (by norm_num) (j - 1) l < gtab RW RB RC (by norm_num) j l ∧
      gtab RW RB RC (by norm_num) j (l - 1) < gtab RW RB RC (by norm_num) j l := by
  constructor
  · rcases lt_or_eq_of_le (gtab_mono RW RB RC (by norm_num) (show j - 1 ≤ j by omega) le_rfl) with h | h
    · exact h
    · have := gtab_lo RW RB RC (by norm_num) hav (j - 1) l
      rw [h] at this
      have := RB.S_lt_iff.2 (show j - 1 < j by omega); omega
  · rcases lt_or_eq_of_le (gtab_mono RW RB RC (by norm_num) le_rfl (show l - 1 ≤ l by omega)) with h | h
    · exact h
    · have := gtab_lo RW RB RC (by norm_num) hav j (l - 1)
      rw [h] at this
      have := RC.S_lt_iff.2 (show l - 1 < l by omega); omega

/-- **End contacts in the table.** -/
theorem cont1_iff {i : ℕ} (hi : i < 3) (j l : ℤ) :
    Cont1 RW RB RC i j l ↔
      (gtab RW RB RC (by norm_num) j l % 3).toNat = i ∧
        RB.S j + RB.L j + RC.S l + RC.L l - 2 = RW.S (gtab RW RB RC (by norm_num) j l) - 1 := by
  have hlo := gtab_lo RW RB RC (by norm_num) hav j l
  have hhi := gtab_hi RW RB RC (by norm_num) hav j l
  set v := gtab RW RB RC (by norm_num) j l
  have hpB := RB.pos j; have hpC := RC.pos l
  obtain ⟨hd, hd3⟩ := decomp3 v
  constructor
  · intro hc
    have e : ((RB.S j + RB.L j + RC.S l + RC.L l - 2 : ℤ) : ZMod p) = ((RW.S i - 1 : ℤ) : ZMod p) := by
      unfold Cont1 lA at hc; push_cast at hc ⊢; linear_combination hc
    obtain ⟨q, hq⟩ := dvd_of_cast_eq e
    have hS := RW.perS_mul i q
    simp only [Nat.cast_ofNat] at hS
    have hi' : (i : ℤ) + 3 * q = v := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := RW.S_le_iff.2 (show (i : ℤ) + 3 * q ≤ v - 1 by omega)
        have := RW.pos (v - 1); omega
      · have := RW.gap v
        have := RW.S_le_iff.2 (show v + 1 ≤ (i : ℤ) + 3 * q by omega)
        have := RW.pos v; omega
    refine ⟨by omega, ?_⟩
    rw [← hi', hS]; omega
  · rintro ⟨hv, heq⟩
    rw [hv] at hd
    have hS := RW.perS_mul i (v / 3)
    simp only [Nat.cast_ofNat] at hS
    rw [← hd] at hS
    unfold Cont1 lA
    have : RB.S j + RB.L j + RC.S l + RC.L l - 2 = RW.S i - 1 + p * (v / 3) := by rw [heq, hS]; ring
    have e : ((RB.S j + RB.L j + RC.S l + RC.L l - 2 : ℤ) : ZMod p) = ((RW.S i - 1 : ℤ) : ZMod p) := by
      rw [this]; push_cast; simp
    push_cast at e ⊢; linear_combination e

/-- An end contact cell is a possible end contact. -/
theorem cont1_possible {j l : ℤ}
    (heq : RB.S j + RB.L j + RC.S l + RC.L l - 2 = RW.S (gtab RW RB RC (by norm_num) j l) - 1) :
    gtab RW RB RC (by norm_num) j l < gtab RW RB RC (by norm_num) (j + 1) l ∧
      gtab RW RB RC (by norm_num) j l < gtab RW RB RC (by norm_num) j (l + 1) := by
  constructor
  · rcases lt_or_eq_of_le (gtab_mono RW RB RC (by norm_num) (show j ≤ j + 1 by omega) le_rfl) with h | h
    · exact h
    · have := gtab_hi RW RB RC (by norm_num) hav (j + 1) l
      rw [← h] at this
      have := RB.gap j; have := RB.pos (j + 1); omega
  · rcases lt_or_eq_of_le (gtab_mono RW RB RC (by norm_num) le_rfl (show l ≤ l + 1 by omega)) with h | h
    · exact h
    · have := gtab_hi RW RB RC (by norm_num) hav j (l + 1)
      rw [← h] at this
      have := RC.gap l; have := RC.pos (l + 1); omega

end

end BridgePlan.Finite2
