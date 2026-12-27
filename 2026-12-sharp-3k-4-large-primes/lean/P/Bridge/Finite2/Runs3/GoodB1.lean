import P.Bridge.Finite2.Runs3.ContactTable
import P.Bridge.Finite2.Runs3.DisjSat
import P.Bridge.Finite2.Runs3.Realize

/-!
# (B1) for an extremal failure, in table form

For an extremal failure with lifts `RW`, `RB`, `RC` and a table `F` agreeing with the gap table
everywhere, every run of every set has a possible contact of each kind with zero slack at the model
point (`goodB1`). Also: membership in `possB` and the values of the slacks.
-/

open Finset

set_option linter.deprecated false

namespace BridgePlan.Finite2

open LowDensity SysB Cert

variable {p : ℕ} [Fact p.Prime]

section

variable {A B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
  (RB : RunLift B b) (RC : RunLift C c) (F : Table)
  (hF : ∀ j l : ℤ, tget b c F j l = gtab RW RB RC (by norm_num) j l)
include hF

theorem mem_possB0 {u : Contact} :
    u ∈ possB b c F 0 ↔ ∃ j < b, ∃ l < c,
      max (gtab RW RB RC (by norm_num) (j - 1) l) (gtab RW RB RC (by norm_num) j (l - 1)) <
        gtab RW RB RC (by norm_num) j l ∧
      u = ((((gtab RW RB RC (by norm_num) j l - 1) % 3).toNat, j, l), loF b c F j l) := by
  unfold possB cells
  simp only [List.mem_filterMap, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨_, ⟨j, hj, l, hl, rfl⟩, hu⟩
    simp only [hF] at hu
    split_ifs at hu with h
    · simp only [Option.some.injEq] at hu
      exact ⟨j, hj, l, hl, h, hu.symm⟩
  · rintro ⟨j, hj, l, hl, h, rfl⟩
    refine ⟨(j, l), ⟨j, hj, l, hl, rfl⟩, ?_⟩
    simp only [hF]; rw [if_pos h]

theorem mem_possB1 {u : Contact} :
    u ∈ possB b c F 1 ↔ ∃ j < b, ∃ l < c,
      gtab RW RB RC (by norm_num) j l <
        min (gtab RW RB RC (by norm_num) (j + 1) l) (gtab RW RB RC (by norm_num) j (l + 1)) ∧
      u = (((gtab RW RB RC (by norm_num) j l % 3).toNat, j, l), hiF b c F j l) := by
  unfold possB cells
  simp only [List.mem_filterMap, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨_, ⟨j, hj, l, hl, rfl⟩, hu⟩
    simp only [hF] at hu
    split_ifs at hu with h
    · simp only [Option.some.injEq] at hu
      exact ⟨j, hj, l, hl, h, hu.symm⟩
  · rintro ⟨j, hj, l, hl, h, rfl⟩
    refine ⟨(j, l), ⟨j, hj, l, hl, rfl⟩, ?_⟩
    simp only [hF]; rw [if_pos h]

variable (p' Q P : ℤ)

theorem dot_loF {j l : ℕ} (hj : j < b) (hl : l < c) :
    dot (loF b c F j l) (mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P) =
      RB.S j + RC.S l - (RW.S (gtab RW RB RC (by norm_num) j l - 1) +
        RW.L (gtab RW RB RC (by norm_num) j l - 1)) := by
  unfold loF
  simp only [hF]
  obtain ⟨hd, hd3⟩ := decomp3 (gtab RW RB RC (by norm_num) j l - 1)
  rw [dot_sub, dot_sub, dot_sub, dot_addF, dot_vS (by omega) (show j < dim b c 1 from hj),
    dot_vS (by omega) (show l < dim b c 2 from hl), dot_vS (by omega) (show _ < dim b c 0 from hd3),
    dot_vL (by omega) (show _ < dim b c 0 from hd3), dot_smul, dot_vP]
  have hS := RW.perS_mul (((gtab RW RB RC (by norm_num) j l - 1) % 3).toNat)
    ((gtab RW RB RC (by norm_num) j l - 1) / 3)
  have hL := RW.perL_mul (((gtab RW RB RC (by norm_num) j l - 1) % 3).toNat)
    ((gtab RW RB RC (by norm_num) j l - 1) / 3)
  simp only [Nat.cast_ofNat] at hS hL
  rw [← hd] at hS hL
  simp only [stOf, lnOf]
  rw [hS, hL]; ring

theorem dot_hiF {j l : ℕ} (hj : j < b) (hl : l < c) :
    dot (hiF b c F j l) (mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P) =
      RW.S (gtab RW RB RC (by norm_num) j l) + 1 - (RB.S j + RB.L j + RC.S l + RC.L l) := by
  unfold hiF
  simp only [hF]
  obtain ⟨hd, hd3⟩ := decomp3 (gtab RW RB RC (by norm_num) j l)
  rw [dot_sub, dot_sub, dot_sub, dot_addF, dot_addF, dot_addF, dot_smul, dot_vP, dot_one,
    dot_vS (by omega) (show _ < dim b c 0 from hd3), dot_vS (by omega) (show j < dim b c 1 from hj),
    dot_vS (by omega) (show l < dim b c 2 from hl), dot_vL (by omega) (show j < dim b c 1 from hj),
    dot_vL (by omega) (show l < dim b c 2 from hl)]
  have hS := RW.perS_mul ((gtab RW RB RC (by norm_num) j l % 3).toNat)
    (gtab RW RB RC (by norm_num) j l / 3)
  simp only [Nat.cast_ofNat] at hS
  rw [← hd] at hS
  simp only [stOf, lnOf]
  rw [hS]; ring

variable (hav : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x))
include hav

/-- A start contact gives a tight possible start contact in `possB`. -/
theorem possB0_of_cont {i j l : ℕ} (hi : i < 3) (hj : j < b) (hl : l < c)
    (hc : Cont0 RW RB RC i j l) :
    ∃ u ∈ possB b c F 0, u.1 = (i, j, l) ∧
      dot u.2 (mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P) ≤ 0 := by
  obtain ⟨hv, heq⟩ := (cont0_iff RW RB RC hav hi j l).1 hc
  obtain ⟨h1, h2⟩ := cont0_possible RW RB RC hav heq
  refine ⟨_, (mem_possB0 RW RB RC F hF).2 ⟨j, hj, l, hl, max_lt h1 h2, rfl⟩, by rw [hv], ?_⟩
  simp only
  rw [dot_loF RW RB RC F hF Q P hj hl]; omega

/-- An end contact gives a tight possible end contact in `possB`. -/
theorem possB1_of_cont {i j l : ℕ} (hi : i < 3) (hj : j < b) (hl : l < c)
    (hc : Cont1 RW RB RC i j l) :
    ∃ u ∈ possB b c F 1, u.1 = (i, j, l) ∧
      dot u.2 (mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P) ≤ 0 := by
  obtain ⟨hv, heq⟩ := (cont1_iff RW RB RC hav hi j l).1 hc
  obtain ⟨h1, h2⟩ := cont1_possible RW RB RC hav heq
  refine ⟨_, (mem_possB1 RW RB RC F hF).2 ⟨j, hj, l, hl, lt_min h1 h2, rfl⟩, by rw [hv], ?_⟩
  simp only
  rw [dot_hiF RW RB RC F hF Q P hj hl]; omega

end

section

variable {A B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
  (RB : RunLift B b) (RC : RunLift C c)

theorem isFirst_fA (i : ℤ) : IsFirst A (fA RW i) := by
  rw [isFirst_neg]
  have := RW.isLast_E i
  convert this using 1
  unfold fA; push_cast; ring

theorem isLast_lA (i : ℤ) : IsLast A (lA RW i) := by
  rw [isLast_neg]
  have := RW.isFirst_S i
  convert this using 1
  unfold lA; push_cast; ring

theorem fA_of_isFirst {x : ZMod p} (hx : IsFirst A x) : ∃ i : ℕ, i < 3 ∧ fA RW i = x := by
  obtain ⟨i, hi, e⟩ := RW.exists_of_isLast (by norm_num) (isFirst_neg.1 hx)
  refine ⟨i, hi, ?_⟩
  unfold fA; push_cast at e ⊢; linear_combination -e

theorem lA_of_isLast {x : ZMod p} (hx : IsLast A x) : ∃ i : ℕ, i < 3 ∧ lA RW i = x := by
  obtain ⟨i, hi, e⟩ := RW.exists_of_isFirst (by norm_num) (isLast_neg.1 hx)
  refine ⟨i, hi, ?_⟩
  unfold lA; push_cast at e ⊢; linear_combination -e

end

/-- **(B1)** for an extremal failure. -/
theorem goodB1 {A B C : Finset (ZMod p)} (h : Extremal A B C) {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c) (F : Table)
    (hF : ∀ j l : ℤ, tget b c F j l = gtab RW RB RC (by norm_num) j l) (Q P : ℤ) :
    ∀ side t i, side < 2 → t < 3 → i < dim b c t →
      ∃ u ∈ possB b c F side, runOf u.1 t = i ∧
        dot u.2 (mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P) ≤ 0 := by
  have hav : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x) := by
    intro x hx y hy hm
    obtain ⟨a, ha, e⟩ := mem_image.1 hm
    exact avoids_of h a ha x hx y hy (by linear_combination -e)
  intro side t i hside ht hi
  rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl <;>
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;> simp only [dim] at hi
  · obtain ⟨y, z, hy, hz, e⟩ := start_contact h (isFirst_fA RW i)
    obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
    obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
    obtain ⟨u, hu, hu1, hux⟩ := possB0_of_cont RW RB RC F hF Q P hav hi hj hl e
    exact ⟨u, hu, by rw [hu1]; rfl, hux⟩
  · obtain ⟨x, z, hx, hz, e⟩ := start_contact h.swap12 (RB.isFirst_S i)
    obtain ⟨i', hi', rfl⟩ := fA_of_isFirst RW hx
    obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
    obtain ⟨u, hu, hu1, hux⟩ := possB0_of_cont RW RB RC F hF Q P hav hi' hi hl
      (by unfold Cont0; linear_combination e)
    exact ⟨u, hu, by rw [hu1]; rfl, hux⟩
  · obtain ⟨x, y, hx, hy, e⟩ := start_contact h.swap23.swap12 (RC.isFirst_S i)
    obtain ⟨i', hi', rfl⟩ := fA_of_isFirst RW hx
    obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
    obtain ⟨u, hu, hu1, hux⟩ := possB0_of_cont RW RB RC F hF Q P hav hi' hj hi
      (by unfold Cont0; linear_combination e)
    exact ⟨u, hu, by rw [hu1]; rfl, hux⟩
  · obtain ⟨y, z, hy, hz, e⟩ := end_contact h (isLast_lA RW i)
    obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
    obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
    obtain ⟨u, hu, hu1, hux⟩ := possB1_of_cont RW RB RC F hF Q P hav hi hj hl e
    exact ⟨u, hu, by rw [hu1]; rfl, hux⟩
  · obtain ⟨x, z, hx, hz, e⟩ := end_contact h.swap12 (RB.isLast_E i)
    obtain ⟨i', hi', rfl⟩ := lA_of_isLast RW hx
    obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
    obtain ⟨u, hu, hu1, hux⟩ := possB1_of_cont RW RB RC F hF Q P hav hi' hi hl
      (by unfold Cont1; linear_combination e)
    exact ⟨u, hu, by rw [hu1]; rfl, hux⟩
  · obtain ⟨x, y, hx, hy, e⟩ := end_contact h.swap23.swap12 (RC.isLast_E i)
    obtain ⟨i', hi', rfl⟩ := lA_of_isLast RW hx
    obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
    obtain ⟨u, hu, hu1, hux⟩ := possB1_of_cont RW RB RC F hF Q P hav hi' hj hi
      (by unfold Cont1; linear_combination e)
    exact ⟨u, hu, by rw [hu1]; rfl, hux⟩

end BridgePlan.Finite2
