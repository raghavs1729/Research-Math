import P.QC.GridDet
import P.QC.ShortApp5

/-!
# QC/ShortTest1 — the closed grid of a quarter model with gaps (Q22)

`ListGrid2`: on an admissible grid with `Q ≥ 2q₀`, the closed runs of each list have gaps of at least two
(also around the circle), `B_a = Q b_a`, `E_a = Q e_a`, and `Q ∣ q₀ B_a`, `Q ∣ q₀ E_a`.
-/

open Finset Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {m₁ m₂ m₃ : ℕ}

/-- the closed runs of one list, with gaps -/
def ListGrid2 (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (q₀ : ℕ) (l : Fin 3) : Prop :=
  ∃ (m : ℕ) (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ),
    (∀ a, B a ≤ E a) ∧ (∀ a a', e a < e a' → E a + 1 < B a') ∧ (∀ a a', E a' + 1 < B a + Q) ∧
    (∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a)) ∧
    QM.T.digitsOfList Q (fun _ => true) l = digU B E ∧ (∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) ∧
    ∑ a, (E a - B a).toNat = Q / 4 ∧
    (∀ a, (B a : ℝ) = Q * QM.T.startOf a.1) ∧ (∀ a, (E a : ℝ) = Q * QM.T.endOf a.1) ∧
    (∀ a, (Q : ℤ) ∣ B a * q₀) ∧ (∀ a, (Q : ℤ) ∣ E a * q₀) ∧ 4 * (Q / 4) = Q

theorem exists_listGrid2 (QM : QuarterModel m₁ m₂ m₃) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → 2 * q₀ ≤ Q → ∀ l : Fin 3, ListGrid2 QM Q q₀ l := by
  classical
  choose rb hrb using fun a => (endpoints_rat QM.T QM.rational a).1
  choose re hre using fun a => (endpoints_rat QM.T QM.rational a).2
  set q₀ := ∏ a, ((rb a).den * (re a).den)
  have hq₀ : 0 < q₀ := Finset.prod_pos fun a _ => Nat.mul_pos (rb a).den_pos (re a).den_pos
  refine ⟨q₀, hq₀, fun Q _ hadm hQ2 l => ?_⟩
  have hQ : 0 < Q := hadm.1
  have hprod : ∀ a, (rb a).den * (re a).den ∣ q₀ := fun a =>
    Finset.dvd_prod_of_mem (fun a => (rb a).den * (re a).den) (Finset.mem_univ a)
  have hdvd : ∀ a, (rb a).den ∣ Q ∧ (re a).den ∣ Q := fun a =>
    ⟨(dvd_mul_right _ _).trans ((hprod a).trans hadm.2), (dvd_mul_left _ _).trans ((hprod a).trans hadm.2)⟩
  have hdvd0 : ∀ a, (rb a).den ∣ q₀ ∧ (re a).den ∣ q₀ := fun a =>
    ⟨(dvd_mul_right _ _).trans (hprod a), (dvd_mul_left _ _).trans (hprod a)⟩
  choose zb hzb using fun a => int_of_den_dvd (rb a) (hdvd a).1
  choose ze hze using fun a => int_of_den_dvd (re a) (hdvd a).2
  choose wb hwb using fun a => int_of_den_dvd (rb a) (hdvd0 a).1
  choose we hwe using fun a => int_of_den_dvd (re a) (hdvd0 a).2
  have hB : ∀ a, (Q : ℝ) * QM.T.startOf a = zb a := fun a => by rw [hrb a, hzb a]
  have hE : ∀ a, (Q : ℝ) * QM.T.endOf a = ze a := fun a => by rw [hre a, hze a]
  have hB0 : ∀ a, (q₀ : ℝ) * QM.T.startOf a = wb a := fun a => by rw [hrb a, hwb a]
  have hE0 : ∀ a, (q₀ : ℝ) * QM.T.endOf a = we a := fun a => by rw [hre a, hwe a]
  -- `q₀ B = Q (q₀ b)`
  have hBq : ∀ a, zb a * q₀ = Q * wb a := fun a => by
    have : ((zb a * q₀ : ℤ) : ℝ) = ((Q * wb a : ℤ) : ℝ) := by
      push_cast; rw [← hB, ← hB0]; ring
    exact_mod_cast this
  have hEq : ∀ a, ze a * q₀ = Q * we a := fun a => by
    have : ((ze a * q₀ : ℤ) : ℝ) = ((Q * we a : ℤ) : ℝ) := by
      push_cast; rw [← hE, ← hE0]; ring
    exact_mod_cast this
  obtain ⟨m, e, hj, hord, hwrap, hpos, hmass⟩ := list_data QM.T l
  set B : ListIdx m₁ m₂ m₃ l → ℤ := fun a => zb a.1
  set E : ListIdx m₁ m₂ m₃ l → ℤ := fun a => ze a.1
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hq0r : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hBE : ∀ a, B a ≤ E a := fun a => by
    have := hpos a
    have h1 : (B a : ℝ) ≤ E a := by
      simp only [B, E]; rw [← hB, ← hE]; nlinarith
    exact_mod_cast h1
  -- a positive multiple of `Q / q₀` is at least two
  have two : ∀ x y : ℤ, (x : ℝ) < y → ∀ u v : ℤ, u * q₀ = Q * x → v * q₀ = Q * y → u + 1 < v := by
    intro x y hxy u v hu hv
    have hxy' : x + 1 ≤ y := by exact_mod_cast (show (x : ℝ) + 1 ≤ y by
      have : x < y := by exact_mod_cast hxy
      exact_mod_cast this)
    have h1 : (v - u) * (q₀ : ℤ) ≥ Q := by
      have : (v - u) * (q₀ : ℤ) = Q * (y - x) := by rw [sub_mul, hu, hv]; ring
      rw [this]; nlinarith
    by_contra hc
    push_neg at hc
    have : (v - u) * (q₀ : ℤ) ≤ 1 * q₀ := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hgap : ∀ a a', e a < e a' → E a + 1 < B a' := fun a a' h => by
    have := hord a a' h
    apply two (we a.1) (wb a'.1) _ _ _ (hEq a.1) (hBq a'.1)
    have h1 : (q₀ : ℝ) * QM.T.endOf a.1 < q₀ * QM.T.startOf a'.1 := by nlinarith
    rw [hE0, hB0] at h1; exact h1
  have hwrap' : ∀ a a', E a' + 1 < B a + Q := fun a a' => by
    have := hwrap a a'
    have hBQ : (zb a.1 + Q) * q₀ = Q * (wb a.1 + q₀) := by rw [add_mul, hBq]; ring
    apply two (we a'.1) (wb a.1 + q₀) _ _ _ (hEq a'.1) hBQ
    have h1 : (q₀ : ℝ) * QM.T.endOf a'.1 < q₀ * QM.T.startOf a.1 + q₀ := by nlinarith
    rw [hE0, hB0] at h1; push_cast; exact h1
  have hdig : ∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a) := by
    intro a
    simp only [Trio.digitsOfArc, if_true, B, E]
    rw [hB, hE, Int.ceil_intCast, Int.floor_intCast]
  have hU : QM.T.digitsOfList Q (fun _ => true) l = digU B E := by
    ext u
    simp only [Trio.digitsOfList, digU, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, hu⟩
      exact ⟨⟨a, ha⟩, by rw [← hdig]; exact hu⟩
    · rintro ⟨a, hu⟩
      exact ⟨a.1, a.2, by rw [hdig]; exact hu⟩
  have hm : listMass QM.T l = 1 / 4 := by
    fin_cases l
    · exact QM.massA
    · exact QM.massB
    · exact QM.massC
  have hR : (4 : ℤ) * ∑ a, (E a - B a) = Q := by
    have h1 : ((4 : ℤ) * ∑ a, (E a - B a) : ℝ) = Q := by
      push_cast
      simp only [B, E]
      rw [show (∑ a : ListIdx m₁ m₂ m₃ l, ((ze a.1 : ℝ) - zb a.1)) =
        Q * ∑ a : ListIdx m₁ m₂ m₃ l, (QM.T.endOf a.1 - QM.T.startOf a.1) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [mul_sub, hB, hE]]
      rw [hmass, hm]; ring
    exact_mod_cast h1
  have hR' : ∑ a, (E a - B a).toNat = Q / 4 := by
    have h2 : ((∑ a, (E a - B a).toNat : ℕ) : ℤ) = ∑ a, (E a - B a) := by
      push_cast
      exact Finset.sum_congr rfl fun a _ => Int.toNat_of_nonneg (by have := hBE a; omega)
    omega
  refine ⟨m, e, B, E, hBE, hgap, hwrap', hdig, hU, hj, hR', fun a => (hB a.1).symm, fun a => (hE a.1).symm,
    fun a => ⟨wb a.1, hBq a.1⟩, fun a => ⟨we a.1, hEq a.1⟩, by omega⟩

end Circle.QC
