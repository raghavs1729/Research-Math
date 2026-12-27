import P.QF2.Cut
import P.QC.GridDet

/-!
# QF2/GridOK — the closed grid of a quarter model for large admissible `Q`

For `q₁ = 4 ∏_a den(b_a) den(e_a)` and `Q = q₁ k`, `k ≥ 2`, every `LGrid` of list `l` has
`B_a = Q b_a`, `E_a = Q e_a` (multiples of `k`), gaps `≥ 2` between consecutive runs and around the circle
(the hypotheses of `QC/Recur`), `4 R = Q`, and `q^{B_a} = e^{2πi b_a}`, `q^{E_a} = e^{2πi e_a}`.
-/

open MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF2

open Circle.QB Circle.QF Circle.QC

variable {m₁ m₂ m₃ : ℕ}

/-- the common denominator `q₁` (a multiple of `4`) -/
theorem exists_q1 (QM : QuarterModel m₁ m₂ m₃) : ∃ q₁ : ℕ, 0 < q₁ ∧ 4 ∣ q₁ ∧
    ∀ a : Idx m₁ m₂ m₃, (∃ z : ℤ, (q₁ : ℝ) * QM.T.startOf a = z) ∧ ∃ z : ℤ, (q₁ : ℝ) * QM.T.endOf a = z := by
  classical
  choose rb hrb using fun a => (endpoints_rat QM.T QM.rational a).1
  choose re hre using fun a => (endpoints_rat QM.T QM.rational a).2
  set P := ∏ a, ((rb a).den * (re a).den)
  have hP : 0 < P := Finset.prod_pos fun a _ => Nat.mul_pos (rb a).den_pos (re a).den_pos
  have hprod : ∀ a, (rb a).den * (re a).den ∣ P := fun a =>
    Finset.dvd_prod_of_mem (fun a => (rb a).den * (re a).den) (Finset.mem_univ a)
  refine ⟨4 * P, by positivity, dvd_mul_right _ _, fun a => ⟨?_, ?_⟩⟩
  · rw [hrb a]
    exact int_of_den_dvd _ (((dvd_mul_right _ _).trans (hprod a)).trans (dvd_mul_left _ _))
  · rw [hre a]
    exact int_of_den_dvd _ (((dvd_mul_left _ _).trans (hprod a)).trans (dvd_mul_left _ _))

/-- the grid facts -/
structure GridOK {l : Fin 3} {Q : ℕ} (QM : QuarterModel m₁ m₂ m₃) (G : LGrid QM.T Q l) : Prop where
  hB : ∀ a, (Q : ℝ) * QM.T.startOf a.1 = G.B a
  hE : ∀ a, (Q : ℝ) * QM.T.endOf a.1 = G.E a
  hgap : ∀ a a', G.e a < G.e a' → G.E a + 1 < G.B a'
  hwrap : ∀ a a', G.E a' + 1 < G.B a + Q
  hR : 4 * G.R = Q

theorem gridOK (QM : QuarterModel m₁ m₂ m₃) {q₁ : ℕ} (hq₁ : 0 < q₁)
    (hden : ∀ a : Idx m₁ m₂ m₃, (∃ z : ℤ, (q₁ : ℝ) * QM.T.startOf a = z) ∧ ∃ z : ℤ, (q₁ : ℝ) * QM.T.endOf a = z)
    {Q : ℕ} (hadm : Admissible q₁ Q) (hQ2 : 2 * q₁ ≤ Q) {l : Fin 3} (G : LGrid QM.T Q l) : GridOK QM G := by
  classical
  obtain ⟨k, hk⟩ := hadm.2
  have hk2 : 2 ≤ k := by
    by_contra h; push Not at h
    have : Q ≤ q₁ * 1 := hk ▸ Nat.mul_le_mul_left _ (by omega)
    omega
  choose zs hzs using fun a => (hden a).1
  choose ze hze using fun a => (hden a).2
  obtain ⟨m', e', -, hord', hwrap', hpos', hmass'⟩ := list_data QM.T l
  have hQk : (Q : ℝ) = q₁ * k := by exact_mod_cast hk
  have hBs : ∀ a : ListIdx m₁ m₂ m₃ l, (Q : ℝ) * QM.T.startOf a.1 = ((k * zs a.1 : ℤ) : ℝ) := fun a => by
    push_cast; rw [hQk, mul_comm (q₁ : ℝ), mul_assoc, hzs]
  have hEs : ∀ a : ListIdx m₁ m₂ m₃ l, (Q : ℝ) * QM.T.endOf a.1 = ((k * ze a.1 : ℤ) : ℝ) := fun a => by
    push_cast; rw [hQk, mul_comm (q₁ : ℝ), mul_assoc, hze]
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hadm.1
  have hle : ∀ a : ListIdx m₁ m₂ m₃ l, k * zs a.1 ≤ k * ze a.1 := fun a => by
    have h1 : ((k * zs a.1 : ℤ) : ℝ) ≤ ((k * ze a.1 : ℤ) : ℝ) := by
      rw [← hBs, ← hEs]; nlinarith [hpos' a]
    exact_mod_cast h1
  have hBE' : ∀ a : ListIdx m₁ m₂ m₃ l, G.B a = k * zs a.1 ∧ G.E a = k * ze a.1 := fun a => by
    have h := G.hdig a
    rw [fullDigits, hBs, hEs, Int.ceil_intCast, Int.floor_intCast] at h
    have h' := congrArg (fun s : Finset ℤ => (s : Set ℤ)) h
    simp only [Finset.coe_Icc] at h'
    exact ((Set.Icc_eq_Icc_iff (hle a)).1 h').imp Eq.symm Eq.symm
  have hB : ∀ a : ListIdx m₁ m₂ m₃ l, (Q : ℝ) * QM.T.startOf a.1 = G.B a := fun a => by
    rw [(hBE' a).1, hBs]
  have hE : ∀ a : ListIdx m₁ m₂ m₃ l, (Q : ℝ) * QM.T.endOf a.1 = G.E a := fun a => by
    rw [(hBE' a).2, hEs]
  have hkz : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨hB, hE, fun a a' h => ?_, fun a a' => ?_, ?_⟩
  · have h1 := G.hord a a' h
    rw [(hBE' a).2, (hBE' a').1] at h1 ⊢
    have h2 : ze a.1 < zs a'.1 := lt_of_mul_lt_mul_left h1 hkz.le
    have h3 : k * ze a.1 + k ≤ k * zs a'.1 := by nlinarith
    have : (2 : ℤ) ≤ k := by exact_mod_cast hk2
    omega
  · have h1 := G.hwrap a a'
    rw [(hBE' a').2, (hBE' a).1] at h1 ⊢
    have hQz : (Q : ℤ) = k * q₁ := by push_cast [hk]; ring
    rw [hQz] at h1 ⊢
    have h2 : ze a'.1 < zs a.1 + q₁ := by
      have : k * ze a'.1 < k * (zs a.1 + q₁) := by linarith
      exact lt_of_mul_lt_mul_left this hkz.le
    have h3 : k * ze a'.1 + k ≤ k * zs a.1 + k * q₁ := by nlinarith
    have : (2 : ℤ) ≤ k := by exact_mod_cast hk2
    omega
  · have hm : listMass QM.T l = 1 / 4 := by
      fin_cases l
      · exact QM.massA
      · exact QM.massB
      · exact QM.massC
    have h1 : ((4 : ℤ) * ∑ a, (G.E a - G.B a) : ℝ) = Q := by
      push_cast
      rw [show (∑ a : ListIdx m₁ m₂ m₃ l, ((G.E a : ℝ) - G.B a)) =
        Q * ∑ a : ListIdx m₁ m₂ m₃ l, (QM.T.endOf a.1 - QM.T.startOf a.1) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [mul_sub, hB, hE]]
      rw [hmass', hm]; ring
    have h2 : (4 : ℤ) * ∑ a, (G.E a - G.B a) = Q := by exact_mod_cast h1
    have h3 : ((G.R : ℕ) : ℤ) = ∑ a, (G.E a - G.B a) := by
      simp only [LGrid.R]; push_cast
      exact Finset.sum_congr rfl fun a _ => Int.toNat_of_nonneg (by have := G.hBE a; omega)
    omega

/-- `q^{B_a} = e^{2πi b_a}` -/
theorem zq_pow_eq_cis1 {Q : ℕ} (hQ : 0 < Q) (x : ℝ) (n : ℤ) (h : (Q : ℝ) * x = n) : zq Q ^ n = cis1 x := by
  rw [zq, cis1, ← Complex.exp_int_mul]
  congr 1
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hx : (x : ℂ) = n / Q := by
    rw [eq_div_iff hQ', mul_comm]; exact_mod_cast h
  rw [hx]; field_simp

/-- `e^{2πi x}^{q₁} = 1` for `q₁ x ∈ ℤ` -/
theorem cis1_pow_eq_one {q₁ : ℕ} (x : ℝ) (h : ∃ z : ℤ, (q₁ : ℝ) * x = z) : cis1 x ^ q₁ = 1 := by
  obtain ⟨z, hz⟩ := h
  rw [cis1, ← Complex.exp_nat_mul]
  have : (q₁ : ℂ) * (2 * Real.pi * Complex.I * x) = z * (2 * Real.pi * Complex.I) := by
    have hz' : (q₁ : ℂ) * (x : ℂ) = z := by exact_mod_cast hz
    linear_combination (2 * Real.pi * Complex.I) * hz'
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I z

end Circle.QF2
