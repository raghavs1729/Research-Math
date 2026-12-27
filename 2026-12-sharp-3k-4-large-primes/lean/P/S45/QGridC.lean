import P.S45.PIntGrid
import P.S45.QOnePoleGlue

/-!
# S45/QGridC — the grid at a quarter, closed pattern (`GridDataQc`)

`PInt.GridData` (PIntDefs.lean) with `QuarterModel` for `MatchedMinimum` and the closed pattern `Sep.clC` for `clA`;
proof: PIntGrid's `gridData` word for word with these two substitutions (all lists closed: the digits of arc `a`
are `[Q b_a, Q e_a]`; every list has mass `1/4`, so `R_l = ⌊aQ⌋` for every list).
-/

open MvPolynomial Circle Circle.QC Matrix QBun

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace Circle

namespace S45

namespace PInt

open Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Fq" => Fp m₁ m₂ m₃

/-- **the grid at a quarter, closed pattern** (`GridData` with `QuarterModel`, `clC`) -/
def GridDataQc : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : QuarterModel m₁ m₂ m₃), ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∃ Bz Ez : Idx m₁ m₂ m₃ → ℤ,
      (∀ a, MM.T.digitsOfArc Q clC a = Finset.Icc (Bz a) (Ez a)) ∧
      (∃ (A0 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)))
          (d0 : LaurentPolynomial (Fp m₁ m₂ m₃)),
        GLm MM.T Q clC * (Matrix.of fun a b => LaurentPolynomial.T (-Bz a) * A0 a b) = d0 • 1 ∧
        (∀ a b, ∀ k ∈ (A0 a b).coeff.support, (0 : ℤ) ≤ k) ∧ (∀ k ∈ d0.coeff.support, (0 : ℤ) ≤ k) ∧ d0.coeff 0 ≠ 0) ∧
      (∃ (Ai : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)))
          (di : LaurentPolynomial (Fp m₁ m₂ m₃)),
        GLm MM.T Q clC * (Matrix.of fun a b => LaurentPolynomial.T (-Ez a) * Ai a b) = di • 1 ∧
        (∀ a b, ∀ k ∈ (Ai a b).coeff.support, k ≤ (0 : ℤ)) ∧ (∀ k ∈ di.coeff.support, k ≤ (0 : ℤ)) ∧ di.coeff 0 ≠ 0) ∧
      ∀ n₀ : ℕ, ∃ (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)))
          (π : LaurentPolynomial (Fp m₁ m₂ m₃)) (c : Fp m₁ m₂ m₃) (k : ℤ) (e : ℕ → ℕ),
        GLm MM.T Q clC * A =
          (π * (LaurentPolynomial.C c * LaurentPolynomial.T k *
            ∏ n ∈ (Finset.range ⌊MM.T.A.mass * Q⌋₊).erase n₀, linF m₁ m₂ m₃ Q n ^ e n)) • 1 ∧
        c ≠ 0 ∧ (π = 1 ∨ (n₀ < ⌊MM.T.A.mass * Q⌋₊ ∧ π = linF m₁ m₂ m₃ Q n₀))


theorem gridDataQc : GridDataQc := by
  intro m₁ m₂ m₃ MM
  classical
  choose rb hrb using fun a => (endpoints_rat MM.T MM.rational a).1
  choose re hre using fun a => (endpoints_rat MM.T MM.rational a).2
  have hq₀pos : 0 < ∏ a, ((rb a).den * (re a).den) :=
    Finset.prod_pos fun a _ => Nat.mul_pos (rb a).den_pos (re a).den_pos
  refine ⟨∏ a, ((rb a).den * (re a).den), 2 * ∏ a, ((rb a).den * (re a).den), hq₀pos, fun Q _ hQ₀ hadm => ?_⟩
  generalize hq₀ : ∏ a, ((rb a).den * (re a).den) = q₀ at hq₀pos hQ₀ hadm
  have hQ : 0 < Q := hadm.1
  have hprod : ∀ a, (rb a).den * (re a).den ∣ q₀ := fun a => by
    rw [← hq₀]; exact Finset.dvd_prod_of_mem (fun a => (rb a).den * (re a).den) (Finset.mem_univ a)
  have hdvd0 : ∀ a, (rb a).den ∣ q₀ ∧ (re a).den ∣ q₀ := fun a =>
    ⟨(dvd_mul_right _ _).trans (hprod a), (dvd_mul_left _ _).trans (hprod a)⟩
  have hdvd : ∀ a, (rb a).den ∣ Q ∧ (re a).den ∣ Q := fun a =>
    ⟨(hdvd0 a).1.trans hadm.2, (hdvd0 a).2.trans hadm.2⟩
  choose zb hzb using fun a => int_of_den_dvd (rb a) (hdvd a).1
  choose ze hze using fun a => int_of_den_dvd (re a) (hdvd a).2
  choose yb hyb using fun a => int_of_den_dvd (rb a) (hdvd0 a).1
  choose ye hye using fun a => int_of_den_dvd (re a) (hdvd0 a).2
  have hB : ∀ a, (Q : ℝ) * MM.T.startOf a = zb a := fun a => by rw [hrb a, hzb a]
  have hE : ∀ a, (Q : ℝ) * MM.T.endOf a = ze a := fun a => by rw [hre a, hze a]
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hq0r : (0 : ℝ) < q₀ := by exact_mod_cast hq₀pos
  have hposA : ∀ a, MM.T.startOf a < MM.T.endOf a := by
    intro a
    obtain ⟨m, e, hj, hord, hwrap, hpos, hmass⟩ := list_data MM.T (listOf a)
    exact hpos ⟨a, rfl⟩
  -- every arc carries at least two grid steps
  have hgap : ∀ a, zb a + 2 ≤ ze a := by
    intro a
    have hp := hposA a
    have h1 : ((yb a : ℤ) : ℝ) < ye a := by
      rw [← hyb a, ← hye a, ← hrb a, ← hre a]
      exact mul_lt_mul_of_pos_left hp hq0r
    have h1' : yb a < ye a := by exact_mod_cast h1
    have h2 : ((yb a + 1 : ℤ) : ℝ) ≤ ye a := by exact_mod_cast (show yb a + 1 ≤ ye a by omega)
    have h3 : (1 : ℝ) ≤ q₀ * (MM.T.endOf a - MM.T.startOf a) := by
      rw [mul_sub, hre a, hrb a, hye a, hyb a]
      push_cast at h2
      linarith
    have h4 : (2 * q₀ : ℝ) ≤ Q := by exact_mod_cast hQ₀
    have h5 : (2 : ℝ) ≤ Q * (MM.T.endOf a - MM.T.startOf a) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_pos.2 hp).le]
    have h6 : ((zb a + 2 : ℤ) : ℝ) ≤ ze a := by
      push_cast
      rw [← hB a, ← hE a]
      linarith
    exact_mod_cast h6
  obtain ⟨Bz, hBz⟩ : ∃ Bz : Idx m₁ m₂ m₃ → ℤ, Bz = fun a => if clC (listOf a) = true then zb a else zb a + 1 :=
    ⟨_, rfl⟩
  obtain ⟨Ez, hEz⟩ : ∃ Ez : Idx m₁ m₂ m₃ → ℤ, Ez = fun a => if clC (listOf a) = true then ze a else ze a - 1 :=
    ⟨_, rfl⟩
  have hBz1 : ∀ a, zb a ≤ Bz a ∧ Bz a ≤ zb a + 1 := by
    intro a; simp only [hBz]; split_ifs <;> omega
  have hEz1 : ∀ a, ze a - 1 ≤ Ez a ∧ Ez a ≤ ze a := by
    intro a; simp only [hEz]; split_ifs <;> omega
  have hBEz : ∀ a, Bz a ≤ Ez a ∧ Ez a - Bz a ≤ ze a - zb a := by
    intro a; have := hgap a; simp only [hBz, hEz]; split_ifs <;> omega
  have hdig : ∀ a, MM.T.digitsOfArc Q clC a = Finset.Icc (Bz a) (Ez a) := by
    intro a
    simp only [Trio.digitsOfArc, hBz, hEz, hB, hE, Int.ceil_intCast, Int.floor_intCast]
    split_ifs
    · rfl
    · ext u
      simp only [Finset.mem_Ioo, Finset.mem_Icc]
      omega
  have hlist : ∀ l : Fin 3, ∃ (m : ℕ) (e : ListIdx m₁ m₂ m₃ l ≃ Fin m),
      (∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) ∧
      (∀ a a' : ListIdx m₁ m₂ m₃ l, e a < e a' → Ez a.1 < Bz a'.1) ∧
      (∀ a a' : ListIdx m₁ m₂ m₃ l, Ez a'.1 < Bz a.1 + Q) ∧
      ∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat ≤ ⌊MM.T.A.mass * Q⌋₊ := by
    intro l
    obtain ⟨m, e, hj, hord, hwrap, hpos, hmass⟩ := list_data MM.T l
    refine ⟨m, e, hj, fun a a' h => ?_, fun a a' => ?_, ?_⟩
    · have h0 := hord a a' h
      have h1 : (ze a.1 : ℝ) < zb a'.1 := by
        rw [← hB, ← hE]; exact mul_lt_mul_of_pos_left h0 hQr
      have h2 : ze a.1 < zb a'.1 := by exact_mod_cast h1
      have h3 := (hEz1 a.1).2
      have h4 := (hBz1 a'.1).1
      omega
    · have h0 := hwrap a a'
      have h1 : (ze a'.1 : ℝ) < zb a.1 + Q := by
        rw [← hB, ← hE]; nlinarith
      have h2 : ze a'.1 < zb a.1 + Q := by exact_mod_cast h1
      have h3 := (hEz1 a'.1).2
      have h4 := (hBz1 a.1).1
      omega
    · apply Nat.le_floor
      have hm : listMass MM.T l = MM.T.A.mass := by
        fin_cases l
        · rfl
        · show MM.T.B.mass = MM.T.A.mass; rw [MM.massA, MM.massB]
        · show MM.T.C.mass = MM.T.A.mass; rw [MM.massA, MM.massC]
      have h1 : ((∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat : ℕ) : ℝ) ≤
          ∑ a : ListIdx m₁ m₂ m₃ l, ((ze a.1 : ℝ) - zb a.1) := by
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have h2 := hBEz a.1
        have h3 : ((Ez a.1 - Bz a.1).toNat : ℤ) = Ez a.1 - Bz a.1 := Int.toNat_of_nonneg (by omega)
        have h4 : ((Ez a.1 - Bz a.1).toNat : ℤ) ≤ ze a.1 - zb a.1 := by omega
        exact_mod_cast h4
      have h5 : ∑ a : ListIdx m₁ m₂ m₃ l, ((ze a.1 : ℝ) - zb a.1) =
          Q * ∑ a : ListIdx m₁ m₂ m₃ l, (MM.T.endOf a.1 - MM.T.startOf a.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_sub, hB, hE]
      rw [h5, hmass, hm, mul_comm] at h1
      exact h1
  have hLG : ∀ l : Fin 3,
      LGrid (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gridL MM.T Q clC a'.1 a.1)
          (fun a => Bz a.1) (fun a => Ez a.1)
          (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat)) ∧
        ∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat < Q := by
    intro l
    obtain ⟨m, e, hj, hord, hwrap, -⟩ := hlist l
    exact lgrid MM.T Q clC l e (fun a => Bz a.1) (fun a => Ez a.1) (fun a => hdig a.1) hj
      (fun a => (hBEz a.1).1) hord hwrap
  have hoff : ∀ a' a : Idx m₁ m₂ m₃, listOf a' ≠ listOf a → GLm MM.T Q clC a' a = 0 :=
    fun a' a h => gridL_off MM.T Q clC h
  choose A0 d0 h01 h02 h03 h04 using fun l => (hLG l).1.frame0
  choose Ai di hi1 hi2 hi3 hi4 using fun l => (hLG l).1.frameInf
  refine ⟨Bz, Ez, hdig,
    ⟨_, _, block_frame listOf (GLm MM.T Q clC) hoff (fun a => LaurentPolynomial.T (-Bz a)) A0 d0 h01, ?_, ?_, ?_⟩,
    ⟨_, _, block_frame listOf (GLm MM.T Q clC) hoff (fun a => LaurentPolynomial.T (-Ez a)) Ai di hi1, ?_, ?_, ?_⟩,
    ?_⟩
  · intro a b
    show Lo 0 _
    split_ifs with h
    · have := (h02 (listOf b) ⟨a, h⟩ ⟨b, rfl⟩).mul
        (Lo.prod (Finset.univ.erase (listOf b)) d0 fun l _ => by
          have := Lo_of_lo (d0 l); rwa [h04 l] at this)
      simpa using this
    · exact Lo.zero 0
  · have := Lo_of_lo (∏ l, d0 l)
    rw [lo_prod3 d0 h03 h04] at this
    exact this
  · have := coeff_lo_ne_zero (f := ∏ l, d0 l) (Finset.prod_ne_zero_iff.2 fun l _ => h03 l)
    rw [lo_prod3 d0 h03 h04] at this
    exact this
  · intro a b
    show Hi 0 _
    split_ifs with h
    · have := (hi2 (listOf b) ⟨a, h⟩ ⟨b, rfl⟩).mul
        (Hi.prod (Finset.univ.erase (listOf b)) di fun l _ => by
          have := Hi_of_hi (di l); rwa [hi4 l] at this)
      simpa using this
    · exact Hi.zero 0
  · have := Hi_of_hi (∏ l, di l)
    rw [hi_prod3 di hi3 hi4] at this
    exact this
  · have := coeff_hi_ne_zero (f := ∏ l, di l) (Finset.prod_ne_zero_iff.2 fun l _ => hi3 l)
    rw [hi_prod3 di hi3 hi4] at this
    exact this
  · intro n₀
    choose c k hc hdet using fun l => det_factor (hLG l).1
    have hRN : ∀ l : Fin 3, ∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat ≤ ⌊MM.T.A.mass * Q⌋₊ := by
      intro l
      obtain ⟨m, e, -, -, -, h⟩ := hlist l
      exact h
    have hdetR : ∀ l : Fin 3,
        (Matrix.of fun a' a : {a // listOf a = l} => GLm MM.T Q clC a'.1 a.1).det =
          LaurentPolynomial.C (c l) * LaurentPolynomial.T (k l) *
            ∏ n ∈ Finset.range (∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat), linF m₁ m₂ m₃ Q n := by
      intro l
      rw [← piS_setS Q (R := ∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat) (hLG l).2.le]
      exact hdet l
    obtain ⟨A, π, e, hA, hπ⟩ := simple_glue listOf (GLm MM.T Q clC) hoff
      (fun l => LaurentPolynomial.C (c l) * LaurentPolynomial.T (k l)) (linF m₁ m₂ m₃ Q)
      (fun l => ∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat) ⌊MM.T.A.mass * Q⌋₊ hRN hdetR n₀
    have hu : ∏ l, (LaurentPolynomial.C (c l) * LaurentPolynomial.T (k l) : LaurentPolynomial (Fp m₁ m₂ m₃)) =
        LaurentPolynomial.C (∏ l, c l) * LaurentPolynomial.T (∑ l, k l) := by
      rw [Finset.prod_mul_distrib,
        map_prod (LaurentPolynomial.C : Fp m₁ m₂ m₃ →+* LaurentPolynomial (Fp m₁ m₂ m₃)), prod_T]
    rw [hu] at hA
    exact ⟨A, π, ∏ l, c l, ∑ l, k l, e, hA, Finset.prod_ne_zero_iff.2 fun l _ => hc l, hπ⟩


end PInt

end S45

end Circle
