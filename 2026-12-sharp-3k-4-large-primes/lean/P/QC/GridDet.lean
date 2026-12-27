import P.QC.GridDetCore
import P.Circle.QActiveStatements

/-!
# QC/GridDet — Q21 `quarter_grid_det`: STATEMENT FINDING and the corrected statement

**Statement finding.** `Circle.quarter_grid_det` (`P/Circle/QActiveStatements.lean`) says:
for `s ∈ {1, …, Q}`, `det G_l(T_s) = 0 ↔ s ≤ Q/4`. With own matrix `Trio.gAt` (row
exponent `j(a') u`, `j(a') = 0, …, m − 1`) this is false for every quarter model and every admissible
`Q ≥ 4`: the zeros are `s = 0, 1, …, Q/4 − 1` (mod `Q`), so at `s = Q/4` the determinant is NOT zero and at
`s = Q` it IS zero. The source (`w2-a6.tex` eq. `eq:w2-G`, `w3-orbit.tex` lem:w3-grid(a)) indexes the rows
by `(j − 1) u`; matrix at `T` is the source's at `qT`, which moves the zeros from
`q^1, …, q^R` to `q^0, …, q^{R−1}` (`R = Q/4`). Checked numerically (two examples) and proved below:
`quarter_grid_det_planner_false`.

**Corrected statement** (`quarter_grid_det'`): for `0 ≤ s < Q`, `det G_l(T_s) = 0 ↔ s < Q/4`. (Equivalently,
for `1 ≤ s ≤ Q`: `det G_l(T_{s−1}) = 0 ↔ s ≤ Q/4`, the source's form.) The simple-zero part is not stated
(as in outline).
-/

open Finset Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {m₁ m₂ m₃ : ℕ}

/-- mass of list `l` -/
def listMass (T : Trio m₁ m₂ m₃) : Fin 3 → ℝ := ![T.A.mass, T.B.mass, T.C.mass]

/-- the data of one list used for Q21 -/
def ListData (T : Trio m₁ m₂ m₃) (l : Fin 3) : Prop :=
  ∃ (m : ℕ) (e : ListIdx m₁ m₂ m₃ l ≃ Fin m), (∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) ∧
      (∀ a a' : ListIdx m₁ m₂ m₃ l, e a < e a' → T.endOf a.1 < T.startOf a'.1) ∧
      (∀ a a' : ListIdx m₁ m₂ m₃ l, T.endOf a'.1 < T.startOf a.1 + 1) ∧
      (∀ a : ListIdx m₁ m₂ m₃ l, T.startOf a.1 < T.endOf a.1) ∧
      ∑ a : ListIdx m₁ m₂ m₃ l, (T.endOf a.1 - T.startOf a.1) = listMass T l

/-- list `0` as `Fin m₁` -/
def listEquiv0 : ListIdx m₁ m₂ m₃ 0 ≃ Fin m₁ where
  toFun a := match a with
    | ⟨Sum.inl i, _⟩ => i
    | ⟨(Sum.inr (Sum.inl _)), h⟩ => absurd h (by simp [listOf])
    | ⟨(Sum.inr (Sum.inr _)), h⟩ => absurd h (by simp [listOf])
  invFun i := ⟨Sum.inl i, rfl⟩
  left_inv := by
    rintro ⟨(i | i | i), h⟩
    all_goals first | rfl | (simp [listOf] at h; done)
  right_inv := fun _ => rfl

theorem listData0 (T : Trio m₁ m₂ m₃) : ListData T 0 := by
  refine ⟨m₁, listEquiv0, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨(i | i | i), h⟩
    all_goals first | rfl | (simp [listOf] at h; done)
  · rintro ⟨(i | i | i), h⟩ ⟨(i' | i' | i'), h'⟩ hlt
    all_goals first | exact T.A.ordered _ _ hlt | (simp [listOf] at h; done) |
      (simp [listOf] at h'; done)
  · rintro ⟨(i | i | i), h⟩ ⟨(i' | i' | i'), h'⟩
    all_goals first | exact T.A.wrap _ _ | (simp [listOf] at h; done) |
      (simp [listOf] at h'; done)
  · rintro ⟨(i | i | i), h⟩
    all_goals first | exact T.A.pos _ | (simp [listOf] at h; done)
  · rw [← listEquiv0.symm.sum_comp]
    rfl

/-- list `1` as `Fin m₂` -/
def listEquiv1 : ListIdx m₁ m₂ m₃ 1 ≃ Fin m₂ where
  toFun a := match a with
    | ⟨Sum.inr (Sum.inl i), _⟩ => i
    | ⟨(Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨(Sum.inr (Sum.inr _)), h⟩ => absurd h (by simp [listOf])
  invFun i := ⟨Sum.inr (Sum.inl i), rfl⟩
  left_inv := by
    rintro ⟨(i | i | i), h⟩
    all_goals first | rfl | (simp [listOf] at h; done)
  right_inv := fun _ => rfl

theorem listData1 (T : Trio m₁ m₂ m₃) : ListData T 1 := by
  refine ⟨m₂, listEquiv1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨(i | i | i), h⟩
    all_goals first | rfl | (simp [listOf] at h; done)
  · rintro ⟨(i | i | i), h⟩ ⟨(i' | i' | i'), h'⟩ hlt
    all_goals first | exact T.B.ordered _ _ hlt | (simp [listOf] at h; done) |
      (simp [listOf] at h'; done)
  · rintro ⟨(i | i | i), h⟩ ⟨(i' | i' | i'), h'⟩
    all_goals first | exact T.B.wrap _ _ | (simp [listOf] at h; done) |
      (simp [listOf] at h'; done)
  · rintro ⟨(i | i | i), h⟩
    all_goals first | exact T.B.pos _ | (simp [listOf] at h; done)
  · rw [← listEquiv1.symm.sum_comp]
    rfl

/-- list `2` as `Fin m₃` -/
def listEquiv2 : ListIdx m₁ m₂ m₃ 2 ≃ Fin m₃ where
  toFun a := match a with
    | ⟨Sum.inr (Sum.inr i), _⟩ => i
    | ⟨(Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨(Sum.inr (Sum.inl _)), h⟩ => absurd h (by simp [listOf])
  invFun i := ⟨Sum.inr (Sum.inr i), rfl⟩
  left_inv := by
    rintro ⟨(i | i | i), h⟩
    all_goals first | rfl | (simp [listOf] at h; done)
  right_inv := fun _ => rfl

theorem listData2 (T : Trio m₁ m₂ m₃) : ListData T 2 := by
  refine ⟨m₃, listEquiv2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨(i | i | i), h⟩
    all_goals first | rfl | (simp [listOf] at h; done)
  · rintro ⟨(i | i | i), h⟩ ⟨(i' | i' | i'), h'⟩ hlt
    all_goals first | exact T.C.ordered _ _ hlt | (simp [listOf] at h; done) |
      (simp [listOf] at h'; done)
  · rintro ⟨(i | i | i), h⟩ ⟨(i' | i' | i'), h'⟩
    all_goals first | exact T.C.wrap _ _ | (simp [listOf] at h; done) |
      (simp [listOf] at h'; done)
  · rintro ⟨(i | i | i), h⟩
    all_goals first | exact T.C.pos _ | (simp [listOf] at h; done)
  · rw [← listEquiv2.symm.sum_comp]
    rfl

theorem list_data (T : Trio m₁ m₂ m₃) (l : Fin 3) : ListData T l := by
  fin_cases l
  · exact listData0 T
  · exact listData1 T
  · exact listData2 T

/-- the endpoints are rational -/
theorem endpoints_rat (T : Trio m₁ m₂ m₃) (hT : T.Rational) (a : Idx m₁ m₂ m₃) :
    (∃ r : ℚ, T.startOf a = r) ∧ ∃ r : ℚ, T.endOf a = r := by
  rcases a with i | j | k
  · exact hT.1 i
  · exact hT.2.1 j
  · exact hT.2.2 k

theorem int_of_den_dvd (r : ℚ) {Q : ℕ} (h : r.den ∣ Q) : ∃ z : ℤ, (Q : ℝ) * (r : ℝ) = z := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * r.num, ?_⟩
  have h1 : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  rw [hc]; push_cast
  rw [← h1]; ring

theorem isPrimitiveRoot_zeta (Q : ℕ) [NeZero Q] : IsPrimitiveRoot (zeta Q) Q :=
  Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)

/-- the closed digits of one list of a quarter model on an admissible grid: runs `[B_a, E_a]` in order,
inside one window of length `< Q`, with total length `Q/4` -/
def ListGrid (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (l : Fin 3) : Prop :=
  ∃ (m : ℕ) (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ),
    (∀ a, B a ≤ E a) ∧ (∀ a a', e a < e a' → E a < B a') ∧ (∀ a a', E a' < B a + Q) ∧
    (∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a)) ∧
    QM.T.digitsOfList Q (fun _ => true) l = digU B E ∧ (∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) ∧
    ∑ a, (E a - B a).toNat = Q / 4

theorem exists_listGrid (QM : QuarterModel m₁ m₂ m₃) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → ∀ l : Fin 3, ListGrid QM Q l := by
  classical
  choose rb hrb using fun a => (endpoints_rat QM.T QM.rational a).1
  choose re hre using fun a => (endpoints_rat QM.T QM.rational a).2
  refine ⟨∏ a, ((rb a).den * (re a).den), Finset.prod_pos fun a _ => Nat.mul_pos (rb a).den_pos (re a).den_pos,
    fun Q _ hadm l => ?_⟩
  have hQ : 0 < Q := hadm.1
  have hprod : ∀ a, (rb a).den * (re a).den ∣ ∏ a, ((rb a).den * (re a).den) := fun a =>
    Finset.dvd_prod_of_mem (fun a => (rb a).den * (re a).den) (Finset.mem_univ a)
  have hdvd : ∀ a, (rb a).den ∣ Q ∧ (re a).den ∣ Q := fun a =>
    ⟨(dvd_mul_right _ _).trans ((hprod a).trans hadm.2), (dvd_mul_left _ _).trans ((hprod a).trans hadm.2)⟩
  choose zb hzb using fun a => int_of_den_dvd (rb a) (hdvd a).1
  choose ze hze using fun a => int_of_den_dvd (re a) (hdvd a).2
  have hB : ∀ a, (Q : ℝ) * QM.T.startOf a = zb a := fun a => by rw [hrb a, hzb a]
  have hE : ∀ a, (Q : ℝ) * QM.T.endOf a = ze a := fun a => by rw [hre a, hze a]
  obtain ⟨m, e, hj, hord, hwrap, hpos, hmass⟩ := list_data QM.T l
  set B : ListIdx m₁ m₂ m₃ l → ℤ := fun a => zb a.1
  set E : ListIdx m₁ m₂ m₃ l → ℤ := fun a => ze a.1
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hBE : ∀ a, B a ≤ E a := fun a => by
    have := hpos a
    have h1 : (B a : ℝ) ≤ E a := by
      simp only [B, E]; rw [← hB, ← hE]; nlinarith
    exact_mod_cast h1
  have hord' : ∀ a a', e a < e a' → E a < B a' := fun a a' h => by
    have := hord a a' h
    have h1 : (E a : ℝ) < B a' := by
      simp only [B, E]; rw [← hB, ← hE]; nlinarith
    exact_mod_cast h1
  have hwrap' : ∀ a a', E a' < B a + Q := fun a a' => by
    have := hwrap a a'
    have h1 : (E a' : ℝ) < B a + Q := by
      simp only [B, E]; rw [← hB, ← hE]; nlinarith
    exact_mod_cast h1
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
  exact ⟨m, e, B, E, hBE, hord', hwrap', hdig, hU, hj, hR'⟩

/-- matrix of one list is the abstract grid matrix -/
theorem gAt_eq_gMat (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (l : Fin 3) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ)
    (hdig : ∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a))
    (hU : QM.T.digitsOfList Q (fun _ => true) l = digU B E)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) (s : ℕ) :
    (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => QM.T.gAt Q (fun _ => true) s a'.1 a.1) =
      gMat (q := zeta Q) e B E (zeta Q ^ (s : ℤ)) := by
  ext a' a
  simp only [Matrix.of_apply, Trio.gAt, gMat, a'.2, a.2, if_true, hdig, hj, dPr, Trio.Dprime, hU]

/-- **Q21, corrected form**: for `0 ≤ s < Q`, `det G_l(T_s) = 0 ↔ s < Q/4` -/
theorem quarter_grid_det' (QM : QuarterModel m₁ m₂ m₃) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → ∀ l : Fin 3, ∀ s : ℕ, s < Q →
      ((Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => QM.T.gAt Q (fun _ => true) s a'.1 a.1).det = 0 ↔
        s < Q / 4) := by
  obtain ⟨q₀, hq₀, H⟩ := exists_listGrid QM
  refine ⟨q₀, hq₀, fun Q _ hadm l s hs => ?_⟩
  obtain ⟨m, e, B, E, hBE, hord, hwrap, hdig, hU, hj, hR⟩ := H Q hadm l
  rw [gAt_eq_gMat QM Q l e B E hdig hU hj, det_G_eq_zero_iff e (isPrimitiveRoot_zeta Q) hadm.1 B E hBE hord hwrap hs,
    hR]

/-- **Q21 is false** for every quarter model -/
theorem quarter_grid_det_planner_false (QM : QuarterModel m₁ m₂ m₃) :
    ¬ ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → ∀ l : Fin 3, ∀ s ∈ Finset.Icc 1 Q,
      ((Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => QM.T.gAt Q (fun _ => true) s a'.1 a.1).det = 0 ↔
        s ≤ Q / 4) := by
  rintro ⟨q₀, hq₀, H⟩
  obtain ⟨q₁, hq₁, H'⟩ := quarter_grid_det' QM
  set Q := 4 * q₀ * q₁
  have hQ : 0 < Q := by positivity
  have hP : 0 < q₀ * q₁ := by positivity
  have hQ4 : Q / 4 = q₀ * q₁ := by
    show 4 * q₀ * q₁ / 4 = _; rw [mul_assoc]; exact Nat.mul_div_cancel_left _ (by norm_num)
  have hQe : Q = 4 * (q₀ * q₁) := by show 4 * q₀ * q₁ = _; ring
  have : NeZero Q := ⟨hQ.ne'⟩
  have h1 := H Q ⟨hQ, Dvd.intro (4 * q₁) (by ring)⟩ 0 (Q / 4)
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have h2 := H' Q ⟨hQ, Dvd.intro_left (4 * q₀) rfl⟩ 0 (Q / 4) (by omega)
  have : ¬ (Q / 4 < Q / 4) := lt_irrefl _
  exact this (h2.1 (h1.2 le_rfl))

/-- **Q21, corrected statement** (lean-plan), verbatim -/
theorem quarter_grid_det_proof : quarter_grid_detStatement := fun QM => quarter_grid_det' QM

end Circle.QC
