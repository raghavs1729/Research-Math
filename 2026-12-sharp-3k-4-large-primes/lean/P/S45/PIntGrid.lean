import P.S45.PIntDefs
import P.S45.PIntGridAbs

/-!
# S45/PIntGrid — `PInt.GridData`: the grid at a matched minimum (closed pattern `clA`)

Port of the quarter's `QC/GridDet.lean` (`exists_listGrid`) and `QC/QBStep.lean` (`lgrid`, `full_frames`) to
`Sep.gridL MM.T Q clA` (lists `0`, `1` closed, list `2` open).

With `q₀` a common denominator of the endpoints and `q₀ ∣ Q`, `Q b_a = zb_a`, `Q e_a = ze_a` are integers; the
digits of arc `a` are `[zb_a, ze_a]` (closed list) or `[zb_a + 1, ze_a − 1]` (open list; nonempty for `Q ≥ 2 q₀`).
Each list is a grid of `QC/GridDetCore.lean` with `R_l = Σ_a (E_a − B_a) ≤ ⌊aQ⌋`, so `LGrid` holds with
`S_l = {ζ^n : n < R_l}` (`lgrid`), which gives the frames at `0`, `∞` (`LGrid.frame0`, `frameInf`, `block_frame`) and
`det G_l = c T^k ∏_{n < R_l} (T − ζ^n)` (`det_factor`, `simple_glue`).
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

/-! ## the lists (as in the quarter's `QC/GridDet.lean`) -/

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


/-! ## evaluation at `ζ^n` and one list of the grid -/

section Grid

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)

theorem zeta_pow_ne (n : ℕ) : algebraMap ℂ Fq (zeta Q ^ n) ≠ 0 :=
  (map_ne_zero _).2 (pow_ne_zero _ ((isPrimitiveRoot_zeta Q).ne_zero (NeZero.ne Q)))

/-- the point `ζ^n` -/
def ptS (n : ℕ) : Fqˣ := Units.mk0 _ (zeta_pow_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n)

theorem evL_ptS_T (s : ℕ) (n : ℤ) :
    evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (LaurentPolynomial.T n : Lp) =
      algebraMap ℂ Fq ((zeta Q ^ (s : ℤ)) ^ n) := by
  rw [evL, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, ptS, Units.val_mk0, ← map_zpow₀, zpow_natCast]

theorem evL_C' (ξ : Fqˣ) (c : Fq) : evL ξ (LaurentPolynomial.C c : Lp) = c := by
  rw [evL, LaurentPolynomial.eval₂_C, RingHom.id_apply]

theorem evL_gridL (s : ℕ) (a' a : Idx m₁ m₂ m₃) :
    evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (gridL T Q cl a' a) =
      algebraMap ℂ Fq (T.gAt Q cl s a' a) := by
  rw [gridL, Trio.gAt]
  split_ifs with h
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, evL_C', evL_ptS_T, ← map_mul]
    congr 1
    ring
  · simp

theorem gridL_off {a' a : Idx m₁ m₂ m₃} (h : listOf a' ≠ listOf a) : gridL T Q cl a' a = 0 := by
  simp [gridL, h]

theorem digU_eq (l : Fin 3) (B E : ListIdx m₁ m₂ m₃ l → ℤ)
    (hdig : ∀ a : ListIdx m₁ m₂ m₃ l, T.digitsOfArc Q cl a.1 = Finset.Icc (B a) (E a)) :
    T.digitsOfList Q cl l = digU B E := by
  ext u
  simp only [Trio.digitsOfList, digU, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, hu⟩
    exact ⟨⟨a, ha⟩, by rw [← hdig]; exact hu⟩
  · rintro ⟨a, hu⟩
    exact ⟨a.1, a.2, by rw [hdig]; exact hu⟩

/-- the matrix of one list at `T = ζ^s` is the abstract grid matrix -/
theorem gAt_eq_gMat (l : Fin 3) {m : ℕ} (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ)
    (hdig : ∀ a : ListIdx m₁ m₂ m₃ l, T.digitsOfArc Q cl a.1 = Finset.Icc (B a) (E a))
    (hU : T.digitsOfList Q cl l = digU B E)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) (s : ℕ) :
    (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => T.gAt Q cl s a'.1 a.1) =
      gMat (q := zeta Q) e B E (zeta Q ^ (s : ℤ)) := by
  ext a' a
  simp only [Matrix.of_apply, Trio.gAt, gMat, a'.2, a.2, if_true, hdig, hj, dPr, Trio.Dprime, hU]

open Classical in
/-- `{ζ^n : n < R}` -/
def setS (R : ℕ) : Finset Fqˣ := (Finset.range R).image (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q)

theorem ptS_inj {R : ℕ} (hR : R ≤ Q) (s : ℕ) (hs : s < R) (s' : ℕ) (hs' : s' < R)
    (h : ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s = ptS Q s') : s = s' := by
  have h1 := congrArg (fun ξ : Fqˣ => (ξ : Fq)) h
  simp only [ptS, Units.val_mk0] at h1
  have h2 := (algebraMap ℂ Fq).injective h1
  exact (isPrimitiveRoot_zeta Q).pow_inj (by omega) (by omega) h2

theorem card_setS {R : ℕ} (hR : R ≤ Q) : (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q R).card = R := by
  classical
  rw [setS, Finset.card_image_of_injOn, Finset.card_range]
  intro s hs s' hs' h
  exact ptS_inj Q hR s (Finset.mem_range.1 (Finset.mem_coe.1 hs)) s' (Finset.mem_range.1 (Finset.mem_coe.1 hs')) h

theorem piS_setS {R : ℕ} (hR : R ≤ Q) :
    piS (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q R) = ∏ n ∈ Finset.range R, linF m₁ m₂ m₃ Q n := by
  classical
  rw [piS, setS, Finset.prod_image fun s hs s' hs' h =>
    ptS_inj Q hR s (Finset.mem_range.1 hs) s' (Finset.mem_range.1 hs') h]
  rfl

/-- **one list of the grid** (the quarter's `QBun.lgrid`): `LGrid` with `S = {ζ^n : n < R}`, `R = Σ (E_a − B_a)` -/
theorem lgrid (l : Fin 3) {m : ℕ} (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ)
    (hdig : ∀ a : ListIdx m₁ m₂ m₃ l, T.digitsOfArc Q cl a.1 = Finset.Icc (B a) (E a))
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ))
    (hBE : ∀ a, B a ≤ E a) (hord : ∀ a a', e a < e a' → E a < B a') (hwrap : ∀ a a', E a' < B a + Q) :
    LGrid (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gridL T Q cl a'.1 a.1) B E
        (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (∑ a, (E a - B a).toNat)) ∧
      ∑ a, (E a - B a).toNat < Q := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hU := digU_eq T Q cl l B E hdig
  have hcard := card_digU e hQ B E hBE hord hwrap
  have hcardQ := card_digU_le e (isPrimitiveRoot_zeta Q) hQ B E hBE hord hwrap
  have hRQ : ∑ a, (E a - B a).toNat < Q := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have : IsEmpty (ListIdx m₁ m₂ m₃ l) := e.isEmpty
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact hQ
    · omega
  have hsum : ∀ (s : ℕ) (a' : ListIdx m₁ m₂ m₃ l),
      ∑ a : ListIdx m₁ m₂ m₃ l, T.gAt Q cl s a'.1 a.1 =
        (gMat (q := zeta Q) e B E (zeta Q ^ (s : ℤ)) *ᵥ fun _ => 1) a' := by
    intro s a'
    rw [← gAt_eq_gMat T Q cl l e B E hdig hU hj s]
    simp [Matrix.mulVec, dotProduct]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hRQ⟩
  · intro a' a
    show Lo (B a) (gridL T Q cl a'.1 a.1)
    rw [gridL]
    split_ifs
    · refine Lo.sum _ _ fun u hu => ?_
      rw [hdig a, Finset.mem_Icc] at hu
      exact ((Lo.C _).mul (Lo.T' hu.1)).mono (by omega)
    · exact Lo.zero _
  · intro a' a
    show Hi (E a) (gridL T Q cl a'.1 a.1)
    rw [gridL]
    split_ifs
    · refine Hi.sum _ _ fun u hu => ?_
      rw [hdig a, Finset.mem_Icc] at hu
      exact ((Hi.C _).mul (Hi.T' hu.2)).mono (by omega)
    · exact Hi.zero _
  · rw [card_setS Q hRQ.le, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ => Int.toNat_of_nonneg (by have := hBE a; omega)
  · intro ξ hξ a'
    unfold setS at hξ
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hξ
    rw [Finset.mem_range] at hs
    rw [map_sum]
    simp only [Matrix.of_apply, evL_gridL]
    rw [← map_sum, hsum s a', gMat_mulVec_one e (isPrimitiveRoot_zeta Q) hQ B E hBE hord hwrap hs]
    simp
  · intro h0
    have h1 := congrArg (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (∑ a, (E a - B a).toNat))) h0
    rw [RingHom.map_det, map_zero] at h1
    have e2 : (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (∑ a, (E a - B a).toNat))).mapMatrix
        (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gridL T Q cl a'.1 a.1) =
        (algebraMap ℂ Fq).mapMatrix
          (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l =>
            T.gAt Q cl (∑ a, (E a - B a).toNat) a'.1 a.1) := by
      ext a' a
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, evL_gridL]
    rw [e2, ← RingHom.map_det] at h1
    have h3 := (algebraMap ℂ Fq).injective (h1.trans (map_zero _).symm)
    rw [gAt_eq_gMat T Q cl l e B E hdig hU hj,
      det_G_eq_zero_iff e (isPrimitiveRoot_zeta Q) hQ B E hBE hord hwrap hRQ] at h3
    exact lt_irrefl _ h3

end Grid

theorem lo_prod3 (d : Fin 3 → Lp) (hd : ∀ l, d l ≠ 0) (h0 : ∀ l, QC.lo (d l) = 0) : QC.lo (∏ l, d l) = 0 := by
  rw [Fin.prod_univ_three, lo_mul (mul_ne_zero (hd 0) (hd 1)) (hd 2), lo_mul (hd 0) (hd 1), h0, h0, h0]; rfl

theorem hi_prod3 (d : Fin 3 → Lp) (hd : ∀ l, d l ≠ 0) (h0 : ∀ l, QC.hi (d l) = 0) : QC.hi (∏ l, d l) = 0 := by
  rw [Fin.prod_univ_three, hi_mul (mul_ne_zero (hd 0) (hd 1)) (hd 2), hi_mul (hd 0) (hd 1), h0, h0, h0]; rfl

/-! ## the grid at a matched minimum -/

/-- **`PInt.GridData`** -/
theorem gridData : GridData := by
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
  obtain ⟨Bz, hBz⟩ : ∃ Bz : Idx m₁ m₂ m₃ → ℤ, Bz = fun a => if clA (listOf a) = true then zb a else zb a + 1 :=
    ⟨_, rfl⟩
  obtain ⟨Ez, hEz⟩ : ∃ Ez : Idx m₁ m₂ m₃ → ℤ, Ez = fun a => if clA (listOf a) = true then ze a else ze a - 1 :=
    ⟨_, rfl⟩
  have hBz1 : ∀ a, zb a ≤ Bz a ∧ Bz a ≤ zb a + 1 := by
    intro a; simp only [hBz]; split_ifs <;> omega
  have hEz1 : ∀ a, ze a - 1 ≤ Ez a ∧ Ez a ≤ ze a := by
    intro a; simp only [hEz]; split_ifs <;> omega
  have hBEz : ∀ a, Bz a ≤ Ez a ∧ Ez a - Bz a ≤ ze a - zb a := by
    intro a; have := hgap a; simp only [hBz, hEz]; split_ifs <;> omega
  have hdig : ∀ a, MM.T.digitsOfArc Q clA a = Finset.Icc (Bz a) (Ez a) := by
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
        · exact MM.balanced.1.symm
        · exact (MM.balanced.1.trans MM.balanced.2).symm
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
      LGrid (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gridL MM.T Q clA a'.1 a.1)
          (fun a => Bz a.1) (fun a => Ez a.1)
          (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat)) ∧
        ∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat < Q := by
    intro l
    obtain ⟨m, e, hj, hord, hwrap, -⟩ := hlist l
    exact lgrid MM.T Q clA l e (fun a => Bz a.1) (fun a => Ez a.1) (fun a => hdig a.1) hj
      (fun a => (hBEz a.1).1) hord hwrap
  have hoff : ∀ a' a : Idx m₁ m₂ m₃, listOf a' ≠ listOf a → GLm MM.T Q clA a' a = 0 :=
    fun a' a h => gridL_off MM.T Q clA h
  choose A0 d0 h01 h02 h03 h04 using fun l => (hLG l).1.frame0
  choose Ai di hi1 hi2 hi3 hi4 using fun l => (hLG l).1.frameInf
  refine ⟨Bz, Ez, hdig,
    ⟨_, _, block_frame listOf (GLm MM.T Q clA) hoff (fun a => LaurentPolynomial.T (-Bz a)) A0 d0 h01, ?_, ?_, ?_⟩,
    ⟨_, _, block_frame listOf (GLm MM.T Q clA) hoff (fun a => LaurentPolynomial.T (-Ez a)) Ai di hi1, ?_, ?_, ?_⟩,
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
        (Matrix.of fun a' a : {a // listOf a = l} => GLm MM.T Q clA a'.1 a.1).det =
          LaurentPolynomial.C (c l) * LaurentPolynomial.T (k l) *
            ∏ n ∈ Finset.range (∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat), linF m₁ m₂ m₃ Q n := by
      intro l
      rw [← piS_setS Q (R := ∑ a : ListIdx m₁ m₂ m₃ l, (Ez a.1 - Bz a.1).toNat) (hLG l).2.le]
      exact hdet l
    obtain ⟨A, π, e, hA, hπ⟩ := simple_glue listOf (GLm MM.T Q clA) hoff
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

#print axioms Circle.S45.PInt.gridData
