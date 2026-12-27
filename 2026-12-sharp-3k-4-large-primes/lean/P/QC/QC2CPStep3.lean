import P.QC.QC2CPStep3B

/-!
# QC/QC2CPStep3 — step 3 of `lem:w3-cp` (w3-orbit.tex l.240–243): `cpStep3 : CPStep3`

`T ↦ qT` leaves `z = T^Q` unchanged and `(1 − cT) G(qT) = (M(0) − c T M(∞)) G(T)` (`gLam_rec`, from the recurrence
on each arc, `QC2CPStep3A`), with `M(0)`, `M(∞)` the block companion matrices `blockM` at the starts and ends and
`c = ζ^{1 − Q/4}`. Both are invertible (of finite order, `blockM_pow`). The limits `T → 0`, `T → ∞` are
`core0`, `coreInf` (`QC2CPStep3B`).
-/

open Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP

open Circle.QC

variable {m₁ m₂ m₃ : ℕ}

local notation "ι" => Idx m₁ m₂ m₃
local notation "Λ" => LaurentPolynomial ℂ
local notation "LC" => LaurentPolynomial.C
local notation "LT" => LaurentPolynomial.T

/-! ## block diagonal matrices -/

/-- the block diagonal matrix with blocks `blk l` on the lists -/
def bdM (blk : ∀ l : Fin 3, Matrix (ListIdx m₁ m₂ m₃ l) (ListIdx m₁ m₂ m₃ l) ℂ) : Matrix ι ι ℂ :=
  fun a' a => if h : listOf a' = listOf a then blk (listOf a) ⟨a', h⟩ ⟨a, rfl⟩ else 0

theorem bdM_apply (blk : ∀ l : Fin 3, Matrix (ListIdx m₁ m₂ m₃ l) (ListIdx m₁ m₂ m₃ l) ℂ) (l : Fin 3)
    (x y : ListIdx m₁ m₂ m₃ l) : bdM blk x.1 y.1 = blk l x y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  subst hy
  simp only [bdM, hx, dif_pos]

theorem bdM_ne (blk : ∀ l : Fin 3, Matrix (ListIdx m₁ m₂ m₃ l) (ListIdx m₁ m₂ m₃ l) ℂ) (a' a : ι)
    (h : listOf a' ≠ listOf a) : bdM blk a' a = 0 := dif_neg h

theorem blockM_eq (pt : ι → ℝ) : blockM pt = bdM (fun l => compQ l pt) := rfl

theorem sum_list {β : Type*} [AddCommMonoid β] (l : Fin 3) (f : ι → β) (hf : ∀ a, listOf a ≠ l → f a = 0) :
    ∑ a, f a = ∑ a : ListIdx m₁ m₂ m₃ l, f a.1 := by
  classical
  rw [← sum_filter_list, Finset.sum_filter_of_ne]
  intro a _ ha
  by_contra h
  exact ha (hf a h)

theorem bdM_mul (X Y : ∀ l : Fin 3, Matrix (ListIdx m₁ m₂ m₃ l) (ListIdx m₁ m₂ m₃ l) ℂ) :
    bdM X * bdM Y = bdM (fun l => X l * Y l) := by
  classical
  ext a' a
  rw [Matrix.mul_apply]
  by_cases h : listOf a' = listOf a
  · have key : ∀ (l : Fin 3) (x y : ListIdx m₁ m₂ m₃ l),
        ∑ a'', bdM X x.1 a'' * bdM Y a'' y.1 = bdM (fun l => X l * Y l) x.1 y.1 := by
      intro l x y
      rw [bdM_apply, Matrix.mul_apply, sum_list l]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [bdM_apply, bdM_apply]
      · intro a'' ha
        rw [bdM_ne Y a'' y.1 (by rw [y.2]; exact ha), mul_zero]
    exact key (listOf a) ⟨a', h⟩ ⟨a, rfl⟩
  · rw [bdM_ne _ _ _ h]
    refine Finset.sum_eq_zero fun a'' _ => ?_
    by_cases h2 : listOf a' = listOf a''
    · rw [bdM_ne Y a'' a (h2 ▸ h), mul_zero]
    · rw [bdM_ne X _ _ h2, zero_mul]

theorem bdM_one : bdM (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (fun _ => 1) = 1 := by
  classical
  ext a' a
  by_cases h : listOf a' = listOf a
  · have key : ∀ (l : Fin 3) (x y : ListIdx m₁ m₂ m₃ l),
        bdM (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (fun _ => 1) x.1 y.1 = (1 : Matrix ι ι ℂ) x.1 y.1 := by
      intro l x y
      rw [bdM_apply, Matrix.one_apply, Matrix.one_apply]
      simp only [Subtype.ext_iff]
    exact key (listOf a) ⟨a', h⟩ ⟨a, rfl⟩
  · rw [bdM_ne _ _ _ h, Matrix.one_apply_ne]
    rintro rfl
    exact h rfl

theorem bdM_pow (X : ∀ l : Fin 3, Matrix (ListIdx m₁ m₂ m₃ l) (ListIdx m₁ m₂ m₃ l) ℂ) (n : ℕ) :
    bdM X ^ n = bdM (fun l => X l ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact bdM_one.symm
  | succ n ih => simp only [pow_succ]; rw [ih, bdM_mul]

theorem blockM_pow (pt : ι → ℝ) (n : ℕ) (h : ∀ l, compQ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l pt ^ n = 1) :
    blockM pt ^ n = 1 := by
  rw [blockM_eq, bdM_pow]
  simp only [h]
  exact bdM_one

theorem compQ_pow (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (l : Fin 3) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (F : ListIdx m₁ m₂ m₃ l → ℤ) (pt : ι → ℝ)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) (hF : ∀ a, (F a : ℝ) = Q * pt a.1)
    (hinj : Function.Injective fun a => zeta Q ^ F a) (q₀ : ℕ) (hq₀ : ∀ a, (zeta Q ^ F a) ^ q₀ = 1) :
    compQ l pt ^ q₀ = 1 := by
  classical
  rw [← compan_eq_compQ QM Q l e F pt hj hF]
  have h : compan m (polB (q := zeta Q) F) ^ q₀ = 1 := compan_pow e (fun a => zeta Q ^ F a) hinj hq₀
  have hsub : ∀ n : ℕ, ((compan m (polB (q := zeta Q) F)).submatrix e e) ^ n =
      (compan m (polB (q := zeta Q) F) ^ n).submatrix e e := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
    | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]
  rw [hsub, h, Matrix.submatrix_one_equiv]

theorem blockM_pow_grid (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (q₀ : ℕ)
    (hgrid : ∀ l, ListGrid2 QM Q q₀ l) :
    blockM QM.T.startOf ^ q₀ = 1 ∧ blockM QM.T.endOf ^ q₀ = 1 := by
  have hq := isPrimitiveRoot_zeta Q
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hpow : ∀ z : ℤ, (Q : ℤ) ∣ z * q₀ → (zeta Q ^ z) ^ q₀ = 1 := by
    intro z hz
    rw [← zpow_natCast, ← zpow_mul]
    exact (hq.zpow_eq_one_iff_dvd _).2 hz
  constructor
  · refine blockM_pow _ _ fun l => ?_
    obtain ⟨m, e, B, E, hBE, hgap, hwrap, hdig, hU, hj, hR, hBs, hEs, hBd, hEd, h4⟩ := hgrid l
    refine compQ_pow QM Q l e B _ hj hBs ?_ q₀ (fun a => hpow _ (hBd a))
    intro a a' h
    refine B_injective e B E hBE hgap (injOn_pow hq hQ B E (hwrap_of B E hwrap) ?_ ?_ h)
    · exact (mem_digU B E).2 ⟨a, le_rfl, hBE a⟩
    · exact (mem_digU B E).2 ⟨a', le_rfl, hBE a'⟩
  · refine blockM_pow _ _ fun l => ?_
    obtain ⟨m, e, B, E, hBE, hgap, hwrap, hdig, hU, hj, hR, hBs, hEs, hBd, hEd, h4⟩ := hgrid l
    refine compQ_pow QM Q l e E _ hj hEs ?_ q₀ (fun a => hpow _ (hEd a))
    intro a a' h
    refine E_injective e B E hBE hgap (injOn_pow hq hQ B E (hwrap_of B E hwrap) ?_ ?_ h)
    · exact (mem_digU B E).2 ⟨a, hBE a, le_rfl⟩
    · exact (mem_digU B E).2 ⟨a', hBE a', le_rfl⟩

/-! ## the recurrence of `G` -/

/-- the constant of the recurrence, `c = ζ^{1 − Q/4}` -/
def cQ (Q : ℕ) [NeZero Q] : ℂ := zeta Q ^ (1 - ((Q / 4 : ℕ) : ℤ))

theorem gLam_eq_arcL (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (l : Fin 3) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ)
    (hdig : ∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a))
    (hU : QM.T.digitsOfList Q (fun _ => true) l = digU B E)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) (x y : ListIdx m₁ m₂ m₃ l) :
    gLam QM.T Q x.1 y.1 = arcL (q := zeta Q) B E ((e x : ℕ) : ℤ) y := by
  rw [gLam, if_pos (x.2.trans y.2.symm), hdig, hj, y.2, arcL]
  simp only [Trio.Dprime, hU, dPr]

theorem gLam_rec_list (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (q₀ : ℕ)
    (hgrid : ∀ l, ListGrid2 QM Q q₀ l) (l : Fin 3) (x y : ListIdx m₁ m₂ m₃ l) :
    (1 - LC (cQ Q) * LT 1) * tauZ Q (gLam QM.T Q x.1 y.1) =
      ∑ a'', (LC (blockM QM.T.startOf x.1 a'') - LC (cQ Q) * LC (blockM QM.T.endOf x.1 a'') * LT 1) *
        gLam QM.T Q a'' y.1 := by
  classical
  have hq := isPrimitiveRoot_zeta Q
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  obtain ⟨m, e, B, E, hBE, hgap, hwrap, hdig, hU, hj, hR, hBs, hEs, hBd, hEd, h4⟩ := hgrid l
  have hc : cR (q := zeta Q) B E m = cQ Q := by
    rw [cR_eq e hQ B E hBE hgap hwrap, hR, cQ]
  have hA : ∀ z : ListIdx m₁ m₂ m₃ l, blockM QM.T.startOf x.1 z.1 = compan m (polB (q := zeta Q) B) (e x) (e z) := by
    intro z
    rw [blockM_eq, bdM_apply, ← compan_eq_compQ QM Q l e B _ hj hBs, Matrix.submatrix_apply]
  have hE : ∀ z : ListIdx m₁ m₂ m₃ l, blockM QM.T.endOf x.1 z.1 = compan m (polE (q := zeta Q) E) (e x) (e z) := by
    intro z
    rw [blockM_eq, bdM_apply, ← compan_eq_compQ QM Q l e E _ hj hEs, Matrix.submatrix_apply]
    rfl
  rw [sum_list l]
  · rw [gLam_eq_arcL QM Q l e B E hdig hU hj, tauL_arcL, ← hc, arc_rec e hq hQ B E hBE hgap hwrap (e x) y]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hA, hE, gLam_eq_arcL QM Q l e B E hdig hU hj]
  · intro a'' ha
    rw [gLam, if_neg (by rw [y.2]; exact ha), mul_zero]

/-- **`(1 − cT) G(qT) = (M(0) − c T M(∞)) G(T)`** -/
theorem gLam_rec (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (q₀ : ℕ)
    (hgrid : ∀ l, ListGrid2 QM Q q₀ l) (a' a : ι) :
    (1 - LC (cQ Q) * LT 1) * tauZ Q (gLam QM.T Q a' a) =
      ∑ a'', (LC (blockM QM.T.startOf a' a'') - LC (cQ Q) * LC (blockM QM.T.endOf a' a'') * LT 1) *
        gLam QM.T Q a'' a := by
  by_cases h : listOf a' = listOf a
  · exact gLam_rec_list QM Q q₀ hgrid (listOf a) ⟨a', h⟩ ⟨a, rfl⟩
  · rw [gLam, if_neg h, map_zero, mul_zero]
    symm
    refine Finset.sum_eq_zero fun a'' _ => ?_
    by_cases h2 : listOf a'' = listOf a
    · have h3 : listOf a' ≠ listOf a'' := fun h4 => h (h4.trans h2)
      rw [blockM_eq, blockM_eq, bdM_ne _ _ _ h3, bdM_ne _ _ _ h3, map_zero, mul_zero, zero_mul, sub_zero,
        zero_mul]
    · rw [gLam, if_neg h2, mul_zero]

/-- **step 3** -/
theorem cpStep3 : CPStep3 := by
  intro m₁ m₂ m₃ QM
  obtain ⟨q₀, hq₀, Hgrid⟩ := exists_listGrid2 QM
  refine ⟨q₀, 2 * q₀, hq₀, fun Q _ hadm hQ hG c₀ b₀ F hc₀ hrel => ?_⟩
  have hgrid := Hgrid Q hadm hQ
  have H1 := gLam_rec QM Q q₀ hgrid
  obtain ⟨hA, hE⟩ := blockM_pow_grid QM Q q₀ hgrid
  obtain ⟨n, rfl⟩ : ∃ n, q₀ = n + 1 := ⟨q₀ - 1, by omega⟩
  rw [pow_succ] at hA hE
  exact ⟨core0 QM Q hG (cQ Q) _ _ _ hA H1 c₀ b₀ F hc₀ hrel,
    coreInf QM Q hG (cQ Q) (zpow_ne_zero _ (zeta_ne_zero Q)) _ _ _ hE H1 c₀ b₀ F hc₀ hrel⟩

end Circle.QC2.CP

#print axioms Circle.QC2.CP.cpStep3
