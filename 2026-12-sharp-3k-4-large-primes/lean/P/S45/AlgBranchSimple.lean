import P.S45.AlgBranchLoc

/-!
# S45/AlgBranchSimple — `(T − u)(Gᵀ)⁻¹` is regular at every `u ≠ 0` in the parameter frame

Blocks of `Gᵀ` per list (`Xl`), invertible; `(Gᵀ)⁻¹` is block diagonal with blocks `Xl⁻¹`. `Xl = diag(T^{first}) · P0(T)` with a
polynomial matrix `P0`; `det P0` has degree `≤ R` and the `R` distinct zeros `ζ^s`, `s < R` (Lemma `w2-inputs`(a)), so all its
zeros are simple, and `(T − u)/det Xl` is regular at `u`.
-/

open MvPolynomial Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)
open scoped LaurentPolynomial

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "D" => Idx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

section T

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

/-- the block of list `l` -/
def Xl (l : Fin 3) : Matrix {a : D // listOf a = l} {a : D // listOf a = l} (KT m₁ m₂ m₃) :=
  (T.Gmat Q clO).transpose.submatrix Subtype.val Subtype.val

theorem Gt_cross {a b : D} (h : listOf a ≠ listOf b) : (T.Gmat Q clO).transpose a b = 0 := by
  rw [transpose_apply, Trio.Gmat, if_neg (Ne.symm h)]

include hne

theorem Xl_isUnit (l : Fin 3) : IsUnit (Xl T Q l).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
  set v' : D → KT m₁ m₂ m₃ := fun a => if h : listOf a = l then v ⟨a, h⟩ else 0
  have hG : (T.Gmat Q clO).transpose *ᵥ v' = 0 := by
    funext a
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun b : D => listOf b = l)]
    have h2 : ∑ b : {b : D // ¬ listOf b = l}, (T.Gmat Q clO).transpose a b.1 * v' b.1 = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [v', dif_neg b.2]
    rw [h2, add_zero]
    have h3 : ∀ b : {b : D // listOf b = l}, v' b.1 = v b := fun b => by simp [v', dif_pos b.2]
    simp only [h3]
    by_cases ha : listOf a = l
    · have := congrFun hv ⟨a, ha⟩
      simp only [mulVec, dotProduct, Xl, submatrix_apply, Pi.zero_apply] at this
      exact this
    · exact Finset.sum_eq_zero fun b _ => by rw [Gt_cross T Q (by rw [b.2]; exact ha), zero_mul]
  have hu : IsUnit (T.Gmat Q clO).transpose.det := isUnit_iff_ne_zero.2 (det_ne T Q hne)
  have hv'0 : v' = 0 := by
    have := congrArg (fun w => ((T.Gmat Q clO).transpose)⁻¹ *ᵥ w) hG
    simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this
  apply hv0
  funext i
  have := congrFun hv'0 i.1
  simp only [v', dif_pos i.2, Pi.zero_apply] at this
  exact this

/-- **`(Gᵀ)⁻¹` is block diagonal** -/
theorem Gt_inv (a b : D) : ((T.Gmat Q clO).transpose)⁻¹ a b =
    if h : listOf a = listOf b then (Xl T Q (listOf b))⁻¹ ⟨a, h⟩ ⟨b, rfl⟩ else 0 := by
  classical
  set Mi : Matrix D D (KT m₁ m₂ m₃) := fun a b =>
    if h : listOf a = listOf b then (Xl T Q (listOf b))⁻¹ ⟨a, h⟩ ⟨b, rfl⟩ else 0
  suffices hM : (T.Gmat Q clO).transpose * Mi = 1 by
    rw [inv_eq_right_inv hM]
  ext a c
  rw [Matrix.mul_apply]
  have hX := mul_nonsing_inv (Xl T Q (listOf c)) (Xl_isUnit T Q hne (listOf c))
  have e : ∀ b, (T.Gmat Q clO).transpose a b * Mi b c =
      if h : listOf b = listOf c then (T.Gmat Q clO).transpose a b * (Xl T Q (listOf c))⁻¹ ⟨b, h⟩ ⟨c, rfl⟩ else 0 :=
    fun b => by simp only [Mi]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun b _ => e b, ← Fintype.sum_subtype_add_sum_subtype (fun b : D => listOf b = listOf c)]
  have h2 : ∑ b : {b : D // ¬ listOf b = listOf c}, (if h : listOf b.1 = listOf c then
      (T.Gmat Q clO).transpose a b.1 * (Xl T Q (listOf c))⁻¹ ⟨b.1, h⟩ ⟨c, rfl⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [dif_neg b.2]
  rw [h2, add_zero]
  have h3 : ∀ b : {b : D // listOf b = listOf c}, (if h : listOf b.1 = listOf c then
      (T.Gmat Q clO).transpose a b.1 * (Xl T Q (listOf c))⁻¹ ⟨b.1, h⟩ ⟨c, rfl⟩ else 0) =
      (T.Gmat Q clO).transpose a b.1 * (Xl T Q (listOf c))⁻¹ b ⟨c, rfl⟩ := fun b => by rw [dif_pos b.2]
  simp only [h3]
  by_cases ha : listOf a = listOf c
  · have := congrFun (congrFun hX ⟨a, ha⟩) ⟨c, rfl⟩
    rw [Matrix.mul_apply] at this
    have this' : ∑ j : {b : D // listOf b = listOf c}, (T.Gmat Q clO).transpose a j.1 *
        (Xl T Q (listOf c))⁻¹ j ⟨c, rfl⟩ =
          (1 : Matrix {b : D // listOf b = listOf c} {b : D // listOf b = listOf c} (KT m₁ m₂ m₃)) ⟨a, ha⟩ ⟨c, rfl⟩ := this
    rw [this', Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.mk.injEq]
  · rw [Matrix.one_apply_ne (by rintro rfl; exact ha rfl)]
    exact Finset.sum_eq_zero fun b _ => by rw [Gt_cross T Q (by rw [b.2]; exact ha), zero_mul]

/-- the polynomial block -/
def P0 (l : Fin 3) : Matrix {a : D // listOf a = l} {a : D // listOf a = l} (Polynomial ℂ) :=
  fun i i' => IK.NPoly T Q clO hne i'.1 i.1

theorem Xl_eq (l : Fin 3) : Xl T Q l =
    diagonal (fun i : {a : D // listOf a = l} => (varT : KT m₁ m₂ m₃) ^ IK.firstDigit T Q clO hne i.1) *
      (P0 T Q hne l).map (Polynomial.aeval (varT : KT m₁ m₂ m₃)).toRingHom := by
  ext i i'
  rw [Xl, submatrix_apply, transpose_apply, IK.G_factor T Q clO hne, mul_diagonal, diagonal_mul, Matrix.map_apply,
    Matrix.map_apply, P0, mul_comm]

theorem det_Xl (l : Fin 3) : (Xl T Q l).det = (∏ i : {a : D // listOf a = l},
    (varT : KT m₁ m₂ m₃) ^ IK.firstDigit T Q clO hne i.1) * Polynomial.aeval (varT : KT m₁ m₂ m₃) (P0 T Q hne l).det := by
  rw [Xl_eq T Q hne, det_mul, det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl

/-- the degree bound of a row -/
theorem natDegree_P0 (l : Fin 3) (i i' : {a : D // listOf a = l}) :
    (P0 T Q hne l i i').natDegree ≤ (Orb.lastDigit T Q clO hne i.1 - IK.firstDigit T Q clO hne i.1).toNat := by
  rw [P0, IK.NPoly]
  split_ifs
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Orb.digitsOfArc_eq T Q clO hne, Finset.mem_Icc] at hu
    omega
  · simp

theorem natDegree_det_P0 (l : Fin 3) : (P0 T Q hne l).det.natDegree ≤ ∑ i : {a : D // listOf a = l},
    (Orb.lastDigit T Q clO hne i.1 - IK.firstDigit T Q clO hne i.1).toNat := by
  rw [det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [show ((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp,
    Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => natDegree_P0 T Q hne l (σ i) i).trans
    (le_of_eq (Equiv.sum_comp σ (fun i : {a : D // listOf a = l} =>
      (Orb.lastDigit T Q clO hne i.1 - IK.firstDigit T Q clO hne i.1).toNat))))

/-- `gAt` through `NPoly` -/
theorem gAt_eq (s : ℕ) (a' a : D) : T.gAt Q clO s a' a =
    (zeta Q ^ (s : ℤ)) ^ IK.firstDigit T Q clO hne a * (IK.NPoly T Q clO hne a' a).eval (zeta Q ^ (s : ℤ)) := by
  have hz : zeta Q ^ (s : ℤ) ≠ 0 := zpow_ne_zero _ (zeta_ne_zero' Q)
  rw [Trio.gAt, IK.NPoly]
  split_ifs
  · rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h1 : IK.firstDigit T Q clO hne a ≤ u := IK.firstDigit_le T Q clO hne hu
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega), mul_left_comm, ← zpow_add₀ hz, add_sub_cancel]
    ring
  · simp

/-- the list sums of the columns vanish at `T_s` -/
theorem sum_gAt (l : Fin 3) (s : ℕ) (h : lsum l (T.xAt Q clO s) = 0) (a' : D) :
    ∑ a ∈ Finset.univ.filter (fun a : D => listOf a = l), T.gAt Q clO s a' a = 0 := by
  classical
  have h1 := congrArg (fun p : Rp => p.coeff (Finsupp.single a' 1)) h
  simp only [lsum, Trio.xAt, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] at h1
  simpa using h1

theorem det_P0_eval (l : Fin 3) (i0 : {a : D // listOf a = l}) (s : ℕ) (hs : lsum l (T.xAt Q clO s) = 0) :
    (P0 T Q hne l).det.eval (zeta Q ^ (s : ℤ)) = 0 := by
  classical
  set z := zeta Q ^ (s : ℤ)
  have hz : z ≠ 0 := zpow_ne_zero _ (zeta_ne_zero' Q)
  have h1 : ((P0 T Q hne l).map (Polynomial.evalRingHom z)).det = 0 := by
    refine exists_vecMul_eq_zero_iff.1 ⟨fun i => z ^ IK.firstDigit T Q clO hne i.1, fun h => ?_, ?_⟩
    · exact zpow_ne_zero _ hz (congrFun h i0)
    · funext i'
      simp only [vecMul, dotProduct, Matrix.map_apply, Polynomial.coe_evalRingHom, P0, Pi.zero_apply]
      have h2 := sum_gAt T Q hne l s hs i'.1
      rw [Finset.sum_subtype _ (p := fun a : D => listOf a = l) (fun a => by simp)] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => (gAt_eq T Q hne s i'.1 i.1).symm
  rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h1

omit hne in
/-- the zeros of a polynomial with `R` known distinct zeros and degree `≤ R` are simple -/
theorem rootMult_le_one {p : Polynomial ℂ} (hp : p ≠ 0) {R : ℕ} (hdeg : p.natDegree ≤ R) (w : ℕ → ℂ)
    (hw : ∀ s < R, ∀ s' < R, w s = w s' → s = s') (hroot : ∀ s < R, p.eval (w s) = 0) (c : ℂ) :
    p.rootMultiplicity c ≤ 1 := by
  classical
  set S := (Finset.range R).image w
  have hS : S.card = R := by
    rw [Finset.card_image_of_injOn (fun s hs s' hs' h => hw s (Finset.mem_range.1 hs) s' (Finset.mem_range.1 hs') h),
      Finset.card_range]
  have hle : S.val ≤ p.roots := (Multiset.le_iff_subset S.nodup).2 fun x hx => by
    have hx' : x ∈ S := hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx'
    exact (Polynomial.mem_roots hp).2 (hroot s (Finset.mem_range.1 hs))
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (by
    rw [Finset.card_val, hS]; exact (Polynomial.card_roots' p).trans hdeg)
  rw [← Polynomial.count_roots, ← heq]
  exact (Multiset.nodup_iff_count_le_one.1 S.nodup) c

omit hne in
theorem card_list (l : Fin 3) : (Finset.univ.filter fun a : D => listOf a = l).card =
    Fintype.card {a : D // listOf a = l} := (Fintype.card_subtype _).symm

omit hne in
theorem jIndex_lt (a' : D) : jIndex a' < Fintype.card {a : D // listOf a = listOf a'} := by
  rw [← card_list, Finset.card_eq_sum_ones]
  obtain ⟨h0, h1, h2⟩ := IK.sum_filter_list (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (M := ℕ) (fun _ => 1)
  rcases a' with i | i | i
  · rw [show listOf (Sum.inl i : D) = 0 from rfl, h0]; simp [jIndex]
  · rw [show listOf (Sum.inr (Sum.inl i) : D) = 1 from rfl, h1]; simp [jIndex]
  · rw [show listOf (Sum.inr (Sum.inr i) : D) = 2 from rfl, h2]; simp [jIndex]

/-- `R` for list `l` -/
def Rl (l : Fin 3) : ℕ := ∑ i : {a : D // listOf a = l},
  (Orb.lastDigit T Q clO hne i.1 - IK.firstDigit T Q clO hne i.1).toNat

theorem card_digitsOfList (l : Fin 3) :
    (T.digitsOfList Q clO l).card = Rl T Q hne l + Fintype.card {a : D // listOf a = l} := by
  rw [Trio.digitsOfList, Finset.card_biUnion (IK.digits_disjoint T Q clO l),
    Finset.sum_subtype _ (p := fun a : D => listOf a = l) (fun a => by simp), Rl, Fintype.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Orb.digitsOfArc_eq T Q clO hne, Int.card_Icc]
  have := Orb.first_le_last T Q clO hne i.1
  omega

theorem lsum_zero_of_lt (l : Fin 3) {s : ℕ} (hs : s < Rl T Q hne l) : lsum l (T.xAt Q clO s) = 0 := by
  apply IK.lsum_xAt_eq_zero
  intro a' ha'
  have h1 := jIndex_lt a'
  rw [ha'] at h1
  rw [card_digitsOfList T Q hne]
  omega

theorem card_digitsOfList_le (l : Fin 3) : (T.digitsOfList Q clO l).card ≤ Q := by
  have hQ : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h1 : Set.InjOn (fun u : ℤ => (u % Q).toNat) (T.digitsOfList Q clO l) := fun u hu u' hu' h => by
    apply IK.zeta_injOn T Q clO l hu hu'
    have e : ∀ v : ℤ, zeta Q ^ v = zeta Q ^ (v % Q) := fun v => by
      conv_lhs => rw [← Int.emod_add_mul_ediv v Q]
      rw [zpow_add₀ (zeta_ne_zero' Q), _root_.zpow_mul, zpow_natCast, zeta_pow_self, _root_.one_zpow, mul_one]
    simp only at h ⊢
    rw [e u, e u', ← Int.toNat_of_nonneg (Int.emod_nonneg u hQ.ne'), ← Int.toNat_of_nonneg (Int.emod_nonneg u' hQ.ne'), h]
  calc (T.digitsOfList Q clO l).card = ((T.digitsOfList Q clO l).image fun u : ℤ => (u % Q).toNat).card :=
        (Finset.card_image_of_injOn h1).symm
    _ ≤ (Finset.range Q).card := Finset.card_le_card fun x hx => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_range]
        have := Int.emod_lt_of_pos u hQ
        have := Int.emod_nonneg u hQ.ne'
        omega
    _ = Q := Finset.card_range Q

/-- **every zero of `det P0` is simple** -/
theorem rootMult_det_P0 (l : Fin 3) (c : ℂ) : (P0 T Q hne l).det.rootMultiplicity c ≤ 1 := by
  by_cases hl : Nonempty {a : D // listOf a = l}
  · obtain ⟨i0⟩ := hl
    have hp : (P0 T Q hne l).det ≠ 0 := fun h0 => by
      have := (Xl_isUnit T Q hne l).ne_zero
      rw [det_Xl T Q hne, h0, map_zero, mul_zero] at this
      exact this rfl
    have hR : Rl T Q hne l < Q := by
      have h1 := card_digitsOfList_le T Q hne l
      rw [card_digitsOfList T Q hne] at h1
      have h2 : 0 < Fintype.card {a : D // listOf a = l} := Fintype.card_pos_iff.2 ⟨i0⟩
      omega
    have hprim : IsPrimitiveRoot (zeta Q) Q := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
    refine rootMult_le_one hp (natDegree_det_P0 T Q hne l) (fun s => zeta Q ^ (s : ℤ)) (fun s hs s' hs' h => ?_)
      (fun s hs => det_P0_eval T Q hne l i0 s (lsum_zero_of_lt T Q hne l hs)) c
    simp only [zpow_natCast] at h
    exact hprim.pow_inj (hs.trans hR) (hs'.trans hR) h
  · have : IsEmpty {a : D // listOf a = l} := not_nonempty_iff.1 hl
    rw [det_isEmpty, Polynomial.rootMultiplicity_eq_zero (by simp)]
    exact zero_le_one

end T

end S3.O15.AlgB
