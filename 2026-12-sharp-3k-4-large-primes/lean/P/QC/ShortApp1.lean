import P.QC.Recur
import P.QC.ShortCore3

/-!
# QC/ShortApp1 — the recurrence matrix of one list as a polynomial matrix (Q22)

Setting of `QC/Recur`. `Mtp(T) = C_B − c T C_E` (`compan`: companion matrices of `𝓑`, `𝓔`), its determinant
`(−1)^{m−1}(1 − cT)^{m−1}(c 𝓔(0) T − 𝓑(0))` (`det_Mtp`), the companion matrices have finite order when the roots
are `q₀`-th roots of unity (`compan_pow`), and `h(q^s) ≠ 0` for `R ≤ s < Q` (`hv_ne_zero`).
-/

open Polynomial Finset Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

/-- determinant of a shift matrix with one full row -/
theorem det_shift {R : Type*} [CommRing R] (m : ℕ) (s : R) (ℓ : Fin (m + 1) → R) :
    (Matrix.of fun j k : Fin (m + 1) => if (j : ℕ) + 1 < m + 1 then (if (k : ℕ) = j + 1 then s else 0)
      else ℓ k).det = (-1) ^ m * s ^ m * ℓ 0 := by
  set M := Matrix.of fun j k : Fin (m + 1) => if (j : ℕ) + 1 < m + 1 then (if (k : ℕ) = j + 1 then s else 0)
      else ℓ k
  have hrot : ∀ k : Fin (m + 1), ((finRotate (m + 1) k : Fin (m + 1)) : ℕ) =
      if (k : ℕ) = m then 0 else (k : ℕ) + 1 := by
    intro k
    rw [coe_finRotate]
    simp [Fin.ext_iff, Fin.val_last]
  have hlow : (M.submatrix id (finRotate (m + 1))).IsLowerTriangular := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    have := j.2
    simp only [submatrix_apply, id, M, Matrix.of_apply]
    rw [hrot j]
    split_ifs <;> first | rfl | omega | contradiction
  have h1 := det_permute' (finRotate (m + 1)) M
  rw [det_of_isLowerTriangular _ hlow, sign_finRotate, Fin.prod_univ_castSucc] at h1
  have hdiag : ∀ i : Fin m, (M.submatrix id (finRotate (m + 1))) i.castSucc i.castSucc = s := by
    intro i
    have := i.2
    simp only [submatrix_apply, id, M, Matrix.of_apply, Fin.val_castSucc, hrot]
    split_ifs <;> first | rfl | omega | contradiction
  have hlast : (M.submatrix id (finRotate (m + 1))) (Fin.last m) (Fin.last m) = ℓ 0 := by
    simp [M, finRotate_last]
  rw [Finset.prod_congr rfl fun i _ => hdiag i, hlast, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at h1
  have hsq : ((-1 : R) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have hu : ((((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) : R) = (-1) ^ m := by push_cast; rfl
  rw [hu] at h1
  linear_combination (-(-1 : R) ^ m) * h1 - M.det * hsq

/-- the companion matrix (rows `j < m−1` shift, last row `−p_k`) -/
def compan (m : ℕ) (p : ℂ[X]) : Matrix (Fin m) (Fin m) ℂ := fun j k =>
  if (j : ℕ) + 1 < m then (if (k : ℕ) = j + 1 then 1 else 0) else -p.coeff k

/-- **companion matrices of polynomials with distinct `q₀`-th roots of unity have order dividing `q₀`** -/
theorem compan_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (e : ι ≃ Fin m) (ω : ι → ℂ)
    (hω : Function.Injective ω) {q₀ : ℕ} (hq₀ : ∀ a, ω a ^ q₀ = 1) :
    compan m (∏ a, (X - C (ω a))) ^ q₀ = 1 := by
  set p := ∏ a, (X - C (ω a))
  have hpm : p.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  have hpd : p.natDegree = m := by
    rw [natDegree_prod _ _ fun a _ => X_sub_C_ne_zero _]
    simp [Finset.card_univ, Fintype.card_congr e]
  set w : Fin m → ℂ := fun i => ω (e.symm i)
  set V : Matrix (Fin m) (Fin m) ℂ := (vandermonde w)ᵀ
  have hroot : ∀ i, p.eval (w i) = 0 := fun i => by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ (e.symm i)) (sub_self _)
  have heig : compan m p * V = V * diagonal w := by
    ext j i
    simp only [Matrix.mul_apply, compan, V, transpose_apply, vandermonde_apply, diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
      · simp [pow_succ]
      · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h)), zero_mul]
      · simp
    · have hjm : (j : ℕ) + 1 = m := by have := j.2; omega
      have h1 := hroot i
      rw [eval_eq_sum_range, hpd, Finset.sum_range_succ, show p.coeff m = 1 by
        rw [← hpd]; exact hpm.leadingCoeff] at h1
      rw [← pow_succ, hjm]
      have h2 := Fin.sum_univ_eq_sum_range (fun k => p.coeff k * w i ^ k) m
      simp only [neg_mul, Finset.sum_neg_distrib]
      rw [h2]
      linear_combination -h1
  have hpow : ∀ n : ℕ, compan m p ^ n * V = V * diagonal (fun i => w i ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, heig, ← mul_assoc, ih, mul_assoc, diagonal_mul_diagonal]
      congr 2
  have hV : IsUnit V.det := by
    rw [det_transpose]
    exact (det_vandermonde_ne_zero_iff.2 (hω.comp e.symm.injective)).isUnit
  have h := hpow q₀
  simp only [w, hq₀] at h
  rw [show (diagonal fun _ => (1 : ℂ)) = 1 from rfl, mul_one] at h
  calc compan m p ^ q₀ = compan m p ^ q₀ * V * V⁻¹ := by rw [mul_assoc, mul_nonsing_inv _ hV, mul_one]
    _ = 1 := by rw [h, mul_nonsing_inv _ hV]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m Q : ℕ} (e : ι ≃ Fin m) {q : ℂ}
  (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q) (B E : ι → ℤ) (hBE : ∀ a, B a ≤ E a)
  (hgap : ∀ a a', e a < e a' → E a + 1 < B a') (hwrap : ∀ a a', E a' + 1 < B a + Q)

/-- `Mt` as a polynomial matrix -/
def Mtp : Matrix (Fin m) (Fin m) ℂ[X] := fun j k =>
  if (j : ℕ) + 1 < m then (if (k : ℕ) = j + 1 then C 1 - C (cR (q := q) B E m) * X else 0)
  else C (cR (q := q) B E m) * X * C ((polE (q := q) E).coeff k) - C ((polB (q := q) B).coeff k)

theorem Mtp_eval (T : ℂ) : (Mtp (q := q) (m := m) B E).map (eval T) = Mt (q := q) (m := m) B E T := by
  ext j k
  simp only [Matrix.map_apply, Mtp, Mt]
  split_ifs <;> simp <;> ring

theorem Mtp_natDegree (j k : Fin m) : ((Mtp (q := q) (m := m) B E) j k).natDegree ≤ 1 := by
  simp only [Mtp]
  split_ifs
  · exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _))
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  · simp
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C _).le.trans (Nat.zero_le _)))
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, add_zero]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem Mtp_coeff0 : (Mtp (q := q) (m := m) B E).map (fun p => p.coeff 0) = compan m (polB (q := q) B) := by
  ext j k
  simp only [Matrix.map_apply, Mtp, compan]
  split_ifs <;> simp [coeff_one]

theorem Mtp_coeff1 : (Mtp (q := q) (m := m) B E).map (fun p => p.coeff 1) =
    (-cR (q := q) B E m) • compan m (polE (q := q) E) := by
  ext j k
  simp only [Matrix.map_apply, Mtp, compan, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp [coeff_C, coeff_one] <;> ring

/-- **the determinant of the recurrence matrix** -/
theorem det_Mtp (hm : 1 ≤ m) : (Mtp (q := q) (m := m) B E).det =
    (-1) ^ (m - 1) * (C 1 - C (cR (q := q) B E m) * X) ^ (m - 1) *
      (C (cR (q := q) B E m) * X * C ((polE (q := q) E).coeff 0) - C ((polB (q := q) B).coeff 0)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have := det_shift m' (C 1 - C (cR (q := q) B E (m' + 1)) * X)
    (fun k => C (cR (q := q) B E (m' + 1)) * X * C ((polE (q := q) E).coeff k) - C ((polB (q := q) B).coeff k))
  rw [Nat.add_sub_cancel]
  convert this using 2
  all_goals first | (ext j k; simp only [Mtp, Matrix.of_apply]) | simp

theorem prod_zpow_eq {α : Type*} (s : Finset α) {q : ℂ} (hq0 : q ≠ 0) (f : α → ℤ) :
    ∏ a ∈ s, q ^ f a = q ^ (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq0]

include hQ hBE hgap hwrap in
theorem card_digU' : (digU B E).card = (∑ a, (E a - B a).toNat) + m :=
  card_digU e hQ B E hBE (hord_of_gap e B E hgap) (hwrap_of B E hwrap)

include hQ hBE hgap hwrap in
theorem cR_eq : cR (q := q) B E m = q ^ (1 - ((∑ a, (E a - B a).toNat : ℕ) : ℤ)) := by
  rw [cR, card_digU' e hQ B E hBE hgap hwrap]; congr 1; push_cast; ring

theorem sum_E_sub_B (hBE : ∀ a, B a ≤ E a) :
    ∑ a, E a - ∑ a, B a = ((∑ a, (E a - B a).toNat : ℕ) : ℤ) := by
  rw [← Finset.sum_sub_distrib]; push_cast
  exact Finset.sum_congr rfl fun a _ => (Int.toNat_of_nonneg (by have := hBE a; omega)).symm

theorem polB_coeff0 : (polB (q := q) B).coeff 0 = (-1) ^ Fintype.card ι * ∏ a, q ^ B a := by
  rw [coeff_zero_eq_eval_zero, polB, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  rw [Finset.prod_neg, Finset.card_univ]

theorem polE_coeff0 : (polE (q := q) E).coeff 0 = (-1) ^ Fintype.card ι * ∏ a, q ^ E a := by
  rw [coeff_zero_eq_eval_zero, polE, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  rw [Finset.prod_neg, Finset.card_univ]

include hq hQ hBE hgap hwrap in
/-- **the determinant in root form**: `det Mtp = κ (T − q^{−1}) (T − q^{R−1})^{m−1}` -/
theorem det_Mtp_roots (hm : 1 ≤ m) : ∃ κ : ℂ, κ ≠ 0 ∧ (Mtp (q := q) (m := m) B E).det =
    C κ * (X - C (q ^ (-1 : ℤ))) ^ 1 *
      (X - C (q ^ (((∑ a, (E a - B a).toNat : ℕ) : ℤ) - 1))) ^ (m - 1) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  set R : ℤ := ((∑ a, (E a - B a).toNat : ℕ) : ℤ)
  set c := cR (q := q) B E m
  have hc : c = q ^ (1 - R) := cR_eq e hQ B E hBE hgap hwrap
  have hc0 : c ≠ 0 := by rw [hc]; exact zpow_ne_zero _ hq0
  set e0 := (polE (q := q) E).coeff 0
  set b0 := (polB (q := q) B).coeff 0
  have he0 : e0 ≠ 0 := by
    simp only [e0, polE_coeff0]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ hq0)
  have hratio : b0 = c * e0 * q ^ (-1 : ℤ) := by
    simp only [b0, e0, polB_coeff0, polE_coeff0, prod_zpow_eq _ hq0, hc]
    have hs : ∑ a, E a - ∑ a, B a = R := sum_E_sub_B B E hBE
    rw [show ∑ a, B a = ∑ a, E a - R from by rw [← hs]; ring]
    rw [show q ^ (∑ a, E a - R) = q ^ (1 - R) * q ^ (∑ a, E a) * q ^ (-1 : ℤ) from by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring]
    ring
  have hcinv : c⁻¹ = q ^ (R - 1) := by rw [hc, ← _root_.zpow_neg]; congr 1; ring
  refine ⟨(-1) ^ (m - 1) * (-c) ^ (m - 1) * (c * e0), ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (neg_ne_zero.2 hc0)))
      (mul_ne_zero hc0 he0)
  rw [det_Mtp B E hm, ← hcinv]
  have h1 : (C 1 - C c * X : ℂ[X]) = C (-c) * (X - C c⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hc0]; simp; ring
  have h2 : (C c * X * C e0 - C b0 : ℂ[X]) = C (c * e0) * (X - C (q ^ (-1 : ℤ))) := by
    rw [hratio, mul_sub, ← C_mul]; simp only [C_mul]; ring
  rw [h1, h2, mul_pow]
  simp only [C_mul, C_pow, C_neg, C_1]
  ring

include hq hQ hBE hgap hwrap in
/-- **`h(q^s) ≠ 0` for `R ≤ s < Q`** (`lem:w3-grid`(c)) -/
theorem hv_ne_zero (hm : 1 ≤ m) {s : ℕ} (hs1 : ∑ a, (E a - B a).toNat ≤ s) (hs2 : s < Q) :
    hv (q := q) (m := m) B E (q ^ (s : ℤ)) ≠ 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  set R := ∑ a, (E a - B a).toNat
  have hcard := card_digU' e hQ B E hBE hgap hwrap
  obtain ⟨κ, hκ, hdetR⟩ := det_Mtp_roots e hq hQ B E hBE hgap hwrap hm
  have hnd : ∀ x : ℤ, 0 < x → x < Q → q ^ x ≠ 1 := by
    intro x h1 h2 h
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt h1.le h2 ((hq.zpow_eq_one_iff_dvd x).1 h)
    omega
  revert hs2
  induction s, hs1 using Nat.le_induction with
  | base =>
    intro hs2 h0
    have := congrFun h0 ⟨m - 1, by omega⟩
    simp only [hv, Hval, Pi.zero_apply] at this
    have hlag := Lagrange.coeff_eq_sum (injOn_pow hq hQ B E (hwrap_of B E hwrap)) (P := (X : ℂ[X]) ^ (R + m - 1))
      (by rw [degree_X_pow, hcard]; exact_mod_cast (show R + m - 1 < R + m by omega))
    rw [coeff_X_pow, hcard, if_pos rfl] at hlag
    have h10 : (1 : ℂ) = 0 := by
      rw [hlag, ← this]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [eval_pow, eval_X, dPr]
      congr 1
      rw [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ hq0]
      congr 1
      have e1 : ((R + m - 1 : ℕ) : ℤ) = (R : ℤ) + m - 1 := by omega
      have e2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [e1, e2]; ring
    exact one_ne_zero h10
  | succ s hs ih =>
    intro hs2 h0
    apply ih (by omega)
    have hT : q ^ (s : ℤ) ≠ 0 := zpow_ne_zero _ hq0
    have hrec := Mt_mulVec_hv e hq hQ B E hBE hgap hwrap hT hm
    rw [show q * q ^ (s : ℤ) = q ^ ((s + 1 : ℕ) : ℤ) by push_cast; rw [zpow_add_one₀ hq0, mul_comm], h0,
      smul_zero] at hrec
    by_contra hne
    have hdet : (Mt (q := q) (m := m) B E (q ^ (s : ℤ))).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hrec⟩
    rw [← Mtp_eval, ← coe_evalRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetR,
      coe_evalRingHom] at hdet
    simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X, pow_one] at hdet
    rcases mul_eq_zero.1 hdet with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hκ h
      · apply hnd ((s : ℤ) + 1) (by omega) (by omega)
        rw [zpow_add_one₀ hq0, sub_eq_zero.1 h, ← zpow_add_one₀ hq0]; simp
    · have hs' : (∑ a, (E a - B a).toNat) ≤ s := hs
      have h' : q ^ (s : ℤ) = q ^ (((∑ a, (E a - B a).toNat : ℕ) : ℤ) - 1) :=
        sub_eq_zero.1 (eq_zero_of_pow_eq_zero h)
      apply hnd ((s : ℤ) - ((∑ a, (E a - B a).toNat : ℕ) : ℤ) + 1) (by omega) (by omega)
      rw [show ((s : ℤ) - ((∑ a, (E a - B a).toNat : ℕ) : ℤ) + 1) =
        (s : ℤ) - (((∑ a, (E a - B a).toNat : ℕ) : ℤ) - 1) by ring, zpow_sub₀ hq0, h',
        div_self (zpow_ne_zero _ hq0)]

end Circle.QC
