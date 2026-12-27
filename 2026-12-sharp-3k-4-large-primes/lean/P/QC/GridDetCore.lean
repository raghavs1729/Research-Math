import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# QC/GridDetCore — the zeros of the closed-grid determinant (the algebra of Q21)

Abstract setting (source: `w2-a6.tex`, Lemma `lem:w2-inputs`(a); `w3-orbit.tex`, Lemma `lem:w3-grid`(a)).
`m` runs `[B_a, E_a]` of integers (`a : ι`, `ι ≃ Fin m`), increasing (`E_a < B_{a'}` when `a` comes first)
and inside one window of length `< Q` (`E_{a'} < B_a + Q`); `U` is the set of all digits, `q` a primitive
`Q`-th root of unity, `D'(u) = ∏_{u' ∈ U, u' ≠ u} (q^u − q^{u'})`, and
`G(T)_{a',a} = Σ_{u ∈ [B_a, E_a]} q^{j(a') u} T^u / D'(u)` with `j(a') = e a'` the position.

`det_G_eq_zero_iff`: for `s < Q`, `det G(q^s) = 0 ↔ s < R`, `R = Σ_a (E_a − B_a)`.

Proof (the source's): `det G(T) = T^{Σ B_a} P(T)` with `P = det G⁰`, `G⁰_{a',a}` the column polynomial
of degree `E_a − B_a`; the coefficient of `T^R` in `P` is a Vandermonde determinant times `∏ 1/D'(E_a)`,
nonzero, so `deg P = R`. For `n < R`, `G(q^n) 𝟙 = 0` (the leading coefficient of the Lagrange interpolation
of `Z^{j+n}` at the `R + m` digit points vanishes: `Lagrange.coeff_eq_sum`), so `P` has the `R` distinct
roots `q^n`, `n < R`, and no other.

(The source indexes the rows by `j − 1`, `0 ≤ j < m`; with the row exponent `j` used here, as in the
`Trio.gAt`, the zeros are `q^0, …, q^{R−1}` instead of `q^1, …, q^R`.)
-/

open Polynomial Finset Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

theorem coeff_mul_of_natDegree_le' {p r : ℂ[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hr : r.natDegree ≤ n) :
    (p * r).coeff (m + n) = p.coeff m * r.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases lt_or_gt_of_ne (show i ≠ m from fun h => hne (by simp only at hij; ext <;> simp <;> omega)) with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (show r.natDegree < j by simp only at hij; omega), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega), zero_mul]
  · intro h; simp at h

/-! ### the coefficient of the top degree of a determinant -/

theorem coeff_prod_of_natDegree_le' {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (k : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ k i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, k i) = ∏ i ∈ s, (f i).coeff (k i) ∧
      (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [coeff_mul_of_natDegree_le' ha' ih2, ih1]
    · exact (natDegree_mul_le).trans (Nat.add_le_add ha' ih2)

theorem coeff_det_of_natDegree_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ[X])
    (k : n → ℕ) (h : ∀ i j, (M i j).natDegree ≤ k j) :
    M.det.coeff (∑ j, k j) = (Matrix.of fun i j => (M i j).coeff (k j)).det ∧
      M.det.natDegree ≤ ∑ j, k j := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine ⟨?_, ?_⟩
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, Polynomial.coeff_smul]
    congr 1
    exact (coeff_prod_of_natDegree_le' Finset.univ (fun i => M (σ i) i) k fun i _ => h _ _).1
  · refine (natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_)
    rw [Units.smul_def]
    exact (natDegree_smul_le _ _).trans
      (coeff_prod_of_natDegree_le' Finset.univ (fun i => M (σ i) i) k fun i _ => h _ _).2

/-! ### the abstract grid -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m Q : ℕ} (e : ι ≃ Fin m) {q : ℂ}
  (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q) (B E : ι → ℤ) (hBE : ∀ a, B a ≤ E a)
  (hord : ∀ a a', e a < e a' → E a < B a') (hwrap : ∀ a a', E a' < B a + Q)

/-- all digits -/
def digU : Finset ℤ := Finset.univ.biUnion fun a => Finset.Icc (B a) (E a)

/-- `D'(u)` -/
def dPr (u : ℤ) : ℂ := ∏ u' ∈ (digU B E).erase u, (q ^ u - q ^ u')

/-- the grid matrix at `T` -/
def gMat (T : ℂ) : Matrix ι ι ℂ := Matrix.of fun a' a =>
  ∑ u ∈ Finset.Icc (B a) (E a), q ^ (((e a' : ℕ) : ℤ) * u) * T ^ u / dPr (q := q) B E u

include hQ hBE hord hwrap in
theorem icc_disjoint {a a' : ι} (h : a ≠ a') : Disjoint (Finset.Icc (B a) (E a)) (Finset.Icc (B a') (E a')) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rw [Finset.mem_Icc] at hu hu'
  rcases lt_trichotomy (e a) (e a') with h1 | h1 | h1
  · have := hord a a' h1; omega
  · exact h (e.injective h1)
  · have := hord a' a h1; omega

include hwrap in
theorem dist_lt {u u' : ℤ} (hu : u ∈ digU B E) (hu' : u' ∈ digU B E) : u' - u < Q := by
  simp only [digU, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc] at hu hu'
  obtain ⟨a, ha1, ha2⟩ := hu
  obtain ⟨a', ha1', ha2'⟩ := hu'
  have := hwrap a a'
  omega

include hq hQ hwrap in
theorem injOn_pow : Set.InjOn (fun u : ℤ => q ^ u) (digU B E : Set ℤ) := by
  intro u hu u' hu' h
  have hQ0 : (Q : ℤ) ∣ u - u' := by
    have h1 : q ^ (u - u') = 1 := by
      simp only at h
      rw [zpow_sub₀ (hq.ne_zero (by omega)), h, div_self]
      exact zpow_ne_zero _ (hq.ne_zero (by omega))
    exact (hq.zpow_eq_one_iff_dvd _).1 h1
  have h1 := dist_lt B E hwrap hu hu'
  have h2 := dist_lt B E hwrap hu' hu
  obtain ⟨c, hc⟩ := hQ0
  have hc0 : c = 0 := by
    by_contra hc0
    rcases lt_or_gt_of_ne hc0 with hc0 | hc0
    · have : (Q : ℤ) * c ≤ -Q := by nlinarith
      omega
    · have : (Q : ℤ) ≤ Q * c := by nlinarith
      omega
  rw [hc0, mul_zero] at hc
  omega

include hQ hBE hord hwrap in
theorem card_digU : (digU B E).card = (∑ a, (E a - B a).toNat) + m := by
  rw [digU, Finset.card_biUnion (fun a _ a' _ h => icc_disjoint e hQ B E hBE hord hwrap h)]
  have : ∀ a, (Finset.Icc (B a) (E a)).card = (E a - B a).toNat + 1 := by
    intro a; rw [Int.card_Icc]; have := hBE a; omega
  simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_congr e, Fintype.card_fin]

include hq hQ hBE hord hwrap in
theorem card_digU_le : (digU B E).card ≤ Q := by
  classical
  rw [← Finset.card_image_of_injOn (injOn_pow hq hQ B E hwrap)]
  rw [← hq.card_nthRootsFinset]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
  rw [Polynomial.mem_nthRootsFinset hQ]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq.pow_eq_one, one_zpow]

include hq hQ in
theorem dPr_ne_zero (hwrap : ∀ a a', E a' < B a + Q) {u : ℤ} (hu : u ∈ digU B E) :
    dPr (q := q) B E u ≠ 0 := by
  rw [dPr, Finset.prod_ne_zero_iff]
  intro u' hu'
  rw [sub_ne_zero]
  intro h
  exact (Finset.ne_of_mem_erase hu') (injOn_pow hq hQ B E hwrap (Finset.mem_of_mem_erase hu') hu h.symm)

/-- the column polynomials: `G(T) = G⁰(T) · diag(T^{B_a})` -/
def gPol : Matrix ι ι ℂ[X] := Matrix.of fun a' a =>
  ∑ u ∈ Finset.Icc (B a) (E a), C (q ^ (((e a' : ℕ) : ℤ) * u) / dPr (q := q) B E u) * X ^ (u - B a).toNat

include hBE in
theorem gMat_eq (T : ℂ) (hT : T ≠ 0) :
    gMat (q := q) e B E T = (gPol (q := q) e B E).map (eval T) * Matrix.diagonal fun a => T ^ B a := by
  ext a' a
  simp only [gMat, gPol, Matrix.of_apply, Matrix.mul_diagonal, Matrix.map_apply, eval_finsetSum,
    eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_Icc] at hu
  have h1 : T ^ u = T ^ ((u - B a).toNat : ℤ) * T ^ B a := by
    rw [← zpow_add₀ hT]; congr 1; omega
  rw [h1, zpow_natCast]
  ring

include hBE in
theorem det_gMat (T : ℂ) (hT : T ≠ 0) :
    (gMat (q := q) e B E T).det = eval T (gPol (q := q) e B E).det * ∏ a, T ^ B a := by
  rw [gMat_eq (q := q) e B E hBE T hT, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  rw [← coe_evalRingHom, RingHom.map_det]
  rfl

include hBE in
theorem gPol_natDegree (a' a : ι) : (gPol (q := q) e B E a' a).natDegree ≤ (E a - B a).toNat := by
  simp only [gPol, Matrix.of_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
  rw [Finset.mem_Icc] at hu
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

include hBE in
theorem gPol_coeff (a' a : ι) :
    (gPol (q := q) e B E a' a).coeff (E a - B a).toNat =
      q ^ (((e a' : ℕ) : ℤ) * E a) / dPr (q := q) B E (E a) := by
  simp only [gPol, Matrix.of_apply, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single (E a)]
  · simp
  · intro u hu hne
    rw [Finset.mem_Icc] at hu
    rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_Icc.2 ⟨hBE a, le_rfl⟩) h

include hq hQ hBE hord hwrap in
theorem top_coeff_ne_zero :
    (gPol (q := q) e B E).det.coeff (∑ a, (E a - B a).toNat) ≠ 0 := by
  rw [(coeff_det_of_natDegree_le _ _ (gPol_natDegree (q := q) e B E hBE)).1]
  simp only [gPol_coeff (q := q) e B E hBE]
  -- a Vandermonde matrix times a diagonal one
  set z : ι → ℂ := fun a => q ^ E a
  have hz : Function.Injective z := by
    intro a a' h
    by_contra hne
    have h1 : E a ∈ digU B E := Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _,
      Finset.mem_Icc.2 ⟨hBE a, le_rfl⟩⟩
    have h2 : E a' ∈ digU B E := Finset.mem_biUnion.2 ⟨a', Finset.mem_univ _,
      Finset.mem_Icc.2 ⟨hBE a', le_rfl⟩⟩
    have := injOn_pow hq hQ B E hwrap h1 h2 h
    have hd := icc_disjoint e hQ B E hBE hord hwrap hne
    exact Finset.disjoint_left.1 hd (Finset.mem_Icc.2 ⟨hBE a, le_rfl⟩)
      (by rw [this]; exact Finset.mem_Icc.2 ⟨hBE a', le_rfl⟩)
  have hM : (Matrix.of fun a' a => q ^ (((e a' : ℕ) : ℤ) * E a) / dPr (q := q) B E (E a)) =
      (Matrix.of fun a' a => z a ^ (e a' : ℕ)) * Matrix.diagonal fun a => (dPr (q := q) B E (E a))⁻¹ := by
    ext a' a
    simp only [Matrix.of_apply, Matrix.mul_diagonal, z, div_eq_mul_inv]
    rw [← zpow_natCast, ← zpow_mul, mul_comm (E a)]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun a _ => inv_ne_zero
    (dPr_ne_zero hq hQ B E hwrap (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _,
      Finset.mem_Icc.2 ⟨hBE a, le_rfl⟩⟩)))
  have hV : (Matrix.of fun a' a => z a ^ (e a' : ℕ)) =
      ((Matrix.vandermonde (z ∘ e.symm))ᵀ).submatrix e e := by
    ext a' a
    simp [Matrix.vandermonde_apply]
  rw [hV, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.2 (hz.comp e.symm.injective)

include hq hQ hBE hord hwrap in
/-- the kernel vector `𝟙` at `T = q^n`, `n < R` -/
theorem gMat_mulVec_one {n : ℕ} (hn : n < ∑ a, (E a - B a).toNat) :
    gMat (q := q) e B E (q ^ (n : ℤ)) *ᵥ (fun _ => 1) = 0 := by
  funext a'
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, gMat, Matrix.of_apply]
  rw [← Finset.sum_biUnion (fun a _ a' _ h => icc_disjoint e hQ B E hBE hord hwrap h)]
  change ∑ u ∈ digU B E, _ = 0
  have hcard := card_digU e hQ B E hBE hord hwrap
  set k := (e a' : ℕ) + n
  have hk : k < (digU B E).card - 1 := by
    have := (e a').2; omega
  have hlag := Lagrange.coeff_eq_sum (injOn_pow hq hQ B E hwrap) (P := (X : ℂ[X]) ^ k)
    (by rw [degree_X_pow]; exact_mod_cast (show k < (digU B E).card by omega))
  rw [coeff_X_pow, if_neg (by omega)] at hlag
  rw [hlag]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [eval_pow, eval_X, dPr]
  rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (hq.ne_zero (by omega))]
  congr 2
  simp only [k]; push_cast; ring

include hq hQ hBE hord hwrap in
/-- **the zeros of the grid determinant** -/
theorem det_G_eq_zero_iff {s : ℕ} (hs : s < Q) :
    (gMat (q := q) e B E (q ^ (s : ℤ))).det = 0 ↔ s < ∑ a, (E a - B a).toNat := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  set R := ∑ a, (E a - B a).toNat
  set P := (gPol (q := q) e B E).det
  have hcard := card_digU e hQ B E hBE hord hwrap
  have hcardQ := card_digU_le e hq hQ B E hBE hord hwrap
  have hRQ : R ≤ Q := by omega
  have hP : ∀ T : ℂ, T ≠ 0 → ((gMat (q := q) e B E T).det = 0 ↔ eval T P = 0) := by
    intro T hT
    rw [det_gMat (q := q) e B E hBE T hT, mul_eq_zero,
      or_iff_left (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ hT)]
  have hroot : ∀ n : ℕ, n < R → eval (q ^ (n : ℤ)) P = 0 := by
    intro n hn
    have hne : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : R = 0 := by simp only [R, Finset.univ_eq_empty, Finset.sum_empty]
      omega
    rw [← hP _ (zpow_ne_zero _ hq0), ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary ι)),
      gMat_mulVec_one e hq hQ B E hBE hord hwrap hn⟩
  rw [hP _ (zpow_ne_zero _ hq0)]
  constructor
  · intro h0
    have hP0 : P ≠ 0 := fun h => top_coeff_ne_zero e hq hQ B E hBE hord hwrap (by
      rw [show (gPol (q := q) e B E).det = 0 from h, coeff_zero])
    have hdeg : P.natDegree ≤ R := (coeff_det_of_natDegree_le _ _ (gPol_natDegree (q := q) e B E hBE)).2
    by_contra hsR
    push_neg at hsR
    -- `R + 1` distinct roots
    set S := Finset.image (fun n : ℕ => q ^ (n : ℤ)) (insert s (Finset.range R))
    have hinj : Set.InjOn (fun n : ℕ => q ^ (n : ℤ)) ((insert s (Finset.range R) : Finset ℕ) : Set ℕ) := by
      intro n hn n' hn' h
      simp only [zpow_natCast] at h
      have hn1 : n < Q := by
        simp only [Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio] at hn; omega
      have hn2 : n' < Q := by
        simp only [Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio] at hn'; omega
      exact hq.pow_inj hn1 hn2 h
    have hS : S.card = R + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_range]
    have hsub : S ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
      rcases Finset.mem_insert.1 hn with h | h
      · rw [h]; exact h0
      · exact hroot n (Finset.mem_range.1 h)
    have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
    omega
  · intro h
    exact hroot s h

end Circle.QC
