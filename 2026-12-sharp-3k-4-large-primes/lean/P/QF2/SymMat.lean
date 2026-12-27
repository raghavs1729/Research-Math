import P.QF2.Cut
import P.QC.ShortLemmas
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# QF2/SymMat — the forms of degree `b` in coordinates, and the matrix `N(T) = Sym^b M(T)`

* `Mon m b`: the monomials of degree `b` in `y_0 … y_{m−1}`; `polyVec`, `vecPoly`: coordinates of a form.
* `matOf σ`: the matrix of an algebra endomorphism on the forms of degree `b`
  (`(matOf σ) s' s = coeff_{s'} σ(y^s)`); `matOf_comp` (for `σ, τ` preserving degree `b`), `matOf_id`.
* `substT`: composition, powers, scaling (`substT (c • A) = c^b substT A` on degree `b`).
* `Nmat A` for a polynomial matrix `A(T)`: the matrix of `substT (A(T))` with entries in `ℂ[T]`;
  `Nmat_eval` (value at `T`), `Nmat_natDegree` (entries of degree `≤ b` if `deg A ≤ 1`),
  `Nmat_coeff_top` (coefficient `b` = `matOf (substT A₁)`, `A₁` the coefficient `1` of `A`).
* `two_root_form`: a nonzero polynomial over `ℂ` with roots in `{r₁, r₂}` is `κ (T − r₁)^α (T − r₂)^β`.
-/

open MvPolynomial
open scoped Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF2

variable {m b : ℕ}

lemma coeff_smul' {σ : Type*} (d : σ →₀ ℕ) (c : ℂ) (p : MvPolynomial σ ℂ) : (c • p).coeff d = c * p.coeff d := by
  rw [smul_eq_C_mul, coeff_C_mul]

/-- the monomials of degree `b` in `m` variables -/
abbrev Mon (m b : ℕ) : Type := {s : Fin m → ℕ // s ∈ Finset.Nat.antidiagonalTuple m b}

/-- the exponent vector as a finsupp -/
def mono (s : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm s

@[simp] lemma mono_apply (s : Fin m → ℕ) (i : Fin m) : mono s i = s i := rfl

lemma mono_inj : Function.Injective (mono (m := m)) := Finsupp.equivFunOnFinite.symm.injective

lemma degree_mono (s : Mon m b) : (mono s.1).degree = b := by
  rw [Finsupp.degree_eq_sum]; exact Finset.Nat.mem_antidiagonalTuple.1 s.2

/-- the coordinates of a polynomial on the monomials of degree `b` -/
def polyVec (b : ℕ) (H : MvPolynomial (Fin m) ℂ) : Mon m b → ℂ := fun s => H.coeff (mono s.1)

/-- the form with given coordinates -/
def vecPoly (v : Mon m b → ℂ) : MvPolynomial (Fin m) ℂ := ∑ s, monomial (mono s.1) (v s)

lemma vecPoly_hom (v : Mon m b → ℂ) : (vecPoly v).IsHomogeneous b :=
  IsHomogeneous.sum _ _ _ fun s _ => isHomogeneous_monomial _ (degree_mono s)

lemma coeff_vecPoly (v : Mon m b → ℂ) (s : Mon m b) : (vecPoly v).coeff (mono s.1) = v s := by
  classical
  rw [vecPoly, coeff_sum, Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    rw [coeff_monomial, if_neg]
    intro h; exact hs' (Subtype.ext (mono_inj h).symm)
  · simp

lemma polyVec_vecPoly (v : Mon m b → ℂ) : polyVec b (vecPoly v) = v :=
  funext fun s => coeff_vecPoly v s

lemma vecPoly_polyVec {H : MvPolynomial (Fin m) ℂ} (hH : H.IsHomogeneous b) :
    vecPoly (polyVec b H) = H := by
  classical
  ext d
  by_cases hd : d.degree = b
  · have hs : (⇑d : Fin m → ℕ) ∈ Finset.Nat.antidiagonalTuple m b := by
      rw [Finset.Nat.mem_antidiagonalTuple, ← hd, Finsupp.degree_eq_sum]
    have hmd : mono (⇑d) = d := Finsupp.equivFunOnFinite_symm_coe d
    have := coeff_vecPoly (polyVec b H) ⟨_, hs⟩
    simp only [hmd] at this
    rw [this, polyVec, hmd]
  · rw [hH.coeff_eq_zero hd, (vecPoly_hom (polyVec b H)).coeff_eq_zero hd]

lemma vecPoly_injective : Function.Injective (vecPoly (m := m) (b := b)) := fun v w h => by
  rw [← polyVec_vecPoly v, ← polyVec_vecPoly w, h]

lemma vecPoly_add (v w : Mon m b → ℂ) : vecPoly (v + w) = vecPoly v + vecPoly w := by
  simp [vecPoly, Finset.sum_add_distrib]

lemma vecPoly_smul (c : ℂ) (v : Mon m b → ℂ) : vecPoly (c • v) = c • vecPoly v := by
  simp [vecPoly, Finset.smul_sum, smul_monomial]

/-- `vecPoly` as a linear map -/
def vecPolyL : (Mon m b → ℂ) →ₗ[ℂ] MvPolynomial (Fin m) ℂ where
  toFun := vecPoly
  map_add' := vecPoly_add
  map_smul' := vecPoly_smul

lemma polyVec_add (H K : MvPolynomial (Fin m) ℂ) : polyVec b (H + K) = polyVec b H + polyVec b K := by
  funext s; simp [polyVec]

lemma polyVec_smul (c : ℂ) (H : MvPolynomial (Fin m) ℂ) : polyVec b (c • H) = c • polyVec b H := by
  funext s; simp [polyVec]

lemma polyVec_sum {ι : Type*} (S : Finset ι) (H : ι → MvPolynomial (Fin m) ℂ) :
    polyVec b (∑ i ∈ S, H i) = ∑ i ∈ S, polyVec b (H i) := by
  funext s; simp [polyVec, coeff_sum]

lemma polyVec_eq_zero {H : MvPolynomial (Fin m) ℂ} (hH : H.IsHomogeneous b) (h : polyVec b H = 0) :
    H = 0 := by
  rw [← vecPoly_polyVec hH, h]; simp [vecPoly]

/-- the matrix of an algebra endomorphism on the forms of degree `b` -/
def matOf (b : ℕ) (σ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) : Matrix (Mon m b) (Mon m b) ℂ :=
  Matrix.of fun s' s => (σ (monomial (mono s.1) 1)).coeff (mono s'.1)

/-- `σ` preserves the forms of degree `b` -/
def PresHom (b : ℕ) (σ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ H : MvPolynomial (Fin m) ℂ, H.IsHomogeneous b → (σ H).IsHomogeneous b

lemma polyVec_map (σ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) (v : Mon m b → ℂ) :
    polyVec b (σ (vecPoly v)) = matOf b σ *ᵥ v := by
  funext s'
  have h : ∀ s : Mon m b, monomial (mono s.1) (v s) = v s • monomial (mono s.1) (1 : ℂ) := fun s => by
    rw [smul_monomial, smul_eq_mul, mul_one]
  simp only [vecPoly, h, map_sum, map_smul, polyVec, coeff_sum, coeff_smul', smul_eq_mul, Matrix.mulVec,
    dotProduct, matOf, Matrix.of_apply]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma matOf_comp (σ τ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) (hτ : PresHom b τ) :
    matOf b (σ.comp τ) = matOf b σ * matOf b τ := by
  ext s' s
  have hh : (τ (monomial (mono s.1) 1)).IsHomogeneous b := hτ _ (isHomogeneous_monomial _ (degree_mono s))
  have := congrFun (polyVec_map σ (polyVec b (τ (monomial (mono s.1) 1)))) s'
  rw [vecPoly_polyVec hh] at this
  simp only [matOf, Matrix.of_apply, AlgHom.comp_apply, Matrix.mul_apply]
  rw [show (σ (τ (monomial (mono s.1) 1))).coeff (mono s'.1) = polyVec b (σ (τ (monomial (mono s.1) 1))) s'
    from rfl, this]
  simp only [Matrix.mulVec, dotProduct, matOf, Matrix.of_apply, polyVec]

lemma matOf_id : matOf b (AlgHom.id ℂ (MvPolynomial (Fin m) ℂ)) = 1 := by
  classical
  ext s' s
  simp only [matOf, Matrix.of_apply, AlgHom.id_apply, coeff_monomial, Matrix.one_apply]
  by_cases h : s = s'
  · subst h; simp
  · rw [if_neg (fun h' => h (Subtype.ext (mono_inj h').symm)), if_neg (Ne.symm h)]

/-! ### linear substitutions -/

lemma substT_X {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    substT A (X i) = ∑ j, C (A j i) * X j := by
  simp [substT]

lemma substT_mul (A B : Matrix (Fin m) (Fin m) ℂ) : (substT A).comp (substT B) = substT (A * B) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, substT_X, map_sum, map_mul, algHom_C, Matrix.mul_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, C_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [algebraMap_eq]; ring

lemma substT_one : substT (1 : Matrix (Fin m) (Fin m) ℂ) = AlgHom.id ℂ _ := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  rw [substT_X, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.one_apply, hj]
  · simp

lemma substT_presHom (A : Matrix (Fin m) (Fin m) ℂ) : PresHom b (substT A) := by
  intro H hH
  have := hH.aeval (fun i => ∑ j, C (A j i) * X j) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  rwa [one_mul] at this

lemma substT_smul {H : MvPolynomial (Fin m) ℂ} (hH : H.IsHomogeneous b) (c : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) : substT (c • A) H = c ^ b • substT A H := by
  have e : (fun i => ∑ j, C ((c • A) j i) * X j : Fin m → MvPolynomial (Fin m) ℂ) =
      c • fun i => ∑ j, C (A j i) * X j := by
    funext i
    simp only [Matrix.smul_apply, smul_eq_mul, C_mul, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul]; ring
  simp only [substT]
  rw [e, hH.aeval_smul]

lemma matOf_substT_mul (A B : Matrix (Fin m) (Fin m) ℂ) :
    matOf b (substT (A * B)) = matOf b (substT A) * matOf b (substT B) := by
  rw [← substT_mul, matOf_comp _ _ (substT_presHom B)]

lemma matOf_substT_pow (A : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    matOf b (substT A) ^ n = matOf b (substT (A ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, substT_one, matOf_id]
  | succ n ih => rw [pow_succ, ih, ← matOf_substT_mul, ← pow_succ]

lemma matOf_substT_smul (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    matOf b (substT (c • A)) = c ^ b • matOf b (substT A) := by
  ext s' s
  simp only [matOf, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [substT_smul (isHomogeneous_monomial _ (degree_mono s)), coeff_smul']

lemma det_matOf_ne_zero {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.det ≠ 0) : (matOf b (substT A)).det ≠ 0 := by
  have h : matOf b (substT A) * matOf b (substT A⁻¹) = 1 := by
    rw [← matOf_substT_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit hA), substT_one, matOf_id]
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

lemma substT_monomial (A : Matrix (Fin m) (Fin m) ℂ) (s : Fin m → ℕ) :
    substT A (monomial (mono s) 1) = ∏ i, (∑ j, C (A j i) * X j) ^ s i := by
  rw [substT, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl


/-! ### the polynomial matrix `N(T)` -/

/-- the linear forms `Σ_j A_{j i}(T) y_j` over `ℂ[T]` -/
def linX (A : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (i : Fin m) : MvPolynomial (Fin m) (Polynomial ℂ) :=
  ∑ j, C (A j i) * X j

/-- **`N(T)`**: the matrix of `substT (A(T))` on the forms of degree `b`, entries in `ℂ[T]` -/
def Nmat (b : ℕ) (A : Matrix (Fin m) (Fin m) (Polynomial ℂ)) : Matrix (Mon m b) (Mon m b) (Polynomial ℂ) :=
  Matrix.of fun s' s => (∏ i, linX A i ^ s.1 i).coeff (mono s'.1)

lemma Nmat_eval (A : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (T : ℂ) :
    (Nmat b A).map (Polynomial.eval T) = matOf b (substT (A.map (Polynomial.eval T))) := by
  ext s' s
  simp only [Matrix.map_apply, Nmat, matOf, Matrix.of_apply, substT_monomial]
  rw [← Polynomial.coe_evalRingHom, ← MvPolynomial.coeff_map, map_prod]
  have e : ∀ i, MvPolynomial.map (Polynomial.evalRingHom T) (linX A i ^ s.1 i) =
      (∑ j, C ((A.map (Polynomial.eval T)) j i) * X j) ^ s.1 i := fun i => by
    rw [map_pow, linX, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.map_apply]
  rw [Finset.prod_congr rfl fun i _ => e i]
  simp [Matrix.map_apply]

/-- all coefficients have degree `≤ p` in `T` -/
def CoefDeg (p : ℕ) (P : MvPolynomial (Fin m) (Polynomial ℂ)) : Prop := ∀ d, (P.coeff d).natDegree ≤ p

lemma coefDeg_sum {p : ℕ} {ι : Type*} (S : Finset ι) (P : ι → MvPolynomial (Fin m) (Polynomial ℂ))
    (h : ∀ i ∈ S, CoefDeg p (P i)) : CoefDeg p (∑ i ∈ S, P i) := fun d => by
  rw [coeff_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi d

lemma coefDeg_mul {p q : ℕ} {P Q : MvPolynomial (Fin m) (Polynomial ℂ)} (hP : CoefDeg p P)
    (hQ : CoefDeg q Q) : CoefDeg (p + q) (P * Q) := fun d => by
  classical
  rw [coeff_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ =>
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hP _) (hQ _))

lemma coefDeg_one : CoefDeg 0 (1 : MvPolynomial (Fin m) (Polynomial ℂ)) := fun d => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma coefDeg_pow {p : ℕ} {P : MvPolynomial (Fin m) (Polynomial ℂ)} (hP : CoefDeg p P) (n : ℕ) :
    CoefDeg (p * n) (P ^ n) := by
  induction n with
  | zero => simpa using coefDeg_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact coefDeg_mul ih hP

lemma coefDeg_prod (S : Finset (Fin m)) (P : Fin m → MvPolynomial (Fin m) (Polynomial ℂ)) (p : Fin m → ℕ)
    (h : ∀ i ∈ S, CoefDeg (p i) (P i)) : CoefDeg (∑ i ∈ S, p i) (∏ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using coefDeg_one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact coefDeg_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coefDeg_C_mul_X {p : ℕ} {r : Polynomial ℂ} (hr : r.natDegree ≤ p) (j : Fin m) :
    CoefDeg p (C r * X j) := fun d => by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · simpa using hr
  · simp

lemma coefDeg_linX {A : Matrix (Fin m) (Fin m) (Polynomial ℂ)} (hA : ∀ j i, (A j i).natDegree ≤ 1) (i : Fin m) :
    CoefDeg 1 (linX A i) :=
  coefDeg_sum _ _ fun j _ => coefDeg_C_mul_X (hA j i) j

/-- the coefficient `p` of every coefficient -/
def topC (p : ℕ) (P : MvPolynomial (Fin m) (Polynomial ℂ)) : MvPolynomial (Fin m) ℂ :=
  ∑ d ∈ P.support, monomial d ((P.coeff d).coeff p)

lemma coeff_topC (p : ℕ) (P : MvPolynomial (Fin m) (Polynomial ℂ)) (d : Fin m →₀ ℕ) :
    (topC p P).coeff d = (P.coeff d).coeff p := by
  classical
  simp only [topC, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · rw [notMem_support_iff.1 hd, Polynomial.coeff_zero]

lemma topC_mul {p q : ℕ} {P Q : MvPolynomial (Fin m) (Polynomial ℂ)} (hP : CoefDeg p P)
    (hQ : CoefDeg q Q) : topC (p + q) (P * Q) = topC p P * topC q Q := by
  classical
  ext d
  rw [coeff_topC, coeff_mul, coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_topC, coeff_topC, Circle.QC.coeff_mul_of_natDegree_le_g (hP _) (hQ _)]

lemma topC_one : topC 0 (1 : MvPolynomial (Fin m) (Polynomial ℂ)) = 1 := by
  classical
  ext d
  rw [coeff_topC, coeff_one, coeff_one]
  split_ifs <;> simp

lemma topC_pow {p : ℕ} {P : MvPolynomial (Fin m) (Polynomial ℂ)} (hP : CoefDeg p P) (n : ℕ) :
    topC (p * n) (P ^ n) = topC p P ^ n := by
  induction n with
  | zero => simpa using topC_one
  | succ n ih => rw [pow_succ, Nat.mul_succ, topC_mul (coefDeg_pow hP n) hP, ih, pow_succ]

lemma topC_prod (S : Finset (Fin m)) (P : Fin m → MvPolynomial (Fin m) (Polynomial ℂ)) (p : Fin m → ℕ)
    (h : ∀ i ∈ S, CoefDeg (p i) (P i)) : topC (∑ i ∈ S, p i) (∏ i ∈ S, P i) = ∏ i ∈ S, topC (p i) (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using topC_one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      topC_mul (h a (Finset.mem_insert_self _ _))
        (coefDeg_prod S P p fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma topC_linX (A : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (i : Fin m) :
    topC 1 (linX A i) = ∑ j, C ((A j i).coeff 1) * X j := by
  classical
  ext d
  rw [coeff_topC, linX, coeff_sum, coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
  split_ifs <;> simp

lemma Nmat_natDegree {A : Matrix (Fin m) (Fin m) (Polynomial ℂ)} (hA : ∀ j i, (A j i).natDegree ≤ 1)
    (s' s : Mon m b) : (Nmat b A s' s).natDegree ≤ b := by
  have h := coefDeg_prod Finset.univ (fun i => linX A i ^ s.1 i) (fun i => 1 * s.1 i)
    fun i _ => coefDeg_pow (coefDeg_linX hA i) _
  have hb : ∑ i, 1 * s.1 i = b := by
    simp only [one_mul]; exact Finset.Nat.mem_antidiagonalTuple.1 s.2
  rw [hb] at h
  exact h _

lemma Nmat_coeff_top {A : Matrix (Fin m) (Fin m) (Polynomial ℂ)} (hA : ∀ j i, (A j i).natDegree ≤ 1) :
    (Nmat b A).map (fun p => p.coeff b) = matOf b (substT (A.map fun p => p.coeff 1)) := by
  ext s' s
  have hb : ∑ i, 1 * s.1 i = b := by
    simp only [one_mul]; exact Finset.Nat.mem_antidiagonalTuple.1 s.2
  have h := topC_prod Finset.univ (fun i => linX A i ^ s.1 i) (fun i => 1 * s.1 i)
    fun i _ => coefDeg_pow (coefDeg_linX hA i) _
  rw [hb] at h
  simp only [Matrix.map_apply, Nmat, matOf, Matrix.of_apply, substT_monomial]
  rw [← coeff_topC, h]
  have e : ∀ i, topC (1 * s.1 i) (linX A i ^ s.1 i) =
      (∑ j, C ((A.map fun p => p.coeff 1) j i) * X j) ^ s.1 i := fun i => by
    rw [topC_pow (coefDeg_linX hA i), topC_linX]
    simp [Matrix.map_apply]
  rw [Finset.prod_congr rfl fun i _ => e i]
  simp [Matrix.map_apply]

lemma Nmat_eval_zero (A : Matrix (Fin m) (Fin m) (Polynomial ℂ)) :
    (Nmat b A).map (Polynomial.evalRingHom 0) = matOf b (substT (A.map fun p => p.coeff 0)) := by
  rw [Polynomial.coe_evalRingHom, Nmat_eval]
  congr 2
  ext j i
  simp [Matrix.map_apply, Polynomial.coeff_zero_eq_eval_zero]

/-! ### polynomials with two roots -/

lemma prod_two_roots (r₁ r₂ : ℂ) : ∀ s : Multiset ℂ, (∀ x ∈ s, x = r₁ ∨ x = r₂) →
    ∃ α β : ℕ, (s.map fun a => Polynomial.X - Polynomial.C a).prod =
      (Polynomial.X - Polynomial.C r₁) ^ α * (Polynomial.X - Polynomial.C r₂) ^ β := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; exact ⟨0, 0, by simp⟩
  | cons a s ih =>
    intro h
    obtain ⟨α, β, hab⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rcases h a (Multiset.mem_cons_self a s) with rfl | rfl
    · exact ⟨α + 1, β, by rw [Multiset.map_cons, Multiset.prod_cons, hab]; ring⟩
    · exact ⟨α, β + 1, by rw [Multiset.map_cons, Multiset.prod_cons, hab]; ring⟩

/-- a nonzero polynomial over `ℂ` with roots in `{r₁, r₂}` -/
lemma two_root_form {P : Polynomial ℂ} (hP : P ≠ 0) (r₁ r₂ : ℂ)
    (h : ∀ t, P.eval t = 0 → t = r₁ ∨ t = r₂) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∃ α β : ℕ,
      P = Polynomial.C κ * (Polynomial.X - Polynomial.C r₁) ^ α * (Polynomial.X - Polynomial.C r₂) ^ β := by
  have hroots := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))
  obtain ⟨α, β, hab⟩ := prod_two_roots r₁ r₂ P.roots fun x hx =>
    h x ((Polynomial.mem_roots hP).1 hx)
  refine ⟨P.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hP, α, β, ?_⟩
  conv_lhs => rw [← hroots]
  rw [hab, mul_assoc]

end Circle.QF2
