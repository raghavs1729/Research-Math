import P.S3.OrbitValues
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# S3/OrbitSubst — B3.12: the substitution `p ↦ Ñ(T) p` on Laurent polynomials in `T` over `ℂ[p]`

The transport `Y(T, p) ↦ Y(qT, M(T)^{-ᵀ} p)` of the source, written with `M^{-ᵀ} = Ñ/π`, sends the coefficient
polynomials `c_{a,u}(p)` of a section to `c_{a,u}(Ñ(T) p)`, a Laurent polynomial in `T` with coefficients in `ℂ[p]`.
This file supplies its bookkeeping:
* `subst`: `ℂ[p] → ℂ[p][T, T⁻¹]`, `p_b ↦ Σ_{b'} p_{b'} Ñ_{bb'}(T)`; `phi_subst`: after `p ↦ (Gᵀ)⁻¹x`, `T ↦ T` it is
  `aeval (Ñ(T) (Gᵀ)⁻¹ x)`; `ev_subst`: at `T = ζ^s` it is `Θ_s`;
* support: `subst r` has exponents in `[0, 3 deg r]` (the entries of `Ñ` have degree `≤ 3`);
* multidegree: `subst` preserves the multidegree (one degree per list) of every coefficient (`Ñ` is block
  diagonal); `HC F δ` says that every coefficient of `F` is multihomogeneous of multidegree `δ`.
-/

open Finset Circle MvPolynomial LaurentPolynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

/-! ## support lemmas -/

theorem SuppIn_pow {R : Type*} [CommRing R] {F : R[T;T⁻¹]} {a b : ℤ} (h : LR.SuppIn F a b) (n : ℕ) :
    LR.SuppIn (F ^ n) (n * a) (n * b) := by
  induction n with
  | zero => simpa using LR.SuppIn.C (1 : R)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (by push_cast; linarith) (by push_cast; linarith)

theorem SuppIn_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (F : ι → R[T;T⁻¹]) (a b : ι → ℤ)
    (h : ∀ i ∈ s, LR.SuppIn (F i) (a i) (b i)) :
    LR.SuppIn (∏ i ∈ s, F i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LR.SuppIn.C (1 : R)
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem SuppIn_sub {R : Type*} [CommRing R] {F G : R[T;T⁻¹]} {a b : ℤ} (hF : LR.SuppIn F a b)
    (hG : LR.SuppIn G a b) : LR.SuppIn (F - G) a b := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

/-- a polynomial in `T` of degree `≤ n`, as a Laurent polynomial -/
theorem SuppIn_eval₂ {R : Type*} [CommRing R] (ι : ℂ →+* R[T;T⁻¹]) (hι : ∀ z, LR.SuppIn (ι z) 0 0)
    (p : Polynomial ℂ) {n : ℕ} (hn : p.natDegree ≤ n) : LR.SuppIn (p.eval₂ ι (𝐓 1)) 0 n := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine LR.SuppIn.sum _ _ fun i hi => ?_
  have hi' : i ≤ n := by have := mem_range.1 hi; omega
  rw [T_pow, mul_one]
  exact ((hι _).mul (LR.SuppIn.T (i : ℤ))).mono (by simp) (by simp; exact_mod_cast hi')

/-- rebuilding a Laurent polynomial from its coefficients on a superset of the support -/
theorem eq_sum_coeff {R : Type*} [CommRing R] (F : R[T;T⁻¹]) (S : Finset ℤ) (hS : ∀ e, F.coeff e ≠ 0 → e ∈ S) :
    F = ∑ u ∈ S, 𝐂 (F.coeff u) * 𝐓 u := by
  classical
  ext t
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra h'; exact h (hS t (Ne.symm h' |>.symm))

/-! ## multidegree of coefficients -/

/-- weight of the variable `p_a`: the unit vector of its list -/
def wt (a : Idx m₁ m₂ m₃) : Fin 3 → ℕ := Pi.single (listOf a) 1

theorem weight_wt (c : Idx m₁ m₂ m₃ →₀ ℕ) (l : Fin 3) :
    Finsupp.weight (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) c l =
      ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), c a := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, wt, smul_eq_mul, Pi.single_apply]
  by_cases h : listOf a = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem multiHomog_iff (f : Rp) (deg : Fin 3 → ℕ) :
    MultiHomog f deg ↔ IsWeightedHomogeneous wt f deg := by
  constructor
  · intro h c hc
    funext l
    rw [weight_wt]
    exact h c (mem_support_iff.2 hc) l
  · intro h c hc l
    rw [← weight_wt, h (mem_support_iff.1 hc)]

/-- every coefficient of `F` is multihomogeneous of multidegree `δ` -/
def HC (F : Rp[T;T⁻¹]) (δ : Fin 3 → ℕ) : Prop :=
  ∀ u, F.coeff u ∈ weightedHomogeneousSubmodule ℂ (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) δ

theorem HC.zero (δ : Fin 3 → ℕ) : HC (0 : Rp[T;T⁻¹]) δ := fun u => Submodule.zero_mem _

theorem HC.add {F G : Rp[T;T⁻¹]} {δ : Fin 3 → ℕ} (hF : HC F δ) (hG : HC G δ) : HC (F + G) δ :=
  fun u => Submodule.add_mem _ (hF u) (hG u)

theorem HC.neg {F : Rp[T;T⁻¹]} {δ : Fin 3 → ℕ} (hF : HC F δ) : HC (-F) δ :=
  fun u => Submodule.neg_mem _ (hF u)

theorem HC.sub {F G : Rp[T;T⁻¹]} {δ : Fin 3 → ℕ} (hF : HC F δ) (hG : HC G δ) : HC (F - G) δ := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

theorem HC.sum {ι : Type*} (s : Finset ι) (F : ι → Rp[T;T⁻¹]) {δ : Fin 3 → ℕ} (h : ∀ i ∈ s, HC (F i) δ) :
    HC (∑ i ∈ s, F i) δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HC.zero δ
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem HC.mul {F G : Rp[T;T⁻¹]} {δ δ' : Fin 3 → ℕ} (hF : HC F δ) (hG : HC G δ') : HC (F * G) (δ + δ') := by
  classical
  intro u
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · exact (hF i).mul (hG j)
  · exact Submodule.zero_mem _

theorem HC.C {r : Rp} {δ : Fin 3 → ℕ} (hr : IsWeightedHomogeneous wt r δ) : HC (𝐂 r) δ := by
  classical
  intro u
  rw [← mul_one (𝐂 r), ← T_zero, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hr
  · exact Submodule.zero_mem _

theorem HC.T (n : ℤ) : HC (𝐓 n : Rp[T;T⁻¹]) 0 := by
  classical
  intro u
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact isWeightedHomogeneous_one (R := ℂ) (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
  · exact Submodule.zero_mem _

theorem HC.pow {F : Rp[T;T⁻¹]} {δ : Fin 3 → ℕ} (hF : HC F δ) (n : ℕ) : HC (F ^ n) (n • δ) := by
  induction n with
  | zero => simpa using HC.C (isWeightedHomogeneous_one (R := ℂ) (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)))
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul hF

theorem HC.prod {ι : Type*} (s : Finset ι) (F : ι → Rp[T;T⁻¹]) (δ : ι → Fin 3 → ℕ)
    (h : ∀ i ∈ s, HC (F i) (δ i)) : HC (∏ i ∈ s, F i) (∑ i ∈ s, δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HC.C (isWeightedHomogeneous_one (R := ℂ) (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)))
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-! ## the substitution -/

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)
  (hne : ∀ a, (T.digitsOfArc Q closed a).Nonempty)

/-- constants -/
def ιL : ℂ →+* Rp[T;T⁻¹] := (LaurentPolynomial.C).comp MvPolynomial.C

theorem SuppIn_ιL (z : ℂ) : LR.SuppIn (ιL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) z) 0 0 := LR.SuppIn.C _

theorem HC_ιL (z : ℂ) : HC (ιL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) z) 0 := HC.C (isWeightedHomogeneous_C _ _)

theorem HC_eval₂ (p : Polynomial ℂ) : HC (p.eval₂ (ιL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (𝐓 1)) 0 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine HC.sum _ _ fun i _ => ?_
  simpa using (HC_ιL _).mul ((HC.T 1).pow i)

/-- `Ñ_{bb'}(T)` as a Laurent polynomial -/
def NL (b b' : Idx m₁ m₂ m₃) : Rp[T;T⁻¹] := (Nmat T Q closed hne b b').eval₂ ιL (𝐓 1)

/-- `π(T)` as a Laurent polynomial -/
def piL' : Rp[T;T⁻¹] := (piP T Q closed hne).eval₂ ιL (𝐓 1)

/-- `p ↦ Ñ(T) p` -/
def subst : Rp →+* Rp[T;T⁻¹] := eval₂Hom ιL fun b => ∑ b', 𝐂 (X b') * NL T Q closed hne b b'

theorem natDegree_Pk_le (l : Fin 3) (k : ℕ) : (Pk T Q closed hne l k).natDegree ≤ 1 := by
  rw [Pk]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine (Polynomial.natDegree_mul_le).trans ?_
  refine (add_le_add (Polynomial.natDegree_mul_le) (le_of_eq (Polynomial.natDegree_C _))).trans ?_
  simp

theorem natDegree_prod_piL_le (s : Finset (Fin 3)) :
    (∏ l ∈ s, piL T Q closed hne l).natDegree ≤ s.card := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun l _ => natDegree_Pk_le T Q closed hne l 0

theorem natDegree_Nmat_le (b b' : Idx m₁ m₂ m₃) : (Nmat T Q closed hne b b').natDegree ≤ 3 := by
  rw [Nmat]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h2 := natDegree_prod_piL_le T Q closed hne (univ.erase (listOf b))
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
  have h1 : (Ntil T Q closed hne b b').natDegree ≤ 1 := by
    rw [Ntil]
    split_ifs
    · rw [Polynomial.natDegree_neg]; exact natDegree_Pk_le T Q closed hne _ _
    · exact natDegree_Pk_le T Q closed hne _ _
    · simp
    · simp
  omega

theorem natDegree_piP_le : (piP T Q closed hne).natDegree ≤ 3 := by
  have := natDegree_prod_piL_le T Q closed hne univ
  rwa [card_univ, Fintype.card_fin] at this

theorem SuppIn_NL (b b' : Idx m₁ m₂ m₃) : LR.SuppIn (NL T Q closed hne b b') 0 3 :=
  SuppIn_eval₂ _ SuppIn_ιL _ (natDegree_Nmat_le T Q closed hne b b')

theorem SuppIn_piL' : LR.SuppIn (piL' T Q closed hne) 0 3 :=
  SuppIn_eval₂ _ SuppIn_ιL _ (natDegree_piP_le T Q closed hne)

theorem Nmat_eq_zero {b b' : Idx m₁ m₂ m₃} (h : listOf b ≠ listOf b') : Nmat T Q closed hne b b' = 0 := by
  rw [Nmat, Ntil, if_neg h, zero_mul]

theorem SuppIn_subst_X (b : Idx m₁ m₂ m₃) : LR.SuppIn (subst T Q closed hne (X b)) 0 3 := by
  rw [subst, eval₂Hom_X']
  refine LR.SuppIn.sum _ _ fun b' _ => ?_
  exact ((LR.SuppIn.C _).mul (SuppIn_NL T Q closed hne b b')).mono (by simp) (by simp)

theorem HC_subst_X (b : Idx m₁ m₂ m₃) : HC (subst T Q closed hne (X b)) (wt b) := by
  rw [subst, eval₂Hom_X']
  refine HC.sum _ _ fun b' _ => ?_
  by_cases h : listOf b = listOf b'
  · have hw : wt b' = wt b := by rw [wt, wt, h]
    have := (HC.C (isWeightedHomogeneous_X ℂ wt b')).mul (HC_eval₂ (Nmat T Q closed hne b b'))
    rwa [add_zero, hw] at this
  · rw [NL, Nmat_eq_zero T Q closed hne h, Polynomial.eval₂_zero, mul_zero]
    exact HC.zero _

/-- the substitution of a monomial -/
theorem subst_monomial (m : Idx m₁ m₂ m₃ →₀ ℕ) (r : ℂ) :
    subst T Q closed hne (monomial m r) = ιL r * ∏ b ∈ m.support, subst T Q closed hne (X b) ^ m b := by
  rw [subst, coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
  congr 1
  refine prod_congr rfl fun b _ => ?_
  rw [eval₂_X]

/-- **support and multidegree of `subst r`** for `r` multihomogeneous of multidegree `δ` -/
theorem subst_of_homog {r : Rp} {δ : Fin 3 → ℕ} (hr : IsWeightedHomogeneous wt r δ) :
    HC (subst T Q closed hne r) δ ∧ LR.SuppIn (subst T Q closed hne r) 0 (3 * ∑ l, (δ l : ℤ)) := by
  classical
  rw [r.as_sum, map_sum]
  constructor
  · refine HC.sum _ _ fun m hm => ?_
    rw [subst_monomial]
    have hwm : Finsupp.weight wt m = δ := hr (mem_support_iff.1 hm)
    have := (HC_ιL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (r.coeff m)).mul
      (HC.prod m.support _ (fun b => m b • wt b) fun b _ => (HC_subst_X T Q closed hne b).pow (m b))
    rwa [zero_add, show (∑ i ∈ m.support, m i • wt i) = Finsupp.weight wt m from rfl, hwm] at this
  · refine LR.SuppIn.sum _ _ fun m hm => ?_
    rw [subst_monomial]
    have hwm : Finsupp.weight wt m = δ := hr (mem_support_iff.1 hm)
    have hdeg : ∑ b ∈ m.support, (m b : ℤ) = ∑ l, (δ l : ℤ) := by
      rw [← hwm]
      simp only [weight_wt]
      push_cast
      rw [Finset.sum_fiberwise univ listOf (fun a => (m a : ℤ))]
      exact sum_subset (subset_univ _) (fun b _ hb => by rw [Finsupp.notMem_support_iff.1 hb]; simp)
    have := (SuppIn_ιL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (r.coeff m)).mul
      (SuppIn_prod m.support _ (fun b => (m b : ℤ) * 0) (fun b => (m b : ℤ) * 3)
        fun b _ => SuppIn_pow (SuppIn_subst_X T Q closed hne b) (m b))
    refine this.mono (by simp) ?_
    simp only [zero_add]
    rw [← hdeg, mul_sum]
    exact le_of_eq (sum_congr rfl fun b _ => by ring)

/-- `subst` followed by `p ↦ (Gᵀ)⁻¹ x`, `T ↦ T` -/
theorem phi_subst (r : Rp) :
    IK.phi T Q closed (subst T Q closed hne r) =
      aeval (fun b => ∑ b', T.pOfX Q closed b' *
        (Nmat T Q closed hne b b').eval₂ (algebraMap ℂ (Trio.KT m₁ m₂ m₃)) Trio.varT) r := by
  have hι : (IK.phi T Q closed).comp ιL = algebraMap ℂ (Trio.KT m₁ m₂ m₃) := by
    ext z
    simp only [RingHom.comp_apply, ιL, IK.phi_C, aeval_C]
  have hT : IK.phi T Q closed (𝐓 1) = Trio.varT := by rw [IK.phi_T, zpow_one]
  rw [subst, coe_eval₂Hom, eval₂_comp_left, hι]
  rw [aeval_def]
  congr 1
  funext b
  simp only [Function.comp_apply, map_sum, map_mul, IK.phi_C, aeval_X, NL]
  refine sum_congr rfl fun b' _ => ?_
  rw [Polynomial.hom_eval₂, hι, hT]

/-- `subst` followed by `T = ζ^s` is `Θ_s` -/
theorem ev_subst (s : ℕ) (r : Rp) : LR.ev Q s (subst T Q closed hne r) = Θ T Q closed hne s r := by
  have hι : (LR.ev Q s).comp ιL = (algebraMap ℂ Rp) := by
    ext z
    simp only [RingHom.comp_apply, ιL, LR.ev_C]; rfl
  have hT : LR.ev Q s (𝐓 1 : Rp[T;T⁻¹]) = MvPolynomial.C (tauS Q s) := by
    rw [LR.ev_T, mul_one]; rfl
  rw [subst, coe_eval₂Hom, eval₂_comp_left, hι, Θ, aeval_def]
  congr 1
  funext b
  simp only [Function.comp_apply, map_sum, map_mul, LR.ev_C, NL]
  refine sum_congr rfl fun b' _ => ?_
  rw [Polynomial.hom_eval₂, hι, hT, Nev, mul_comm]
  congr 1
  rw [← Polynomial.eval₂_at_apply]
  rfl

end S3.Orb
