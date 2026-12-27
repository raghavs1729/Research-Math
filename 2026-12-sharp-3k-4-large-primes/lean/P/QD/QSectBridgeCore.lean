import Mathlib
import P.QD.QSectAlg2

/-!
# QD/QSectBridgeCore — proof of `BridgeCoreStmt`

`χ = e3 ∘ lin G₀ ∘ e1 : ℂ[T, x] → ℂ(p)[T;T⁻¹]` is injective, hence extends to the fraction fields.
-/

open LaurentPolynomial

noncomputable section

namespace Circle.QSect.BridgeCore

variable {ι : Type}

/-- `X a ↦ d * X a` -/
def scal (d : ℂ[T;T⁻¹]) : MvPolynomial ι ℂ[T;T⁻¹] →ₐ[ℂ[T;T⁻¹]] MvPolynomial ι ℂ[T;T⁻¹] :=
  MvPolynomial.aeval fun a => MvPolynomial.C d * MvPolynomial.X a

lemma scal_monomial (d : ℂ[T;T⁻¹]) (m : ι →₀ ℕ) (c : ℂ[T;T⁻¹]) :
    scal d (MvPolynomial.monomial m c) = MvPolynomial.monomial m (c * d ^ (m.sum fun _ e => e)) := by
  rw [scal, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
  simp only [mul_pow, Finsupp.prod, Finsupp.sum, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, MvPolynomial.C_pow, MvPolynomial.C_mul]
  ring

lemma scal_coeff (d : ℂ[T;T⁻¹]) (f : MvPolynomial ι ℂ[T;T⁻¹]) (m : ι →₀ ℕ) :
    (scal d f).coeff m = f.coeff m * d ^ (m.sum fun _ e => e) := by
  classical
  have h : scal d f = ∑ v ∈ f.support,
      MvPolynomial.monomial v (f.coeff v * d ^ (v.sum fun _ e => e)) := by
    conv_lhs => rw [← f.support_sum_monomial_coeff]
    rw [map_sum]
    exact Finset.sum_congr rfl fun v _ => scal_monomial d v _
  rw [h, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · simp [MvPolynomial.notMem_support_iff.1 hm]

lemma scal_injective {d : ℂ[T;T⁻¹]} (hd : d ≠ 0) : Function.Injective (scal (ι := ι) d) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hne
  have := scal_coeff d f m
  rw [hf] at this
  have this : f.coeff m * d ^ (m.sum fun _ e => e) = 0 := by simpa using this.symm
  rcases mul_eq_zero.1 this with h | h
  · exact hm h
  · exact absurd h (pow_ne_zero _ hd)

/-- `X a ↦ Σ_{a'} M a' a * X a'` -/
def lin [Fintype ι] (M : Matrix ι ι ℂ[T;T⁻¹]) : MvPolynomial ι ℂ[T;T⁻¹] →ₐ[ℂ[T;T⁻¹]] MvPolynomial ι ℂ[T;T⁻¹] :=
  MvPolynomial.aeval fun a => ∑ a', MvPolynomial.C (M a' a) * MvPolynomial.X a'

lemma lin_comp [Fintype ι] (M N : Matrix ι ι ℂ[T;T⁻¹]) : (lin N).comp (lin M) = lin (N * M) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [lin, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

lemma lin_smul_one [Fintype ι] [DecidableEq ι] (d : ℂ[T;T⁻¹]) : lin (ι := ι) (d • (1 : Matrix ι ι ℂ[T;T⁻¹])) = scal d := by
  apply MvPolynomial.algHom_ext
  intro a
  simp [lin, scal, Matrix.smul_apply, Matrix.one_apply, apply_ite MvPolynomial.C, ite_mul]

lemma lin_injective [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ[T;T⁻¹]} (hG : G.det ≠ 0) : Function.Injective (lin G) := by
  have h : (lin G.adjugate).comp (lin G) = scal G.det := by
    rw [lin_comp, Matrix.adjugate_mul, lin_smul_one]
  have h2 : Function.Injective ((lin G.adjugate) ∘ (lin G)) := by
    have := scal_injective (ι := ι) hG
    rw [← h] at this
    exact this
  exact Function.Injective.of_comp h2

/-- `X none ↦ T`, `X (some a) ↦ X a` -/
def e1 : MvPolynomial (Option ι) ℂ →+* MvPolynomial ι ℂ[T;T⁻¹] :=
  (MvPolynomial.map (Polynomial.toLaurent (R := ℂ))).comp
    (MvPolynomial.optionEquivRight ℂ ι : MvPolynomial (Option ι) ℂ →+* MvPolynomial ι (Polynomial ℂ))

lemma e1_injective : Function.Injective (e1 (ι := ι)) := by
  unfold e1
  rw [RingHom.coe_comp]
  exact (MvPolynomial.map_injective _ Polynomial.toLaurent_injective).comp
    (MvPolynomial.optionEquivRight ℂ ι).injective

lemma e1_none : e1 (ι := ι) (MvPolynomial.X none) = MvPolynomial.C (T 1) := by
  simp [e1]

lemma e1_some (a : ι) : e1 (MvPolynomial.X (some a)) = MvPolynomial.X a := by
  simp [e1]

variable (j : ℂ[T;T⁻¹] →+* (FractionRing (MvPolynomial ι ℂ))[T;T⁻¹])

/-- `X a ↦ p_a`, coefficients through `j` -/
def e3 : MvPolynomial ι ℂ[T;T⁻¹] →+* (FractionRing (MvPolynomial ι ℂ))[T;T⁻¹] :=
  MvPolynomial.eval₂Hom j fun a =>
    LaurentPolynomial.C (algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ)) (MvPolynomial.X a))

variable {j}
variable (hC : ∀ c : ℂ, j (LaurentPolynomial.C c) = LaurentPolynomial.C (algebraMap ℂ _ c))
  (hT : ∀ n : ℤ, j (LaurentPolynomial.T n) = LaurentPolynomial.T n)

include hC hT in
lemma j_coeff (a : ℂ[T;T⁻¹]) (n : ℤ) :
    (j a).coeff n = algebraMap ℂ (FractionRing (MvPolynomial ι ℂ)) (a.coeff n) := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]
  | C_mul_T k c =>
    rw [map_mul, hC, hT, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs <;> simp

lemma e3_monomial (m : ι →₀ ℕ) (a : ℂ[T;T⁻¹]) :
    e3 j (MvPolynomial.monomial m a) = j a * LaurentPolynomial.C
      (algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ)) (MvPolynomial.monomial m 1)) := by
  rw [e3, MvPolynomial.eval₂Hom_monomial]
  congr 1
  rw [MvPolynomial.monomial_eq]
  simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.C_1, one_mul]

include hC hT in
lemma e3_coeff (f : MvPolynomial ι ℂ[T;T⁻¹]) (n : ℤ) :
    (e3 j f).coeff n = algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))
      (∑ m ∈ f.support, MvPolynomial.monomial m ((f.coeff m).coeff n)) := by
  have h : e3 j f = ∑ m ∈ f.support, e3 j (MvPolynomial.monomial m (f.coeff m)) := by
    conv_lhs => rw [← f.support_sum_monomial_coeff]
    rw [map_sum]
  rw [h, AddMonoidAlgebra.coeff_sum, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [e3_monomial, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_zero,
    j_coeff hC hT]
  have : (MvPolynomial.monomial m ((f.coeff m).coeff n) : MvPolynomial ι ℂ) =
      MvPolynomial.C ((f.coeff m).coeff n) * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [this, map_mul, IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
    (FractionRing (MvPolynomial ι ℂ)), MvPolynomial.algebraMap_eq]

include hC hT in
lemma e3_injective : Function.Injective (e3 j) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hne
  have hm' : ∃ n : ℤ, (f.coeff m).coeff n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hm (LaurentPolynomial.ext fun n => by simpa using hall n)
  obtain ⟨n, hn⟩ := hm'
  have h := e3_coeff hC hT f n
  rw [hf] at h
  have h0 : (∑ m ∈ f.support, MvPolynomial.monomial m ((f.coeff m).coeff n) :
      MvPolynomial ι ℂ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))
    rw [← h]
    simp
  have h1 := congrArg (fun q : MvPolynomial ι ℂ => q.coeff m) h0
  rw [MvPolynomial.coeff_sum] at h1
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq] at h1
  rw [ite_eq_left_of_eq_true _ _ (eq_true (MvPolynomial.mem_support_iff.2 hm))] at h1
  exact hn (by simpa using h1)

variable (j) in
/-- the polynomial-level bridge map -/
def chi [Fintype ι] (G₀ : Matrix ι ι ℂ[T;T⁻¹]) :
    MvPolynomial (Option ι) ℂ →+* (FractionRing (MvPolynomial ι ℂ))[T;T⁻¹] :=
  (e3 j).comp ((lin G₀ : MvPolynomial ι ℂ[T;T⁻¹] →+* MvPolynomial ι ℂ[T;T⁻¹]).comp e1)

include hC hT in
lemma chi_injective [Fintype ι] [DecidableEq ι] {G₀ : Matrix ι ι ℂ[T;T⁻¹]} (hG : G₀.det ≠ 0) : Function.Injective (chi j G₀) := by
  unfold chi
  rw [RingHom.coe_comp, RingHom.coe_comp]
  exact (e3_injective hC hT).comp ((lin_injective hG).comp e1_injective)

include hT in
lemma chi_none [Fintype ι] (G₀ : Matrix ι ι ℂ[T;T⁻¹]) : chi j G₀ (MvPolynomial.X none) = T 1 := by
  have : lin G₀ (MvPolynomial.C (T 1)) = MvPolynomial.C (T 1) := by
    simp [lin]
  simp only [chi, RingHom.comp_apply, e1_none, RingHom.coe_coe, this]
  simp [e3, hT]

lemma chi_some [Fintype ι] (G₀ : Matrix ι ι ℂ[T;T⁻¹]) (a : ι) : chi j G₀ (MvPolynomial.X (some a)) =
    ∑ a', LaurentPolynomial.C (algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))
      (MvPolynomial.X a')) * j (G₀ a' a) := by
  simp only [chi, RingHom.comp_apply, e1_some, RingHom.coe_coe]
  simp [e3, lin, mul_comm]

end Circle.QSect.BridgeCore

namespace Circle.QSect

open BridgeCore in
theorem bridgeCore : BridgeCoreStmt := by
  intro ι _ _ j hC hT G₀ hG
  have hinj : Function.Injective
      ((algebraMap ((FractionRing (MvPolynomial ι ℂ))[T;T⁻¹])
        (FractionRing ((FractionRing (MvPolynomial ι ℂ))[T;T⁻¹]))).comp (chi j G₀)) := by
    rw [RingHom.coe_comp]
    exact (IsFractionRing.injective _ _).comp (chi_injective hC hT hG)
  refine ⟨IsFractionRing.lift hinj, ?_, fun a => ?_⟩
  · rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, chi_none hT]
  · rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, chi_some]

end Circle.QSect
