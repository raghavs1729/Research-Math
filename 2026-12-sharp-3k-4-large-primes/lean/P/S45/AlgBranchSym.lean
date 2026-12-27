import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# S45/AlgBranchSym — `Sym^b(ℂ^m)` is irreducible under `SU(m)` (library part of the group step)

`subT A` substitutes `y ↦ Aᵀ y` in `ℂ[y_1, …, y_m]` (the map `Circle.QF.substT`). For a subspace `L` of homogeneous
polynomials of degree `b`:
* `isClosed_stab`: the set of matrices `A` with `subT A L ⊆ L` is closed;
* `full_of_SU`: if `L ≠ 0` is invariant under `SU(m)`, `m ≥ 2`, then `L` contains every homogeneous polynomial of
  degree `b` (transitivity of `SU(m)` on unit vectors is a hypothesis here, `QA.su_transitive_matrix`).

Proof of `full_of_SU` (no Lie algebra; the source differentiates and complexifies): `diag(z, z⁻¹)` in two coordinates
separates two monomials of the same degree, so with a polynomial `L` contains each of its monomials
(`monomial_mem`). If `H ∈ L`, `H(a) ≠ 0`, `|a| = 1`, some `g ∈ SU(m)` has first row `a`, and `y₁^b` has the
coefficient `H(a)` in `subT g H`; so `y₁^b ∈ L`. Some `g ∈ SU(m)` has first column `(1, …, 1)/√m`, and every monomial
of degree `b` has a nonzero (multinomial) coefficient in `subT g y₁^b = ((y₁ + … + y_m)/√m)^b`.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace AlgBranch

variable {m : ℕ}

/-- the coefficient of `H` at the exponent `d` -/
local macro "cf " d:term:max p:term:max : term => `(AddMonoidAlgebra.coeff $p $d)

theorem deg_sum {b : ℕ} {H : MvPolynomial (Fin m) ℂ} (hH : H.IsHomogeneous b) {d : Fin m →₀ ℕ}
    (hd : d ∈ H.support) : ∑ i, d i = b := by
  rw [hH.degree_eq_sum_deg_support hd]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi).symm

/-- `y ↦ Aᵀ y` on `ℂ[y_1, …, y_m]` -/
def subT (A : Matrix (Fin m) (Fin m) ℂ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval fun k => ∑ j, C (A j k) * X j

/-- `subT` is multiplicative -/
theorem subT_mul (A B : Matrix (Fin m) (Fin m) ℂ) (H : MvPolynomial (Fin m) ℂ) :
    subT (A * B) H = subT A (subT B H) := by
  have h : subT (A * B) = (subT A).comp (subT B) := by
    refine MvPolynomial.algHom_ext fun k => ?_
    simp only [subT, aeval_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C, algebraMap_eq, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h]; rfl

/-- `subT 1` is the identity -/
theorem subT_one (H : MvPolynomial (Fin m) ℂ) : subT 1 H = H := by
  have h : subT (1 : Matrix (Fin m) (Fin m) ℂ) = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun k => ?_
    simp [subT, Matrix.one_apply, ite_mul]
  rw [h]; rfl

/-- `subT A` preserves homogeneity -/
theorem subT_hom (A : Matrix (Fin m) (Fin m) ℂ) {H : MvPolynomial (Fin m) ℂ} {b : ℕ} (h : H.IsHomogeneous b) :
    (subT A H).IsHomogeneous b := by
  have h1 := h.aeval (fun k => ∑ j, C (A j k) * X j : Fin m → MvPolynomial (Fin m) ℂ) (n := 1) fun k =>
    IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin m) (A j k)).mul (isHomogeneous_X ℂ j)
  simpa [subT] using h1

/-- the values of `subT A H` -/
theorem eval_subT (A : Matrix (Fin m) (Fin m) ℂ) (H : MvPolynomial (Fin m) ℂ) (x : Fin m → ℂ) :
    eval x (subT A H) = eval (fun k => ∑ j, A j k * x j) H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [subT]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [subT]

/-- the coefficients of `subT A H` depend continuously on `A` -/
theorem continuous_coeff_subT (H : MvPolynomial (Fin m) ℂ) (d : Fin m →₀ ℕ) :
    Continuous fun A : Matrix (Fin m) (Fin m) ℂ => cf d (subT A H) := by
  classical
  induction H using MvPolynomial.induction_on generalizing d with
  | C c => simpa [subT] using continuous_const
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply]
    exact (hp d).add (hq d)
  | mul_X p i hp =>
    have h1 : ∀ e : Fin m →₀ ℕ, Continuous fun A : Matrix (Fin m) (Fin m) ℂ => cf e (subT A (X i)) := fun e => by
      simp only [subT, aeval_X, coeff_sum, coeff_C_mul]
      exact continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem j i).mul continuous_const
    simp only [map_mul, coeff_mul]
    exact continuous_finsetSum _ fun x _ => (hp x.1).mul (h1 x.2)

/-- **the stabilizer of a subspace of forms is closed** -/
theorem isClosed_stab {b : ℕ} {L : Submodule ℂ (MvPolynomial (Fin m) ℂ)} (hL : ∀ H ∈ L, H.IsHomogeneous b) :
    IsClosed {A : Matrix (Fin m) (Fin m) ℂ | ∀ H ∈ L, subT A H ∈ L} := by
  classical
  have key : {A : Matrix (Fin m) (Fin m) ℂ | ∀ H ∈ L, subT A H ∈ L} =
      ⋂ H ∈ L, ⋂ φ ∈ {φ : MvPolynomial (Fin m) ℂ →ₗ[ℂ] ℂ | ∀ G ∈ L, φ G = 0},
        {A | ∑ d ∈ Finset.finsuppAntidiag Finset.univ b, cf d (subT A H) * φ (monomial d 1) = 0} := by
    have hsum : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (H) (_ : H ∈ L) (φ : MvPolynomial (Fin m) ℂ →ₗ[ℂ] ℂ),
        φ (subT A H) = ∑ d ∈ Finset.finsuppAntidiag Finset.univ b, cf d (subT A H) * φ (monomial d 1) := by
      intro A H hH φ
      have h1 : (subT A H).support ⊆ Finset.finsuppAntidiag Finset.univ b := fun d hd => by
        rw [Finset.mem_finsuppAntidiag]
        refine ⟨?_, Finset.subset_univ _⟩
        exact deg_sum (subT_hom A (hL H hH)) hd
      conv_lhs => rw [(subT A H).as_sum, map_sum]
      rw [← Finset.sum_subset h1 fun d _ hd => by rw [notMem_support_iff.1 hd, zero_mul]]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h H hH φ hφ
      rw [← hsum A H hH φ]
      exact hφ _ (h H hH)
    · intro h H hH
      by_contra hn
      obtain ⟨φ, hφ, hφL⟩ := Submodule.exists_le_ker_of_notMem hn
      exact hφ ((hsum A H hH φ).trans (h H hH φ fun G hG => hφL hG))
  rw [key]
  refine isClosed_biInter fun H _ => isClosed_biInter fun φ _ => isClosed_eq ?_ continuous_const
  exact continuous_finsetSum _ fun d _ => (continuous_coeff_subT H d).mul continuous_const

/-- a diagonal substitution multiplies the coefficients by characters -/
theorem coeff_subT_diagonal (t : Fin m → ℂ) (H : MvPolynomial (Fin m) ℂ) (d : Fin m →₀ ℕ) :
    cf d (subT (diagonal t) H) = (∏ i, t i ^ d i) * cf d H := by
  classical
  have h1 : ∀ e : Fin m →₀ ℕ, ∀ c : ℂ, subT (diagonal t) (monomial e c) = monomial e ((∏ i, t i ^ e i) * c) := by
    intro e c
    have hX : ∀ k, (∑ j, C (diagonal t j k) * X j : MvPolynomial (Fin m) ℂ) = C (t k) * X k := fun k => by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [diagonal_apply_ne _ hj]
      · simp
    rw [subT, aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp only [hX, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]
    ring
  induction H using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [h1, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply,
      hp, hq, mul_add]

/-- two exponents of the same degree are separated by a diagonal matrix of `SU(m)` -/
theorem exists_separating {d d' : Fin m →₀ ℕ} (hne : d ≠ d') (hdeg : ∑ i, d i = ∑ i, d' i) :
    ∃ t : Fin m → ℂ, diagonal t ∈ specialUnitaryGroup (Fin m) ℂ ∧ ∏ i, t i ^ d i ≠ ∏ i, t i ^ d' i := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, (d i : ℤ) - d' i ≠ d j - d' j := by
    by_contra! h
    refine hne (Finsupp.ext fun i => ?_)
    have h1 : ∑ j, ((d j : ℤ) - d' j) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]; exact_mod_cast hdeg
    rw [Finset.sum_congr rfl fun j _ => h j i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_eq_zero] at h1
    have hm : (m : ℤ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
    have := h1.resolve_left hm
    omega
  have hne' : i ≠ j := fun h => hij (by rw [h])
  set n : ℤ := (d i - d' i) - (d j - d' j) with hn
  have hn0 : n ≠ 0 := sub_ne_zero.2 hij
  set z : ℂ := Complex.exp ((Real.pi / n : ℝ) * Complex.I) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hzn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hzz : z ^ n = -1 := by
    rw [hz, ← Complex.exp_intCast_mul, ← Complex.exp_pi_mul_I]
    congr 1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    push_cast
    field_simp
  let t : Fin m → ℂ := Function.update (Function.update 1 i z) j z⁻¹
  have ht : ∀ e : Fin m → ℕ, ∏ k, t k ^ e k = z ^ e i * z⁻¹ ^ e j := fun e => by
    have h1 : ∀ k ∉ ({i, j} : Finset (Fin m)), t k ^ e k = 1 := fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [t, hk.1, hk.2]
    rw [← Finset.prod_subset (Finset.subset_univ {i, j}) fun k _ hk => h1 k hk, Finset.prod_pair hne']
    simp [t, hne']
  refine ⟨t, ?_, fun h => ?_⟩
  · rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, det_diagonal, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal]
    constructor
    · rw [← diagonal_one]
      congr 1
      funext k
      have hk : ‖t k‖ = 1 := by
        by_cases h1 : k = j
        · subst h1; simp [t, hzn]
        · by_cases h2 : k = i
          · subst h2; simp [t, h1, hzn]
          · simp [t, h1, h2]
      rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hk]
      simp
    · have := ht fun _ => 1
      simp only [pow_one] at this
      rw [this, mul_inv_cancel₀ hz0]
  · rw [ht, ht] at h
    have h2 : z ^ n = 1 := by
      rw [hn, zpow_sub₀ hz0, zpow_sub₀ hz0, zpow_sub₀ hz0]
      simp only [zpow_natCast]
      rw [inv_pow, inv_pow] at h
      have a1 := pow_ne_zero (d i) hz0
      have a2 := pow_ne_zero (d' i) hz0
      have a3 := pow_ne_zero (d j) hz0
      have a4 := pow_ne_zero (d' j) hz0
      field_simp at h ⊢
      linear_combination h
    rw [hzz] at h2
    norm_num at h2

/-- **an `SU(m)`-invariant space of forms contains the monomials of its elements** -/
theorem monomial_mem {b : ℕ} {L : Submodule ℂ (MvPolynomial (Fin m) ℂ)} (hL : ∀ H ∈ L, H.IsHomogeneous b)
    (hSU : ∀ g ∈ specialUnitaryGroup (Fin m) ℂ, ∀ H ∈ L, subT g H ∈ L) {d : Fin m →₀ ℕ} :
    ∀ (n : ℕ) (H : MvPolynomial (Fin m) ℂ), H.support.card ≤ n → H ∈ L → cf d H ≠ 0 → monomial d 1 ∈ L := by
  classical
  intro n
  induction n with
  | zero =>
    intro H hn _ hd
    have : H = 0 := support_eq_empty.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hn))
    simp [this] at hd
  | succ n ih =>
    intro H hn hH hd
    by_cases hs : ∃ d' ∈ H.support, d' ≠ d
    · obtain ⟨d', hd', hne⟩ := hs
      have hdeg : ∀ e ∈ H.support, ∑ i, e i = b := fun e he =>
        deg_sum (hL H hH) he
      obtain ⟨t, ht, htne⟩ := exists_separating (Ne.symm hne)
        ((hdeg d (mem_support_iff.2 hd)).trans (hdeg d' hd').symm)
      let G := subT (diagonal t) H - (∏ i, t i ^ d' i) • H
      have hG : ∀ e, cf e G = ((∏ i, t i ^ e i) - ∏ i, t i ^ d' i) * cf e H := fun e => by
        simp only [G, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, sub_apply, smul_apply,
          coeff_subT_diagonal, smul_eq_mul, sub_mul]
      refine ih G ?_ (L.sub_mem (hSU _ ht H hH) (L.smul_mem _ hH)) ?_
      · have h1 : G.support ⊆ H.support.erase d' := fun e he => by
          rw [mem_support_iff, hG] at he
          rw [Finset.mem_erase, mem_support_iff]
          exact ⟨fun h => he (by rw [h, sub_self, zero_mul]), right_ne_zero_of_mul he⟩
        have h2 := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem hd'] at h2
        omega
      · rw [hG]
        exact mul_ne_zero (sub_ne_zero.2 htne) hd
    · push Not at hs
      have h1 : H = monomial d (cf d H) := by
        ext e
        rw [coeff_monomial]
        split_ifs with h
        · rw [h]
        · by_contra h2
          exact h (hs e (mem_support_iff.2 h2))
      have h2 := L.smul_mem (cf d H)⁻¹ hH
      rw [h1, smul_monomial, smul_eq_mul, coeff_monomial, ite_eq_left rfl, inv_mul_cancel₀ hd] at h2
      exact h2

/-- `SU(m)` is stable under transposition -/
theorem transpose_mem_SU {g : Matrix (Fin m) (Fin m) ℂ} (hg : g ∈ specialUnitaryGroup (Fin m) ℂ) :
    gᵀ ∈ specialUnitaryGroup (Fin m) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff'] at hg
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, det_transpose]
  refine ⟨?_, hg.2⟩
  have h := congrArg Matrix.transpose hg.1
  rw [transpose_mul, transpose_one] at h
  exact h

/-- a nonzero form does not vanish at some unit vector -/
theorem exists_unit {b : ℕ} (o : Fin m) {H : MvPolynomial (Fin m) ℂ} (hH : H.IsHomogeneous b) (h0 : H ≠ 0) :
    ∃ a : Fin m → ℂ, star a ⬝ᵥ a = 1 ∧ eval a H ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, eval a (H * X o) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero h0 (X_ne_zero o) (MvPolynomial.funext fun x => by rw [h x, map_zero])
  rw [map_mul, eval_X] at ha
  have hs : star a ⬝ᵥ a = ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
  have hpos : 0 < ∑ i, ‖a i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ => by positivity)
      ⟨o, Finset.mem_univ o, by have := norm_pos_iff.2 (right_ne_zero_of_mul ha); positivity⟩
  set r : ℝ := Real.sqrt (∑ i, ‖a i‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hrc : ((r : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hr.ne')
  refine ⟨(r : ℂ)⁻¹ • a, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hs, ← Real.sq_sqrt hpos.le]
    change star ((r : ℂ)⁻¹) * ((r : ℂ)⁻¹ * ((r ^ 2 : ℝ) : ℂ)) = 1
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp
  · rw [show eval ((r : ℂ)⁻¹ • a) H = ((r : ℂ)⁻¹) ^ b * eval a H from ?_]
    · exact mul_ne_zero (pow_ne_zero _ hrc) (left_ne_zero_of_mul ha)
    · rw [eval_eq', eval_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [deg_sum hH hd]
      ring

/-- the value at `e_o` is the coefficient of `y_o^b` -/
theorem coeff_ne_of_eval {b : ℕ} (o : Fin m) {H : MvPolynomial (Fin m) ℂ} (hH : H.IsHomogeneous b)
    (h : eval (Pi.single o 1) H ≠ 0) : cf (Finsupp.single o b) H ≠ 0 := by
  classical
  intro h0
  refine h ?_
  rw [eval_eq']
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases hk : ∃ k, k ≠ o ∧ d k ≠ 0
  · obtain ⟨k, hk1, hk2⟩ := hk
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [Pi.single_eq_of_ne hk1, zero_pow hk2]), mul_zero]
  · push Not at hk
    have h1 := deg_sum hH hd
    rw [Finset.sum_eq_single o (fun k _ hk1 => hk k hk1) (by simp)] at h1
    have h2 : d = Finsupp.single o b := by
      ext k
      by_cases hk1 : k = o
      · subst hk1; simp [h1]
      · rw [hk k hk1, Finsupp.single_eq_of_ne hk1]
    rw [h2, h0, zero_mul]

/-- **`Sym^b` is irreducible under `SU(m)`** -/
theorem full_of_SU (hm : 2 ≤ m) (htr : ∀ y w : Fin m → ℂ, star y ⬝ᵥ y = 1 → star w ⬝ᵥ w = 1 →
      ∃ h ∈ specialUnitaryGroup (Fin m) ℂ, h *ᵥ y = w)
    {b : ℕ} {L : Submodule ℂ (MvPolynomial (Fin m) ℂ)} (hL : ∀ H ∈ L, H.IsHomogeneous b)
    (hSU : ∀ g ∈ specialUnitaryGroup (Fin m) ℂ, ∀ H ∈ L, subT g H ∈ L) (h0 : L ≠ ⊥)
    {H : MvPolynomial (Fin m) ℂ} (hH : H.IsHomogeneous b) : H ∈ L := by
  classical
  let o : Fin m := ⟨0, by omega⟩
  have he : star (Pi.single o 1 : Fin m → ℂ) ⬝ᵥ Pi.single o 1 = 1 := by simp
  -- `y_o^b ∈ L`
  have h1 : monomial (Finsupp.single o b) (1 : ℂ) ∈ L := by
    obtain ⟨G, hG, hG0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨a, ha, haG⟩ := exists_unit o (hL G hG) hG0
    obtain ⟨g, hg, hga⟩ := htr _ _ he ha
    have h2 := hSU _ (transpose_mem_SU hg) G hG
    refine monomial_mem hL hSU _ _ le_rfl h2 (coeff_ne_of_eval o (hL _ h2) ?_)
    have h3 : eval (Pi.single o 1) (subT gᵀ G) = eval a G := by
      rw [eval_subT, ← hga]
      rfl
    rwa [h3]
  -- every monomial is in `L`
  have h4 : ∀ d : Fin m →₀ ℕ, ∑ i, d i = b → monomial d (1 : ℂ) ∈ L := fun d hd => by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    set r : ℝ := Real.sqrt m
    have hr : 0 < r := Real.sqrt_pos.2 hmpos
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hu : star (fun _ : Fin m => (r : ℂ)⁻¹) ⬝ᵥ (fun _ => (r : ℂ)⁻¹) = 1 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, map_inv₀, Complex.conj_ofReal, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (r : ℂ) * r = m := by exact_mod_cast Real.mul_self_sqrt hmpos.le
      field_simp
      rw [pow_two, this]
    obtain ⟨g, hg, hga⟩ := htr _ _ he hu
    refine monomial_mem hL hSU _ _ le_rfl (hSU g hg _ h1) ?_
    have h5 : subT g (monomial (Finsupp.single o b) 1) = (∑ i, (r : ℂ)⁻¹ • X i : MvPolynomial (Fin m) ℂ) ^ b := by
      rw [← X_pow_eq_monomial, map_pow, subT, aeval_X]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h6 := congrFun hga j
      rw [mulVec_single_one] at h6
      rw [smul_eq_C_mul, ← h6]
      rfl
    rw [h5, coeff_linearCombination_X_pow_of_fintype (fun _ : Fin m => (r : ℂ)⁻¹), ite_eq_left]
    · refine mul_ne_zero ?_ ?_
      · exact_mod_cast (Nat.pos_of_ne_zero fun h => by
          have h7 := Nat.multinomial_spec d.support d
          rw [show Nat.multinomial d.support d = 0 from h, mul_zero] at h7
          exact Nat.factorial_ne_zero _ h7.symm).ne'
      · exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (inv_ne_zero hrc)
    · rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact hd
  rw [H.as_sum]
  refine L.sum_mem fun d hd => ?_
  have h7 := L.smul_mem (cf d H) (h4 d (deg_sum hH hd))
  rwa [smul_monomial, smul_eq_mul, mul_one] at h7

end AlgBranch

end S45

end Circle
