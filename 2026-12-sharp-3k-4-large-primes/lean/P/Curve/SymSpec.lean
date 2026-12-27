import P.Curve.Library

/-!
# Specializing symmetric functions of the roots (for `MonodromyTransfer`, the width argument B5.5)

`P₀ ∈ A[X]` of degree `N`, leading coefficient `lc`. For a symmetric `S ∈ A[Y₁,…,Y_N]` there is `T ∈ A` and
`D` with `φ(T) = φ(lc)^D · S(y₁,…,y_N)` for **every** ring map `φ : A → L` into a field with `φ(lc) ≠ 0`
for which `P₀` splits, `y` any enumeration of the roots (`exists_spec`). Proof: `S = s(e₁,…,e_N)`
(mathlib's fundamental theorem, `esymmAlgHom_fin_bijective`), Vieta for the monic `φ(P₀)/φ(lc)`
(`coeff_eq_esymm_roots_of_card`), and clearing the powers of `φ(lc)` monomial by monomial.
-/

open MvPolynomial Polynomial

namespace CirclePlan.Curve

variable {A : Type*} [CommRing A] {L : Type*} [Field L]

/-- `e_k(y)` from the coefficients of a monic split polynomial (Vieta) -/
theorem eval₂_esymm_of_roots (φ : A →+* L) {N : ℕ} (q : L[X]) (hm : q.Monic) (hN : q.natDegree = N)
    (hsplit : Multiset.card q.roots = N) (y : Fin N → L) (hy : Finset.univ.val.map y = q.roots)
    (k : ℕ) (hk : k ≤ N) :
    MvPolynomial.eval₂ φ y (esymm (Fin N) A k) = (-1) ^ k * q.coeff (N - k) := by
  let _ := φ.toAlgebra
  have h1 : MvPolynomial.eval₂ φ y (esymm (Fin N) A k) = (Finset.univ.val.map y).esymm k := by
    rw [← aeval_esymm_eq_multiset_esymm (Fin N) A k y, MvPolynomial.aeval_def]; rfl
  rw [h1, hy, Polynomial.coeff_eq_esymm_roots_of_card (by rw [hsplit, hN]) (by omega), hm.leadingCoeff,
    hN, Nat.sub_sub_self hk, one_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- the value of `s(e₁,…,e_N)` at the roots, from the coefficients -/
theorem eval₂_esymmAlgHom (φ : A →+* L) {N : ℕ} (q : L[X]) (hm : q.Monic) (hN : q.natDegree = N)
    (hsplit : Multiset.card q.roots = N) (y : Fin N → L) (hy : Finset.univ.val.map y = q.roots)
    (s : MvPolynomial (Fin N) A) :
    MvPolynomial.eval₂ φ y (aeval (fun i : Fin N => esymm (Fin N) A (i + 1)) s) =
      MvPolynomial.eval₂ φ (fun i : Fin N => (-1) ^ (i + 1 : ℕ) * q.coeff (N - (i + 1))) s := by
  rw [aeval_eq_bind₁, ← MvPolynomial.coe_eval₂Hom, eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom]
  congr 1
  funext i
  exact eval₂_esymm_of_roots φ q hm hN hsplit y hy _ i.2

/-- clearing denominators: `φ(lc)^D s(c/lc) = φ(T)` -/
theorem exists_homogenize {N : ℕ} (s : MvPolynomial (Fin N) A) (c : Fin N → A) (lc : A) :
    ∃ (D : ℕ) (T : A), ∀ (L : Type) [Field L] (φ : A →+* L), φ lc ≠ 0 →
      φ T = φ lc ^ D * MvPolynomial.eval₂ φ (fun i => φ (c i) * (φ lc)⁻¹) s := by
  classical
  refine ⟨s.totalDegree, ∑ d ∈ s.support, s.coeff d * lc ^ (s.totalDegree - d.degree) *
    ∏ i, c i ^ d i, fun L _ φ hφ => ?_⟩
  rw [MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hle : d.degree ≤ s.totalDegree := le_totalDegree hd
  simp only [map_mul, map_pow, map_prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hdeg : (∑ i, d i) = d.degree := (Finsupp.degree_eq_sum d).symm
  rw [hdeg]
  have : φ lc ^ s.totalDegree = φ lc ^ (s.totalDegree - d.degree) * φ lc ^ d.degree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [this, inv_pow]
  field_simp

/-- **specialization of a symmetric function of the roots** -/
theorem exists_spec (P₀ : A[X]) {S : MvPolynomial (Fin P₀.natDegree) A} (hS : S.IsSymmetric) :
    ∃ (D : ℕ) (T : A), ∀ (L : Type) [Field L] (φ : A →+* L), φ P₀.leadingCoeff ≠ 0 →
      ∀ y : Fin P₀.natDegree → L, Finset.univ.val.map y = (P₀.map φ).roots →
        φ T = φ P₀.leadingCoeff ^ D * MvPolynomial.eval₂ φ y S := by
  obtain ⟨s, hs⟩ := (esymmAlgHom_fin_bijective (R := A) P₀.natDegree).2
    ⟨S, (mem_symmetricSubalgebra S).mpr hS⟩
  have hSs : S = aeval (fun i : Fin P₀.natDegree => esymm (Fin P₀.natDegree) A (i + 1)) s := by
    rw [← esymmAlgHom_apply, hs]
  obtain ⟨D, T, hT⟩ := exists_homogenize s
    (fun i : Fin P₀.natDegree => (-1) ^ (i + 1 : ℕ) * P₀.coeff (P₀.natDegree - (i + 1))) P₀.leadingCoeff
  refine ⟨D, T, fun L _ φ hφ y hy => ?_⟩
  rw [hT L φ hφ]
  congr 1
  set q := Polynomial.C (φ P₀.leadingCoeff)⁻¹ * (P₀.map φ)
  have hdeg : (P₀.map φ).natDegree = P₀.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hφ
  have hlc : (P₀.map φ).leadingCoeff = φ P₀.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero φ hφ
  have hq0 : (φ P₀.leadingCoeff)⁻¹ ≠ 0 := inv_ne_zero hφ
  have hqm : q.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ hφ]
  have hqN : q.natDegree = P₀.natDegree := by rw [natDegree_C_mul hq0, hdeg]
  have hqr : q.roots = (P₀.map φ).roots := by rw [roots_C_mul _ hq0]
  have hcard : Multiset.card q.roots = P₀.natDegree := by
    rw [hqr, ← hy, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  rw [hSs, eval₂_esymmAlgHom φ q hqm hqN hcard y (hqr ▸ hy)]
  congr 1
  funext i
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

end CirclePlan.Curve
