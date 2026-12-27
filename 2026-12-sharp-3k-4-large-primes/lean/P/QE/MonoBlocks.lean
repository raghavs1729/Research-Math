import P.Curve.MonoTransfer
import P.Fuchs.GenRank

/-!
# QE/MonoBlocks — transfer of row independence between sets of roots with the same phase counts,
from a Galois group containing the product of the symmetric groups of the phases

`A = ℂ[ξ]`, `K = ℂ(ξ)`. Phases `P₀ j ∈ A[X]` (`j < d`), `p₀ = ∏ P₀ j` separable over `K`, rows `E : ι → A[X]`.
`BlockGalois P₀`: the Galois group of `p₀` over `K` moves any injective tuple of roots to any other injective tuple
of roots with the same phases (i.e. it contains the product of the symmetric groups of the phases).

**`phase_transfer`**: for generic `ξ ∈ ℂ^τ`, if `S, S'` are finite sets of roots of the phases `P₀ j(ξ)` with the
same number of points in each phase, the rows `t ↦ (E_i(ξ)(t))_i` are independent on `S` iff on `S'`.

This is the algebraic form of the deck-transformation step of the source (paper part w3-roots, proof of
`lem:w3-unmarked`: "every other choice with the same numbers `c_l` is its image under a deck transformation").
It generalizes `CirclePlan.Curve.monodromyTransfer_of_fullGalois` (one phase, full symmetric group,
square choices) to several phases and any number of rows.

Proof: for a pattern `ph : Fin n → Fin d` of phases, the weights `w_g = ∏_k ∏_{i ≠ ph k} P₀ i(Y_{g k})` detect the
tuples `g` of roots with the pattern. At the generic point either every tuple with the pattern has a nonzero
`n`-minor of rows or none has (Galois). The numbers of zeros of the families `w_g`, `w_g · h_g`
(`h_g = Σ_c u₀^{code c} det_{g,c}`) and `w_g · det_{g,c}` are symmetric functions of all roots of `p₀`, so they
specialize (`count_spec`, via `exists_spec`, the fundamental theorem on symmetric polynomials); equality of
counts forces the same dichotomy at generic `ξ`.
-/

open Polynomial Matrix

noncomputable section

namespace Circle.QE

open CirclePlan.Curve
open scoped Classical

/-! ### counting zeros through the coefficients of `∏ (Z − c_k)` -/

section CountCoeff

variable {F : Type*} [Field F] {κ : Type*} [Fintype κ]

theorem prod_X_sub_C_coeff (c : κ → F) :
    (∀ j < (Finset.univ.filter fun k => c k = 0).card, (∏ k, (X - C (c k))).coeff j = 0) ∧
      (∏ k, (X - C (c k))).coeff (Finset.univ.filter fun k => c k = 0).card ≠ 0 := by
  classical
  set Z := Finset.univ.filter fun k => c k = 0
  have hsplit : ∏ k, (X - C (c k)) = X ^ Z.card * ∏ k ∈ Finset.univ.filter (fun k => c k ≠ 0), (X - C (c k)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => c k = 0)]
    congr 1
    rw [Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2, C_0, sub_zero]]
    simp [Z]
  rw [hsplit]
  refine ⟨fun j hj => by rw [coeff_X_pow_mul', if_neg (by omega)], ?_⟩
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
  simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
  exact (Finset.mem_filter.1 hk).2

theorem count_eq_of_coeff (c : κ → F) (m : ℕ) (hlt : ∀ j < m, (∏ k, (X - C (c k))).coeff j = 0)
    (hm : (∏ k, (X - C (c k))).coeff m ≠ 0) : (Finset.univ.filter fun k => c k = 0).card = m := by
  obtain ⟨h1, h2⟩ := prod_X_sub_C_coeff c
  rcases lt_trichotomy (Finset.univ.filter fun k => c k = 0).card m with h | h | h
  · exact absurd (hlt _ h) h2
  · exact h
  · exact absurd (h1 m h) hm

end CountCoeff

/-! ### symmetric families and their characteristic polynomial -/

section Sym

variable {R : Type*} [CommRing R] {N : ℕ} {κ : Type*} [Fintype κ]

theorem charPoly_coeff_isSymmetric (q : κ → MvPolynomial (Fin N) R)
    (act : Equiv.Perm (Fin N) → κ ≃ κ) (hact : ∀ (π : Equiv.Perm (Fin N)) k, MvPolynomial.rename π (q k) = q (act π k)) (j : ℕ) :
    ((∏ k, (X - C (q k))).coeff j).IsSymmetric := by
  intro π
  have h : (∏ k, (X - C (q k))).map (MvPolynomial.rename π).toRingHom = ∏ k, (X - C (q k)) := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, hact]
    exact Fintype.prod_equiv (act π) _ _ (fun k => rfl)
  have := congrArg (fun p : (MvPolynomial (Fin N) R)[X] => p.coeff j) h
  simp only [Polynomial.coeff_map] at this
  exact this

theorem eval₂_charPoly_coeff {L : Type*} [Field L] (φ : R →+* L) (w : Fin N → L)
    (q : κ → MvPolynomial (Fin N) R) (j : ℕ) :
    MvPolynomial.eval₂ φ w ((∏ k, (X - C (q k))).coeff j) =
      (∏ k, (X - C (MvPolynomial.eval₂ φ w (q k)))).coeff j := by
  rw [← MvPolynomial.coe_eval₂Hom, ← Polynomial.coeff_map, Polynomial.map_prod]
  simp

end Sym

variable {τ : Type}

/-- **the number of zeros of a symmetric family specializes** -/
theorem count_spec (P₀ : (MvPolynomial τ ℂ)[X]) {L : Type} [Field L]
    (φΩ : MvPolynomial τ ℂ →+* L) (hφΩ : Function.Injective φΩ) (hlc : φΩ P₀.leadingCoeff ≠ 0)
    (y : Fin P₀.natDegree → L) (hy : Finset.univ.val.map y = (P₀.map φΩ).roots)
    {κ : Type} [Fintype κ] (q : κ → MvPolynomial (Fin P₀.natDegree) (MvPolynomial τ ℂ))
    (act : Equiv.Perm (Fin P₀.natDegree) → κ ≃ κ)
    (hact : ∀ (π : Equiv.Perm (Fin P₀.natDegree)) k, MvPolynomial.rename π (q k) = q (act π k)) :
    ∃ g₁ : MvPolynomial τ ℂ, g₁ ≠ 0 ∧ ∀ ξ, MvPolynomial.eval ξ g₁ ≠ 0 →
      MvPolynomial.eval ξ P₀.leadingCoeff ≠ 0 → ∀ z : Fin P₀.natDegree → ℂ,
        Finset.univ.val.map z = (P₀.map (MvPolynomial.eval ξ)).roots →
        (Finset.univ.filter fun k => MvPolynomial.eval₂ (MvPolynomial.eval ξ) z (q k) = 0).card =
          (Finset.univ.filter fun k => MvPolynomial.eval₂ φΩ y (q k) = 0).card := by
  classical
  set m := (Finset.univ.filter fun k => MvPolynomial.eval₂ φΩ y (q k) = 0).card
  have hspec := fun j => exists_spec P₀ (charPoly_coeff_isSymmetric q act hact j)
  choose D T hT using hspec
  obtain ⟨hgen0, hgenm⟩ := prod_X_sub_C_coeff fun k => MvPolynomial.eval₂ φΩ y (q k)
  have hT0 : ∀ j < m, T j = 0 := by
    intro j hj
    have h := hT j L φΩ hlc y hy
    rw [eval₂_charPoly_coeff, hgen0 j hj, mul_zero] at h
    exact hφΩ (by rw [h, map_zero])
  have hTm : T m ≠ 0 := by
    intro h0
    have h := hT m L φΩ hlc y hy
    rw [eval₂_charPoly_coeff, h0, map_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ hlc) hgenm) h.symm
  refine ⟨T m, hTm, fun ξ hξ hlcξ z hz => ?_⟩
  refine count_eq_of_coeff _ m (fun j hj => ?_) ?_
  · have h := hT j ℂ (MvPolynomial.eval ξ) hlcξ z hz
    rw [hT0 j hj, map_zero, eval₂_charPoly_coeff] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ hlcξ)
  · have h := hT m ℂ (MvPolynomial.eval ξ) hlcξ z hz
    rw [eval₂_charPoly_coeff] at h
    intro h0
    rw [h0, mul_zero] at h
    exact hξ h

/-! ### evaluation of `P(Y_i)` -/

theorem eval₂_aeval_X {A L : Type*} [CommRing A] [CommRing L] {N : ℕ} (φ : A →+* L) (w : Fin N → L)
    (P : A[X]) (i : Fin N) :
    MvPolynomial.eval₂ φ w (aeval (MvPolynomial.X i : MvPolynomial (Fin N) A) P) = P.eval₂ φ (w i) := by
  rw [aeval_def, ← MvPolynomial.coe_eval₂Hom, Polynomial.hom_eval₂]
  congr 1
  · ext a; simp
  · simp

theorem rename_aeval_X {A : Type*} [CommRing A] {N : ℕ} (π : Equiv.Perm (Fin N)) (P : A[X]) (i : Fin N) :
    MvPolynomial.rename π (aeval (MvPolynomial.X i : MvPolynomial (Fin N) A) P) =
      aeval (MvPolynomial.X (π i) : MvPolynomial (Fin N) A) P := by
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]

/-! ### rows and minors -/

theorem rows_indep_of_minor {F ι : Type*} [Field F] [Fintype ι] {n : ℕ} (M : Matrix (Fin n) ι F)
    (c : Fin n → ι) (h : (M.submatrix id c).det ≠ 0) : LinearIndependent F (fun k => M k) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hv : Matrix.vecMul a (M.submatrix id c) = 0 := by
    funext l
    have := congrFun ha (c l)
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
  have := Matrix.eq_zero_of_vecMul_eq_zero h hv
  exact fun k => congrFun this k

theorem minor_of_rows_indep {F ι : Type*} [Field F] [Fintype ι] {n : ℕ} (M : Matrix (Fin n) ι F)
    (h : LinearIndependent F (fun k => M k)) : ∃ c : Fin n → ι, (M.submatrix id c).det ≠ 0 := by
  classical
  have hrank : M.rank = n := by
    rw [← Matrix.finrank_span_range_row]
    exact (finrank_span_eq_card h).trans (Fintype.card_fin n)
  obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero M n hrank.ge
  have hr : Function.Injective r := fun i j hij => by
    by_contra hne
    exact hrc (Matrix.det_zero_of_row_eq hne (by ext l; simp [hij]))
  set σ := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
  refine ⟨c, fun h0 => hrc ?_⟩
  have h1 : M.submatrix r c = (M.submatrix id c).submatrix σ id := by ext i j; rfl
  rw [h1, Matrix.det_permute, h0, mul_zero]

/-! ### roots of the phases under a specialization -/

section Roots

variable {d : ℕ} {F : Type*} [Field F] (P₀ : Fin d → (MvPolynomial τ ℂ)[X])

/-- an enumeration of the roots of `∏ P₀ j` under `φ`: the phases are disjoint -/
theorem phases_disjoint (φ : MvPolynomial τ ℂ →+* F) (hlc : φ (∏ j, P₀ j).leadingCoeff ≠ 0)
    (w : Fin (∏ j, P₀ j).natDegree → F) (hw : Function.Injective w)
    (hwr : Finset.univ.val.map w = ((∏ j, P₀ j).map φ).roots) {t : F} {j j' : Fin d} (hjj : j ≠ j')
    (hj : ((P₀ j).map φ).IsRoot t) : ¬ ((P₀ j').map φ).IsRoot t := by
  classical
  intro hj'
  have hne : ((∏ j, P₀ j).map φ) ≠ 0 := fun h => by
    have := congrArg leadingCoeff h
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc, leadingCoeff_zero] at this
    exact hlc this
  have hprod : (∏ j, P₀ j).map φ = ∏ j, (P₀ j).map φ := Polynomial.map_prod _ _ _
  have hne' : ∀ j ∈ Finset.univ, (P₀ j).map φ ≠ 0 := fun j _ h => by
    apply hne; rw [hprod]; exact Finset.prod_eq_zero (Finset.mem_univ j) h
  have hroots : ((∏ j, P₀ j).map φ).roots = Finset.univ.val.bind fun j => ((P₀ j).map φ).roots := by
    rw [hprod, Polynomial.roots_prod _ _ (by rw [← hprod]; exact hne)]
  have hnd : (((∏ j, P₀ j).map φ).roots).Nodup := by
    rw [← hwr]; exact Multiset.Nodup.map hw Finset.univ.nodup
  have h1 : 1 ≤ ((P₀ j).map φ).roots.count t :=
    Multiset.one_le_count_iff_mem.2 ((mem_roots (hne' j (Finset.mem_univ _))).2 hj)
  have h2 : 1 ≤ ((P₀ j').map φ).roots.count t :=
    Multiset.one_le_count_iff_mem.2 ((mem_roots (hne' j' (Finset.mem_univ _))).2 hj')
  have h3 : ((∏ j, P₀ j).map φ).roots.count t ≤ 1 := Multiset.nodup_iff_count_le_one.1 hnd t
  rw [hroots, Multiset.count_bind] at h3
  have h4 : ((P₀ j).map φ).roots.count t + ((P₀ j').map φ).roots.count t ≤
      ∑ x, ((P₀ x).map φ).roots.count t := by
    rw [← Finset.sum_pair (f := fun x => ((P₀ x).map φ).roots.count t) hjj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h5 : (Multiset.map (fun x => ((P₀ x).map φ).roots.count t) Finset.univ.val).sum =
      ∑ x, ((P₀ x).map φ).roots.count t := rfl
  omega

/-- a root of a phase is one of the enumerated roots -/
theorem root_mem_enum (φ : MvPolynomial τ ℂ →+* F) (hlc : φ (∏ j, P₀ j).leadingCoeff ≠ 0)
    (w : Fin (∏ j, P₀ j).natDegree → F)
    (hwr : Finset.univ.val.map w = ((∏ j, P₀ j).map φ).roots) {t : F} {j : Fin d}
    (hj : ((P₀ j).map φ).IsRoot t) : ∃ i, w i = t := by
  classical
  have hne : ((∏ j, P₀ j).map φ) ≠ 0 := fun h => by
    have := congrArg leadingCoeff h
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc, leadingCoeff_zero] at this
    exact hlc this
  have hmem : t ∈ ((∏ j, P₀ j).map φ).roots := by
    rw [mem_roots hne, IsRoot, Polynomial.map_prod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw [← hwr] at hmem
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hmem
  exact ⟨i, hi⟩

/-- an enumerated root is a root of some phase -/
theorem enum_mem_phase (φ : MvPolynomial τ ℂ →+* F) (hlc : φ (∏ j, P₀ j).leadingCoeff ≠ 0)
    (w : Fin (∏ j, P₀ j).natDegree → F)
    (hwr : Finset.univ.val.map w = ((∏ j, P₀ j).map φ).roots) (i : Fin (∏ j, P₀ j).natDegree) :
    ∃ j, ((P₀ j).map φ).IsRoot (w i) := by
  classical
  have hne : ((∏ j, P₀ j).map φ) ≠ 0 := fun h => by
    have := congrArg leadingCoeff h
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc, leadingCoeff_zero] at this
    exact hlc this
  have hmem : w i ∈ ((∏ j, P₀ j).map φ).roots := by
    rw [← hwr]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  rw [mem_roots hne, IsRoot, Polynomial.map_prod, eval_prod] at hmem
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hmem
  exact ⟨j, hj⟩

end Roots

end Circle.QE
