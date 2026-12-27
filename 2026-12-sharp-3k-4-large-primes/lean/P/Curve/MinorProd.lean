import P.Curve.SymSpec
import P.Poly.GenericRank

/-!
# Products of the maximal minors at the roots (for `MonodromyTransfer`)

For `E : Fin n → A[X]` and variables `Y₁,…,Y_N`: `minorPoly E g = det (E_i(Y_{g j}))` for an injective
`g : Fin n ↪ Fin N`; `prodMinor E = ∏_g minorPoly E g` and the coefficients of `charMinor E = ∏_g (Z − minorPoly E g)`
are symmetric in `Y`. A matrix `N × n` over a field whose maximal row minors all vanish kills a nonzero vector
(`exists_mulVec_eq_zero_of_minors`).
-/

open MvPolynomial Polynomial Matrix

namespace CirclePlan.Curve

variable {A : Type*} [CommRing A] {n N : ℕ}

/-- `det (E_i(Y_{g j}))` -/
noncomputable def minorPoly (E : Fin n → A[X]) (g : Fin n ↪ Fin N) : MvPolynomial (Fin N) A :=
  (Matrix.of fun j i => Polynomial.aeval (MvPolynomial.X (g j) : MvPolynomial (Fin N) A) (E i)).det

/-- `∏_g det (E_i(Y_{g j}))` -/
noncomputable def prodMinor (E : Fin n → A[X]) : MvPolynomial (Fin N) A := ∏ g : Fin n ↪ Fin N, minorPoly E g

/-- `∏_g (Z − det (E_i(Y_{g j})))` -/
noncomputable def charMinor (E : Fin n → A[X]) : (MvPolynomial (Fin N) A)[X] :=
  ∏ g : Fin n ↪ Fin N, (Polynomial.X - Polynomial.C (minorPoly E g))

theorem rename_minorPoly (E : Fin n → A[X]) (π : Equiv.Perm (Fin N)) (g : Fin n ↪ Fin N) :
    rename π (minorPoly E g) = minorPoly E (g.trans π.toEmbedding) := by
  rw [minorPoly, minorPoly, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext j i
  simp

/-- `g ↦ g ∘ π` permutes the embeddings -/
def embPerm (π : Equiv.Perm (Fin N)) : (Fin n ↪ Fin N) ≃ (Fin n ↪ Fin N) :=
  Equiv.embeddingCongr (Equiv.refl _) π

theorem embPerm_apply (π : Equiv.Perm (Fin N)) (g : Fin n ↪ Fin N) :
    embPerm π g = g.trans π.toEmbedding := by
  ext j; rfl

theorem prodMinor_isSymmetric (E : Fin n → A[X]) : (prodMinor (N := N) E).IsSymmetric := by
  intro π
  rw [prodMinor, map_prod]
  simp_rw [rename_minorPoly]
  exact Fintype.prod_equiv (embPerm π) _ _ (fun g => by rw [embPerm_apply])

theorem charMinor_coeff_isSymmetric (E : Fin n → A[X]) (k : ℕ) :
    ((charMinor (N := N) E).coeff k).IsSymmetric := by
  intro π
  have h : (charMinor (N := N) E).map (rename π).toRingHom = charMinor E := by
    rw [charMinor, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, rename_minorPoly]
    exact Fintype.prod_equiv (embPerm π) _ _ (fun g => by rw [embPerm_apply])
  have := congrArg (fun p : (MvPolynomial (Fin N) A)[X] => p.coeff k) h
  simp only [Polynomial.coeff_map] at this
  exact this

variable {L : Type*} [Field L]

theorem eval₂_minorPoly (φ : A →+* L) (y : Fin N → L) (E : Fin n → A[X]) (g : Fin n ↪ Fin N) :
    MvPolynomial.eval₂ φ y (minorPoly E g) = (Matrix.of fun j i => (E i).eval₂ φ (y (g j))).det := by
  rw [minorPoly, ← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
  congr 1
  ext j i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.aeval_def]
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval₂Hom φ y).comp (algebraMap A (MvPolynomial (Fin N) A)) = φ := by
    ext a; simp [MvPolynomial.algebraMap_eq]
  rw [hc, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

theorem eval₂_prodMinor (φ : A →+* L) (y : Fin N → L) (E : Fin n → A[X]) :
    MvPolynomial.eval₂ φ y (prodMinor E) =
      ∏ g : Fin n ↪ Fin N, (Matrix.of fun j i => (E i).eval₂ φ (y (g j))).det := by
  rw [prodMinor, ← MvPolynomial.coe_eval₂Hom, map_prod]
  simp only [MvPolynomial.coe_eval₂Hom, eval₂_minorPoly]

theorem map_charMinor (φ : A →+* L) (y : Fin N → L) (E : Fin n → A[X]) :
    (charMinor (N := N) E).map (MvPolynomial.eval₂Hom φ y) =
      ∏ g : Fin n ↪ Fin N, (Polynomial.X - Polynomial.C
        (Matrix.of fun j i => (E i).eval₂ φ (y (g j))).det) := by
  rw [charMinor, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, MvPolynomial.coe_eval₂Hom,
    eval₂_minorPoly]

/-- maximal row minors all zero ⇒ a nonzero kernel vector -/
theorem exists_mulVec_eq_zero_of_minors (M : Matrix (Fin N) (Fin n) L)
    (h : ∀ g : Fin n ↪ Fin N, (M.submatrix g id).det = 0) : ∃ c : Fin n → L, c ≠ 0 ∧ M *ᵥ c = 0 := by
  by_contra hc
  push Not at hc
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc0
    by_contra hne
    exact hc c hne hc0
  have hrank : M.rank = n := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have key : ∀ k (r : Fin k → Fin N) (c : Fin k → Fin n), k = n → (M.submatrix r c).det ≠ 0 → False := by
    intro k r c hk hdet
    subst hk
    have hr : Function.Injective r := fun i j hij => by
      by_contra hne
      exact hdet (Matrix.det_zero_of_row_eq hne (by ext l; simp [hij]))
    have hc : Function.Injective c := fun i j hij => by
      by_contra hne
      exact hdet (Matrix.det_zero_of_column_eq hne (by intro l; simp [hij]))
    set σ := Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc)
    have h1 : M.submatrix r c = (M.submatrix (⟨r, hr⟩ : Fin k ↪ Fin N) id).submatrix id σ := by
      ext i j; rfl
    rw [h1, Matrix.det_permute', h ⟨r, hr⟩, mul_zero] at hdet
    exact hdet rfl
  obtain ⟨r, c, hdet⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero M
  exact key _ r c hrank hdet

end CirclePlan.Curve
