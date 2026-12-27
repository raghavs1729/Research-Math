import P.QC.DegKernel
import P.Pfaffian.Square
import P.LibBundle.Minor

/-!
# QC/CP1Pf — the Pfaffian–Plücker library fact (`PfPluckerHyp` of `DegKernel.lean`)

For an alternating matrix `A` of rank `2r` on `p + 2r` indices and a basis `w` of its kernel, the Plücker
coordinates of `w` are, up to one constant `c ≠ 0` and a sign per coordinate, the Pfaffians of the complementary
principal submatrices.

Proof: rank factorization `A = B * C`; duality of maximal minors (`minor_dual`) gives
`det A_{Iᶜ} = g * (plk w I)^2` with one constant `g ≠ 0`; `pf^2 = det`.
-/

open Matrix

namespace Circle.QC

section aux

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

/-- a matrix with injective `mulVec` has a left inverse -/
theorem exists_leftInv_of_inj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n F) (h : ∀ v, M *ᵥ v = 0 → v = 0) : ∃ L : Matrix n m F, L * M = 1 := by
  have hk : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun v hv => h v hv
  obtain ⟨g, hg⟩ := M.mulVecLin.exists_leftInverse_of_injective hk
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin, LinearMap.toMatrix'_id] at this
  exact this

/-- rank factorization, with one-sided inverses of the factors -/
theorem exists_rank_fact {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) (q : ℕ)
    (h : A.rank = q) :
    ∃ (B : Matrix ι (Fin q) F) (C : Matrix (Fin q) ι F) (L : Matrix (Fin q) ι F) (R : Matrix ι (Fin q) F),
      B * C = A ∧ L * B = 1 ∧ C * R = 1 := by
  have hfr : Module.finrank F (LinearMap.range A.mulVecLin) = Module.finrank F (Fin q → F) := by
    rw [Module.finrank_fin_fun, ← h, Matrix.finrank_range_mulVecLin]
  let φ : LinearMap.range A.mulVecLin ≃ₗ[F] (Fin q → F) := LinearEquiv.ofFinrankEq _ _ hfr
  let f1 : (Fin q → F) →ₗ[F] (ι → F) := (LinearMap.range A.mulVecLin).subtype ∘ₗ φ.symm.toLinearMap
  let f2 : (ι → F) →ₗ[F] (Fin q → F) := φ.toLinearMap ∘ₗ A.mulVecLin.rangeRestrict
  have h12 : f1 ∘ₗ f2 = A.mulVecLin := by
    apply LinearMap.ext
    intro v
    simp [f1, f2]
  have hi : LinearMap.ker f1 = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (Submodule.injective_subtype _).comp φ.symm.injective
  have hs : LinearMap.range f2 = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact φ.surjective.comp A.mulVecLin.surjective_rangeRestrict
  obtain ⟨g1, hg1⟩ := f1.exists_leftInverse_of_injective hi
  obtain ⟨g2, hg2⟩ := f2.exists_rightInverse_of_surjective hs
  refine ⟨LinearMap.toMatrix' f1, LinearMap.toMatrix' f2, LinearMap.toMatrix' g1, LinearMap.toMatrix' g2,
    ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, h12, Matrix.toMatrix'_mulVecLin]
  · rw [← LinearMap.toMatrix'_comp, hg1, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hg2, LinearMap.toMatrix'_id]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ}

/-- duality of maximal minors -/
theorem minor_dual (W : Matrix (Fin p) ι F) (X : Matrix ι (Fin p) F) (B : Matrix ι (Fin q) F)
    (hWX : W * X = 1) (hWB : W * B = 0) (e : Fin p ⊕ Fin q ≃ ι) :
    (W.submatrix id (e ∘ Sum.inl)).det * ((fromCols X B).submatrix e id).det =
      (B.submatrix (e ∘ Sum.inr) id).det := by
  let E : Matrix (Fin q) ι F := Matrix.of fun k a => if a = e (Sum.inr k) then 1 else 0
  have hU : (fromRows W E).submatrix id e =
      fromBlocks (W.submatrix id (e ∘ Sum.inl)) (W.submatrix id (e ∘ Sum.inr)) 0 1 := by
    ext (i | i) (j | j)
    · simp
    · simp
    · simp [E]
    · simp [E, Matrix.one_apply, eq_comm]
  have hEB : E * B = B.submatrix (e ∘ Sum.inr) id := by
    ext k j
    simp [E, Matrix.mul_apply]
  have hmul : (fromRows W E).submatrix id e * (fromCols X B).submatrix e id =
      fromBlocks 1 0 (E * X) (B.submatrix (e ∘ Sum.inr) id) := by
    rw [Matrix.submatrix_mul_equiv, fromRows_mul_fromCols, hWX, hWB, hEB]
    simp
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hU, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, mul_one,
    one_mul] at hd
  exact hd

/-- `[X | B]` is invertible when `W X = 1`, `W B = 0`, `L B = 1` -/
theorem det_fromCols_ne_zero (W : Matrix (Fin p) ι F) (X : Matrix ι (Fin p) F) (B : Matrix ι (Fin q) F)
    (L : Matrix (Fin q) ι F) (hWX : W * X = 1) (hWB : W * B = 0) (hLB : L * B = 1)
    (e : Fin p ⊕ Fin q ≃ ι) : ((fromCols X B).submatrix e id).det ≠ 0 := by
  have hmul : (fromRows W (L - L * X * W)).submatrix id e * (fromCols X B).submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, fromRows_mul_fromCols, hWX, hWB, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc (L * X), hWX, Matrix.mul_assoc (L * X), hWB, hLB]
    simp [fromBlocks_one]
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, det_one] at hd
  exact right_ne_zero_of_mul_eq_one hd

/-- changing the row reindexing changes the determinant by a sign -/
theorem det_submatrix_equiv_sign {κ : Type*} [Fintype κ] [DecidableEq κ] (V : Matrix ι κ F)
    (e e0 : κ ≃ ι) :
    (((Equiv.Perm.sign (e.trans e0.symm) : ℤˣ) : ℤ) : F) * (((Equiv.Perm.sign (e.trans e0.symm) : ℤˣ) : ℤ) : F)
      = 1 ∧
    (V.submatrix e id).det =
      (((Equiv.Perm.sign (e.trans e0.symm) : ℤˣ) : ℤ) : F) * (V.submatrix e0 id).det := by
  refine ⟨?_, ?_⟩
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  · rw [← det_permute]
    congr 1
    ext i j
    simp

/-- an injection `Fin p → ι` extends to an equivalence `Fin p ⊕ Fin q ≃ ι` -/
theorem exists_equiv_extend (hc : p + q = Fintype.card ι) (σ : Fin p → ι) (hσ : Function.Injective σ) :
    ∃ e : Fin p ⊕ Fin q ≃ ι, e ∘ Sum.inl = σ := by
  classical
  have hcard : Fintype.card (↥(Set.range σ)ᶜ : Type _) = Fintype.card (Fin q) := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective hσ, Fintype.card_fin, Fintype.card_fin]
    omega
  let e2 : Fin q ≃ ↥(Set.range σ)ᶜ := (Fintype.equivOfCardEq hcard).symm
  refine ⟨((Equiv.ofInjective σ hσ).sumCongr e2).trans (Equiv.Set.sumCompl (Set.range σ)), ?_⟩
  ext k
  simp

end aux

theorem pfPluckerHyp : PfPluckerHyp := by
  intro F _ ι _ _ A r p hA hrank hcard w hw hker
  classical
  let W : Matrix (Fin p) ι F := Matrix.of w
  -- transposes
  have hAT : Aᵀ = -A := by
    ext i j
    simp [hA.2 i j]
  have hAW : A * Wᵀ = 0 := by
    ext a j
    have := congrFun (hker j) a
    simpa [Matrix.mul_apply, mulVec, dotProduct, W] using this
  have hWA : W * A = 0 := by
    have := congrArg Matrix.transpose hAW
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hAT, Matrix.mul_neg, Matrix.transpose_zero,
      neg_eq_zero] at this
    exact this
  -- right inverse of W
  have hWinj : ∀ v, Wᵀ *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h1 : ∑ j, v j • w j = 0 := by
      rw [← hv]
      ext a
      simp [mulVec, dotProduct, W, mul_comm]
    funext j
    exact Fintype.linearIndependent_iff.1 hw v h1 j
  obtain ⟨Y, hY⟩ := exists_leftInv_of_inj Wᵀ hWinj
  have hWX : W * Yᵀ = 1 := by
    have := congrArg Matrix.transpose hY
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  -- rank factorization
  obtain ⟨B, C, L, R, hBC, hLB, hCR⟩ := exists_rank_fact A (2 * r) hrank
  have hWB : W * B = 0 := by
    calc W * B = W * B * (C * R) := by rw [hCR, Matrix.mul_one]
      _ = W * (B * C) * R := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hBC, hWA, Matrix.zero_mul]
  have hCW : C * Wᵀ = 0 := by
    calc C * Wᵀ = (L * B) * (C * Wᵀ) := by rw [hLB, Matrix.one_mul]
      _ = L * ((B * C) * Wᵀ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hBC, hAW, Matrix.mul_zero]
  have hWC : W * Cᵀ = 0 := by
    have := congrArg Matrix.transpose hCW
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have hRC : Rᵀ * Cᵀ = 1 := by
    have := congrArg Matrix.transpose hCR
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at this
  -- the main identity for every equivalence
  have main : ∀ e e0 : Fin p ⊕ Fin (2 * r) ≃ ι,
      (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det = (W.submatrix id (e ∘ Sum.inl)).det ^ 2 *
        (((fromCols Yᵀ B).submatrix e0 id).det * ((fromCols Yᵀ Cᵀ).submatrix e0 id).det) := by
    intro e e0
    have h1 := minor_dual W Yᵀ B hWX hWB e
    have h2 := minor_dual W Yᵀ Cᵀ hWX hWC e
    obtain ⟨hs, hs1⟩ := det_submatrix_equiv_sign (fromCols Yᵀ B) e e0
    obtain ⟨-, hs2⟩ := det_submatrix_equiv_sign (fromCols Yᵀ Cᵀ) e e0
    have h3 : A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) =
        B.submatrix (e ∘ Sum.inr) id * C.submatrix id (e ∘ Sum.inr) := by
      rw [← hBC, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    have h4 : (C.submatrix id (e ∘ Sum.inr)).det = (Cᵀ.submatrix (e ∘ Sum.inr) id).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [h3, Matrix.det_mul, h4, ← h1, ← h2, hs1, hs2]
    linear_combination (W.submatrix id (e ∘ Sum.inl)).det ^ 2 *
      ((fromCols Yᵀ B).submatrix e0 id).det * ((fromCols Yᵀ Cᵀ).submatrix e0 id).det * hs
  -- a nonzero Plücker coordinate
  obtain ⟨σ, hσ, hσdet⟩ := LibBundle.exists_minor_ne_zero Wᵀ hWinj
  obtain ⟨e0, he0⟩ := exists_equiv_extend (q := 2 * r) hcard σ hσ
  have hP0 : (W.submatrix id (e0 ∘ Sum.inl)).det ≠ 0 := by
    rw [he0, ← Matrix.det_transpose]
    exact hσdet
  have hg1 := det_fromCols_ne_zero W Yᵀ B L hWX hWB hLB e0
  have hg2 := det_fromCols_ne_zero W Yᵀ Cᵀ Rᵀ hWX hWC hRC e0
  set g : F := ((fromCols Yᵀ B).submatrix e0 id).det * ((fromCols Yᵀ Cᵀ).submatrix e0 id).det with hg
  have hg0 : g ≠ 0 := mul_ne_zero hg1 hg2
  set P0 : F := (W.submatrix id (e0 ∘ Sum.inl)).det with hP0def
  have hpf0 : pf (A.submatrix (e0 ∘ Sum.inr) (e0 ∘ Sum.inr)) ^ 2 = P0 ^ 2 * g := by
    rw [Matrix.pf_sq (hA.submatrix _)]
    exact main e0 e0
  have hpf0ne : pf (A.submatrix (e0 ∘ Sum.inr) (e0 ∘ Sum.inr)) ≠ 0 := by
    intro h0
    rw [h0] at hpf0
    have : P0 ^ 2 * g ≠ 0 := mul_ne_zero (pow_ne_zero 2 hP0) hg0
    exact this (by rw [← hpf0]; ring)
  set f0 : F := pf (A.submatrix (e0 ∘ Sum.inr) (e0 ∘ Sum.inr)) with hf0
  refine ⟨P0 / f0, div_ne_zero hP0 hpf0ne, ?_⟩
  rintro ⟨I, hIp⟩ hI
  -- the equivalence attached to `I`
  let a : Fin p → ι := fun k => (I.equivFin.symm (k.cast hIp.symm) : ι)
  have ha : ∀ k, a k ∈ I := fun k => (I.equivFin.symm (k.cast hIp.symm)).2
  have hb : ∀ k, cEmb I hI k ∉ I := fun k =>
    Finset.mem_compl.1 (Iᶜ.equivFin.symm (k.cast hI.symm)).2
  have hainj : Function.Injective a := by
    intro k l hkl
    have := I.equivFin.symm.injective (Subtype.ext hkl)
    exact Fin.cast_injective _ this
  have hbinj : Function.Injective (cEmb I hI) := by
    intro k l hkl
    have := Iᶜ.equivFin.symm.injective (Subtype.ext hkl)
    exact Fin.cast_injective _ this
  have hinj : Function.Injective (Sum.elim a (cEmb I hI)) := by
    rintro (k | k) (l | l) hkl
    · exact congrArg Sum.inl (hainj hkl)
    · exact absurd (show a k = cEmb I hI l from hkl) (fun h => hb l (h ▸ ha k))
    · exact absurd (show cEmb I hI k = a l from hkl) (fun h => hb k (h ▸ ha l))
    · exact congrArg Sum.inr (hbinj hkl)
  have hbij : Function.Bijective (Sum.elim a (cEmb I hI)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [← hcard]⟩
  let e : Fin p ⊕ Fin (2 * r) ≃ ι := Equiv.ofBijective _ hbij
  have hplk : plk w ⟨I, hIp⟩ = (W.submatrix id (e ∘ Sum.inl)).det := rfl
  have hsub : A.submatrix (cEmb I hI) (cEmb I hI) = A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) := rfl
  have hm := main e e0
  rw [← hsub, ← Matrix.pf_sq (hA.submatrix _), ← hplk, ← hg] at hm
  have hsq : plk w ⟨I, hIp⟩ ^ 2 = (P0 / f0 * pf (A.submatrix (cEmb I hI) (cEmb I hI))) ^ 2 := by
    rw [mul_pow, hm, div_pow, hpf0]
    field_simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact Or.inl h
  · exact Or.inr h

end Circle.QC
