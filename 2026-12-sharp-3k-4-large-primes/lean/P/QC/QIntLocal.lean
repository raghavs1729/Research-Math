import P.QC.QIntDegDefs
import P.QC.QIntPivot

/-!
# QC/QIntLocal — local comparison of lattices (`Circle.QInt.LocalCmp`)

For a family of forms `φ t` and a family of vectors `w s`, let `P φ w = (φ t (w s))`. If `w = G · w'` then
`P φ w = G · P φ w'`. With `φ = (coordinates g | λ)` and `w = (w^U; y)` the matrix `P φ w` is block triangular with
determinant `minor_g(w^U) · det λ_i(y_j)`; with `w' = w^H` written in an integral pivot basis `Z` of its span,
`P φ w^H = (pivot minor of w^H) · P φ Z` and `P φ Z` has integral entries.
-/

open Matrix

noncomputable section

namespace Circle.QInt

section

variable {K L : Type} [Field K] [Field L] [Algebra K L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- a determinant of integral entries is integral -/
theorem val_det_le_one (vL : Valuation L Γ) (N : Matrix ι ι L) (hN : ∀ i j, vL (N i j) ≤ 1) :
    vL N.det ≤ 1 := by
  rw [Matrix.det_apply]
  apply Valuation.map_sum_le
  intro σ _
  have h1 : vL (Equiv.Perm.sign σ • ∏ i, N (σ i) i) = vL (∏ i, N (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h1, map_prod]
  exact Finset.prod_le_one (fun i _ => hN _ _)

theorem det_map_algebraMap (M : Matrix ι ι K) :
    (M.map (algebraMap K L)).det = algebraMap K L M.det :=
  (RingHom.map_det (algebraMap K L) M).symm

omit [Fintype n] [DecidableEq n] [DecidableEq ι] in
/-- `P φ (G · w') = G · P φ w'` -/
theorem formMat_mul (φ : ι → (n → K) →ₗ[K] L) (w w' : ι → n → K) (G : Matrix ι ι K)
    (h : ∀ j, w j = ∑ k, G j k • w' k) :
    (Matrix.of fun s t => φ t (w s)) = G.map (algebraMap K L) * Matrix.of fun s t => φ t (w' s) := by
  ext s t
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h s, map_sum, LinearMap.map_smul]
  simp only [Algebra.smul_def]

omit [Fintype n] [DecidableEq n] in
/-- a dependent family has a singular form matrix -/
theorem formMat_det_dep (φ : ι → (n → K) →ₗ[K] L) (w : ι → n → K) (h : ¬ LinearIndependent K w) :
    (Matrix.of fun s t => φ t (w s)).det = 0 := by
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h
  apply Matrix.exists_vecMul_eq_zero_iff.1
  refine ⟨fun s => algebraMap K L (a s), ?_, ?_⟩
  · intro h0
    exact hi ((algebraMap K L).injective (by simpa using congrFun h0 i))
  · ext t
    have := congrArg (φ t) ha
    simp only [map_sum, LinearMap.map_smul, map_zero] at this
    simp only [Algebra.smul_def] at this
    simpa [Matrix.vecMul, dotProduct] using this

/-- the form matrix of a family is bounded by the bound of its minors -/
theorem formMat_le (vL : Valuation L Γ) (φ : ι → (n → K) →ₗ[K] L) (w : ι → n → K)
    (hφ : ∀ h ∈ Submodule.span K (Set.range w), (∀ α, vL (algebraMap K L (h α)) ≤ 1) → ∀ t, vL (φ t h) ≤ 1)
    (MH : Γ) (hM : ∀ g : ι → n, vL (algebraMap K L (Matrix.of fun j k => w j (g k)).det) ≤ MH) :
    vL (Matrix.of fun s t => φ t (w s)).det ≤ MH := by
  by_cases hli : LinearIndependent K w
  swap
  · rw [formMat_det_dep φ w hli, map_zero]; simp
  obtain ⟨r', Z, A, hZ, hZi, hpiv, hexp⟩ :=
    pivotBasis (vL.comap (algebraMap K L)) (Submodule.span K (Set.range w))
  have hZli : LinearIndependent K Z := by
    rw [Fintype.linearIndependent_iff]
    intro b hb i
    have := congrFun hb (A i)
    simpa [Finset.sum_apply, hpiv] using this
  have hspan : Submodule.span K (Set.range Z) = Submodule.span K (Set.range w) := by
    apply le_antisymm
    · exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hZ j)
    · intro u hu
      rw [hexp u hu]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcard : Fintype.card ι = Fintype.card (Fin r') := by
    rw [← finrank_span_eq_card hli, ← finrank_span_eq_card hZli, hspan]
  let ε : ι ≃ Fin r' := Fintype.equivOfCardEq hcard
  have hexp' : ∀ j, w j = ∑ k, (Matrix.of fun j k => w j (A (ε k))) j k • Z (ε k) := by
    intro j
    have := hexp (w j) (Submodule.subset_span ⟨j, rfl⟩)
    rw [← Equiv.sum_comp ε] at this
    simpa using this
  rw [formMat_mul φ w (fun k => Z (ε k)) _ hexp', Matrix.det_mul, map_mul, det_map_algebraMap]
  calc _ ≤ MH * 1 := mul_le_mul' (hM fun k => A (ε k)) (val_det_le_one vL _ ?_)
    _ = MH := mul_one _
  intro s t
  exact hφ _ (hZ _) (fun α => hZi _ _) t

end

theorem localCmp : LocalCmp := by
  intro K L _ _ _ Γ _ vL n _ _ r c wU y wH R hR lam hlam hint MH hMH g
  classical
  let e : Fin r ⊕ Fin c ≃ Fin (r + c) := finSumFinEquiv
  let φ : Fin r ⊕ Fin c → (n → K) →ₗ[K] L :=
    Sum.elim (fun i => (Algebra.linearMap K L).comp (LinearMap.proj (g i))) lam
  have hblock : (Matrix.of fun s t => φ t (Fin.append wU y (e s))) =
      Matrix.fromBlocks ((Matrix.of fun j k => wU j (g k)).map (algebraMap K L)) 0
        (Matrix.of fun j k => algebraMap K L (y j (g k))) (Matrix.of fun i j => lam i (y j))ᵀ := by
    ext s t
    rcases s with s | s <;> rcases t with t | t <;> simp [e, φ, hlam]
  have hmul := formMat_mul φ (fun s => Fin.append wU y (e s)) (fun s => wH (e s)) (R.submatrix e e)
    (fun j => by rw [hR, ← Equiv.sum_comp e]; rfl)
  have hH : vL (Matrix.of fun s t => φ t (wH (e s))).det ≤ MH := by
    apply formMat_le vL φ (fun s => wH (e s))
    · intro h hh hi t
      have hrange : Set.range (fun s => wH (e s)) = Set.range wH := e.surjective.range_comp wH
      rw [hrange] at hh
      rcases t with t | t
      · simpa [φ] using hi (g t)
      · exact hint h hh hi t
    · intro g'
      have : (Matrix.of fun j k => wH (e j) (g' k)) =
          (Matrix.of fun j k => wH j (g' (e.symm k))).submatrix e e := by
        ext j k; simp
      rw [this, Matrix.det_submatrix_equiv_self]
      exact hMH _
  have hdet := congrArg Matrix.det hmul
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, Matrix.det_mul, det_map_algebraMap,
    det_map_algebraMap, Matrix.det_submatrix_equiv_self] at hdet
  rw [mul_comm, ← map_mul, hdet, map_mul]
  exact mul_le_mul' le_rfl hH

end Circle.QInt

#print axioms Circle.QInt.localCmp
