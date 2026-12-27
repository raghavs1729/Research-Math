import P.Claim4.Adapted

/-!
# An adapted basis by explicit formulas (for the extra order of (O2))

In block coordinates `Fin m ⊕ Fin s`, for an alternating `N = [[A, B], [−Bᵀ, D]]` with `A` invertible and
`rank N ≤ m` (so the Schur complement `D + Bᵀ A⁻¹ B` vanishes), and `M` vanishing on pairs of kernel vectors of `N`,
the change of basis `G = [[1, Z], [0, 1]]`, `Z = −A⁻¹ B`, is adapted (`adaptedBlock`). Its `𝓛_*` is given by a
**polynomial formula in the entries**: `d⁵ 𝓛_* = NB N M` with `d = det A` (`lstar_adaptedBlock`), where `NB`
(defined over any commutative ring, with the adjugate in place of the inverse) commutes with ring homomorphisms
(`NB_map`) and has rank at most `m + rank ΓB` (`rank_NB_le`), `ΓB = d³ Γ`. So the minors of `𝓛_*` can be followed
to a specialization where `d` does not vanish (the run roots, in (O2)).

`Adapted.reindex` transports an adapted basis along a reindexing of the coordinates.
-/

open Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

/-! ### reindexing -/

section reindex

variable {K : Type*} [Field K] {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem conj_reindex {κ : Type*} [Fintype κ] (σ : ι' ≃ ι) (G : Matrix ι' κ K) (P : Matrix ι ι K) :
    (G.submatrix σ.symm id)ᵀ * P * G.submatrix σ.symm id = Gᵀ * P.submatrix σ σ * G := by
  have eP : P = (P.submatrix σ σ).submatrix σ.symm σ.symm := by simp
  rw [transpose_submatrix]
  conv_lhs => rw [eP]
  rw [Matrix.submatrix_mul_equiv _ _ _ σ.symm, Matrix.submatrix_mul_equiv _ _ _ σ.symm, Matrix.submatrix_id_id]

/-- **an adapted basis transported along `σ : ι' ≃ ι`** -/
def Adapted.reindex (σ : ι' ≃ ι) {N M : Matrix ι ι K} (D : Adapted (N.submatrix σ σ) (M.submatrix σ σ)) :
    Adapted N M where
  r := D.r
  s := D.s
  G := D.G.submatrix σ.symm id
  H := D.H.submatrix id σ.symm
  hGH := by
    show D.G.submatrix σ.symm (Equiv.refl _) * D.H.submatrix (Equiv.refl _) σ.symm = 1
    rw [Matrix.submatrix_mul_equiv, D.hGH, Matrix.submatrix_one_equiv]
  hHG := by
    rw [Matrix.submatrix_mul_equiv _ _ _ σ.symm, D.hHG]; simp
  A := D.A
  a := D.a
  b := D.b
  c := D.c
  hA := D.hA
  h₀ := by rw [conj_reindex, D.h₀]
  h₁ := by rw [conj_reindex, D.h₁]

theorem Adapted.reindex_lstar (σ : ι' ≃ ι) {N M : Matrix ι ι K}
    (D : Adapted (N.submatrix σ σ) (M.submatrix σ σ)) :
    (D.reindex σ).lstar = D.lstar.submatrix σ.symm σ.symm := by
  show (D.H.submatrix id σ.symm)ᵀ * dstar D.A D.b D.c * D.H.submatrix id σ.symm = _
  rw [transpose_submatrix, Adapted.lstar,
    show (D.Hᵀ * dstar D.A D.b D.c * D.H).submatrix σ.symm σ.symm =
      (D.Hᵀ * dstar D.A D.b D.c).submatrix σ.symm (Equiv.refl _) * D.H.submatrix (Equiv.refl _) σ.symm from
        (Matrix.submatrix_mul_equiv _ _ _ _ _).symm,
    show (D.Hᵀ * dstar D.A D.b D.c).submatrix σ.symm (Equiv.refl _) =
      D.Hᵀ.submatrix σ.symm (Equiv.refl _) * (dstar D.A D.b D.c).submatrix (Equiv.refl _) (Equiv.refl _) from
        (Matrix.submatrix_mul_equiv _ _ _ _ _).symm]
  simp

theorem Adapted.reindex_Γ (σ : ι' ≃ ι) {N M : Matrix ι ι K}
    (D : Adapted (N.submatrix σ σ) (M.submatrix σ σ)) : (D.reindex σ).Γ = D.Γ := rfl

end reindex

/-! ### rank of a block-diagonal matrix -/

section rank

variable {K : Type*} [Field K] {m s : ℕ}

theorem rank_add_le' {n n' : Type*} [Fintype n] [Fintype n'] (A B : Matrix n n' K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  intro v hv
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hv
  rw [Matrix.mulVecLin_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

theorem eq_zero_of_rank_eq_zero {n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n'] (A : Matrix n n' K)
    (h : A.rank = 0) : A = 0 := by
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this

theorem rank_fromBlocks_le (P : Matrix (Fin m) (Fin m) K) (S : Matrix (Fin s) (Fin s) K) :
    (fromBlocks P 0 0 S).rank ≤ P.rank + S.rank := by
  have e : fromBlocks P 0 0 S = fromRows (1 : Matrix (Fin m) (Fin m) K) 0 * P * fromCols 1 0 +
      fromRows (0 : Matrix (Fin m) (Fin s) K) (1 : Matrix (Fin s) (Fin s) K) * S *
        fromCols (0 : Matrix (Fin s) (Fin m) K) (1 : Matrix (Fin s) (Fin s) K) := by
    ext (i | i) (j | j) <;>
      simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Fintype.sum_sum_type, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_eq,
        Finset.sum_ite_eq']
  rw [e]
  refine (rank_add_le' _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_fromBlocks_unit (P : Matrix (Fin m) (Fin m) K) (hP : IsUnit P.det)
    (S : Matrix (Fin s) (Fin s) K) : (fromBlocks P 0 0 S).rank = m + S.rank := by
  have hker : ∀ v : Fin m ⊕ Fin s → K, fromBlocks P 0 0 S *ᵥ v = 0 ↔ v ∘ Sum.inl = 0 ∧ S *ᵥ (v ∘ Sum.inr) = 0 := by
    intro v
    simp only [fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    constructor
    · intro h
      have h1 : P *ᵥ (v ∘ Sum.inl) = 0 := funext fun i => congrFun h (Sum.inl i)
      exact ⟨Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.1 hP) h1,
        funext fun i => congrFun h (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      funext i; rcases i with i | i
      · simp [h1]
      · simpa using congrFun h2 i
  let f : LinearMap.ker (fromBlocks P 0 0 S).mulVecLin →ₗ[K] LinearMap.ker S.mulVecLin :=
    { toFun := fun v => ⟨v.1 ∘ Sum.inr, ((hker v.1).1 v.2).2⟩
      map_add' := fun v w => rfl
      map_smul' := fun t v => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      have h1 := (hker v.1).1 v.2
      have h2 := (hker w.1).1 w.2
      have h3 : v.1 ∘ Sum.inr = w.1 ∘ Sum.inr := congrArg Subtype.val h
      apply Subtype.ext; funext i
      rcases i with i | i
      · exact (congrFun h1.1 i).trans (congrFun h2.1 i).symm
      · exact congrFun h3 i
    · intro y
      exact ⟨⟨Sum.elim 0 y.1, (hker _).2 ⟨rfl, y.2⟩⟩, rfl⟩
  have e := LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hf)
  have h1 := LinearMap.finrank_range_add_finrank_ker (fromBlocks P 0 0 S).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at h1 h2
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
  rw [Module.finrank_fin_fun] at h2
  omega

end rank

/-! ### the explicit adapted basis -/

section block

variable {K : Type*} [Field K] {m s : ℕ}

/-- `Z = −A⁻¹ B` -/
def blockZ (N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K) : Matrix (Fin m) (Fin s) K :=
  -(N.toBlocks₁₁⁻¹ * N.toBlocks₁₂)

/-- `G = [[1, Z], [0, 1]]` -/
def blockG (N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K) : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K :=
  fromBlocks 1 (blockZ N) 0 1

/-- `H = G⁻¹ = [[1, −Z], [0, 1]]` -/
def blockH (N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K) : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K :=
  fromBlocks 1 (-blockZ N) 0 1

variable (N M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K)

theorem blockG_mul_blockH : blockG N * blockH N = 1 := by
  simp [blockG, blockH, fromBlocks_multiply, ← fromBlocks_one]

theorem blockH_mul_blockG : blockH N * blockG N = 1 := by
  simp [blockG, blockH, fromBlocks_multiply, ← fromBlocks_one]

theorem conj_blockG (P : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K) :
    (blockG N)ᵀ * P * blockG N = fromBlocks P.toBlocks₁₁ (P.toBlocks₁₁ * blockZ N + P.toBlocks₁₂)
      ((blockZ N)ᵀ * P.toBlocks₁₁ + P.toBlocks₂₁)
      (((blockZ N)ᵀ * P.toBlocks₁₁ + P.toBlocks₂₁) * blockZ N + ((blockZ N)ᵀ * P.toBlocks₁₂ + P.toBlocks₂₂)) := by
  conv_lhs => rw [← fromBlocks_toBlocks P]
  simp only [blockG, fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply]
  simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

variable {N} (hN : Nᵀ = -N) (hA : IsUnit N.toBlocks₁₁.det) (hrank : N.rank ≤ m)

include hN in
theorem blocks_alt : N.toBlocks₂₁ = -N.toBlocks₁₂ᵀ ∧ N.toBlocks₁₁ᵀ = -N.toBlocks₁₁ := by
  constructor
  · ext i j
    have := congrFun (congrFun hN (Sum.inl j)) (Sum.inr i)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    simp only [toBlocks₂₁, toBlocks₁₂, Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply]
    exact this
  · ext i j
    have := congrFun (congrFun hN (Sum.inl i)) (Sum.inl j)
    simpa [toBlocks₁₁] using this

theorem inv_neg' {k : ℕ} (A : Matrix (Fin k) (Fin k) K) (hA : IsUnit A.det) : (-A)⁻¹ = -A⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hA]

include hN hA in
theorem blockZ_transpose : (blockZ N)ᵀ = -(N.toBlocks₂₁ * N.toBlocks₁₁⁻¹) := by
  obtain ⟨h21, h11⟩ := blocks_alt hN
  rw [blockZ, transpose_neg, transpose_mul, h21, Matrix.transpose_nonsing_inv, h11, inv_neg' _ hA]
  simp [Matrix.neg_mul, Matrix.mul_neg]

include hN hA hrank in
/-- the Schur complement vanishes -/
theorem schur_zero : N.toBlocks₂₂ - N.toBlocks₂₁ * N.toBlocks₁₁⁻¹ * N.toBlocks₁₂ = 0 := by
  have := invertibleOfIsUnitDet _ hA
  have hfac := Matrix.fromBlocks_eq_of_invertible₁₁ N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂
  simp only [Matrix.invOf_eq_nonsing_inv] at hfac
  have hL : IsUnit (fromBlocks (1 : Matrix (Fin m) (Fin m) K) 0 (N.toBlocks₂₁ * N.toBlocks₁₁⁻¹) 1).det := by
    rw [det_fromBlocks_zero₁₂]; simp
  have hU : IsUnit (fromBlocks (1 : Matrix (Fin m) (Fin m) K) (N.toBlocks₁₁⁻¹ * N.toBlocks₁₂) 0 1).det := by
    rw [det_fromBlocks_zero₂₁]; simp
  have hr : N.rank = (fromBlocks N.toBlocks₁₁ 0 0
      (N.toBlocks₂₂ - N.toBlocks₂₁ * N.toBlocks₁₁⁻¹ * N.toBlocks₁₂)).rank := by
    conv_lhs => rw [← fromBlocks_toBlocks N]
    rw [hfac, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL]
  rw [rank_fromBlocks_unit _ hA] at hr
  exact eq_zero_of_rank_eq_zero _ (by omega)

include hN hA hrank in
theorem mul_blockG : N * blockG N = fromBlocks N.toBlocks₁₁ 0 N.toBlocks₂₁ 0 := by
  have hs := schur_zero hN hA hrank
  have e1 : N.toBlocks₁₁ * blockZ N + N.toBlocks₁₂ = 0 := by
    rw [blockZ, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul,
      neg_add_cancel]
  have e2 : N.toBlocks₂₁ * blockZ N + N.toBlocks₂₂ = 0 := by
    rw [blockZ, Matrix.mul_neg, ← Matrix.mul_assoc, neg_add_eq_sub]
    exact hs
  rw [blockG]
  set Z := blockZ N
  conv_lhs => rw [← fromBlocks_toBlocks N]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, e1, e2]

include hN hA hrank in
theorem blockG_ker (j : Fin s) : N *ᵥ (blockG N).col (Sum.inr j) = 0 := by
  have h := mul_blockG hN hA hrank
  funext i
  have := congrFun (congrFun h i) (Sum.inr j)
  rw [Matrix.mul_apply] at this
  rcases i with i | i <;> simpa [Matrix.mulVec, dotProduct, Matrix.col] using this

theorem conj_entry (G P : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K) (j k : Fin m ⊕ Fin s) :
    (Gᵀ * P * G) j k = G.col j ⬝ᵥ (P *ᵥ G.col k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Matrix.col_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **the explicit adapted basis** -/
def adaptedBlock (hfirst : ∀ z z', N *ᵥ z = 0 → N *ᵥ z' = 0 → z ⬝ᵥ (M *ᵥ z') = 0) : Adapted N M where
  r := m
  s := s
  G := blockG N
  H := blockH N
  hGH := blockG_mul_blockH N
  hHG := blockH_mul_blockG N
  A := N.toBlocks₁₁
  a := M.toBlocks₁₁
  b := M.toBlocks₁₁ * blockZ N + M.toBlocks₁₂
  c := (blockZ N)ᵀ * M.toBlocks₁₁ + M.toBlocks₂₁
  hA := hA
  h₀ := by
    rw [conj_blockG]
    obtain ⟨h21, h11⟩ := blocks_alt hN
    have hs := schur_zero hN hA hrank
    have e1 : N.toBlocks₁₁ * blockZ N + N.toBlocks₁₂ = 0 := by
      rw [blockZ, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul,
        neg_add_cancel]
    have e2 : (blockZ N)ᵀ * N.toBlocks₁₁ + N.toBlocks₂₁ = 0 := by
      rw [blockZ_transpose hN hA, Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA,
        Matrix.mul_one, neg_add_cancel]
    have e3 : (blockZ N)ᵀ * N.toBlocks₁₂ + N.toBlocks₂₂ = 0 := by
      rw [blockZ_transpose hN hA, Matrix.neg_mul, neg_add_eq_sub]
      exact hs
    rw [e1, e2, e3, Matrix.zero_mul, zero_add]
  h₁ := by
    rw [conj_blockG]
    congr 1
    ext j k
    have := conj_entry (blockG N) M (Sum.inr j) (Sum.inr k)
    rw [conj_blockG, fromBlocks_apply₂₂] at this
    rw [this, Matrix.zero_apply]
    exact hfirst _ _ (blockG_ker hN hA hrank j) (blockG_ker hN hA hrank k)

end block

/-! ### the polynomial formula for `𝓛_*` -/

section cleared

variable {R : Type*} [CommRing R] {m s : ℕ}

/-- `d = det A` -/
def dB (N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R) : R := N.toBlocks₁₁.det

/-- `d Z = −adj(A) B` -/
def ZB (N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R) : Matrix (Fin m) (Fin s) R :=
  -(N.toBlocks₁₁.adjugate * N.toBlocks₁₂)

/-- `d b` -/
def bB (N M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R) : Matrix (Fin m) (Fin s) R :=
  M.toBlocks₁₁ * ZB N + dB N • M.toBlocks₁₂

/-- `d c` -/
def cB (N M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R) : Matrix (Fin s) (Fin m) R :=
  (ZB N)ᵀ * M.toBlocks₁₁ + dB N • M.toBlocks₂₁

/-- `d³ Γ = −(d c) adj(A) (d b)` -/
def ΓB (N M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R) : Matrix (Fin s) (Fin s) R :=
  -(cB N M * N.toBlocks₁₁.adjugate * bB N M)

/-- `d H` -/
def HB (N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R) : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R :=
  fromBlocks (dB N • 1) (-ZB N) 0 (dB N • 1)

/-- **`d⁵ 𝓛_*` as a polynomial in the entries** -/
def NB (N M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R) : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R :=
  (HB N)ᵀ * fromBlocks (dB N ^ 3 • N.toBlocks₁₁) 0 0 (ΓB N M) * HB N

variable {S : Type*} [CommRing S] (f : R →+* S) (N M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R)

theorem mapR_neg {a b : Type*} (A : Matrix a b R) : (-A).map f = -A.map f := by ext; simp
theorem mapR_add {a b : Type*} (A B : Matrix a b R) : (A + B).map f = A.map f + B.map f := by ext; simp
theorem mapR_smul {a b : Type*} (r : R) (A : Matrix a b R) : (r • A).map f = f r • A.map f := by ext; simp

theorem toBlocks₁₁_map : (N.map f).toBlocks₁₁ = N.toBlocks₁₁.map f := rfl
theorem toBlocks₁₂_map : (N.map f).toBlocks₁₂ = N.toBlocks₁₂.map f := rfl
theorem toBlocks₂₁_map : (N.map f).toBlocks₂₁ = N.toBlocks₂₁.map f := rfl

theorem dB_map : dB (N.map f) = f (dB N) := by
  rw [dB, dB, RingHom.map_det]; rfl

theorem ZB_map : ZB (N.map f) = (ZB N).map f := by
  have h := f.map_adjugate N.toBlocks₁₁
  simp only [RingHom.mapMatrix_apply] at h
  simp only [ZB, toBlocks₁₁_map, toBlocks₁₂_map, ← h, mapR_neg, Matrix.map_mul]

theorem bB_map : bB (N.map f) (M.map f) = (bB N M).map f := by
  simp only [bB, toBlocks₁₁_map, toBlocks₁₂_map, ZB_map, dB_map, mapR_add, Matrix.map_mul, mapR_smul]

theorem cB_map : cB (N.map f) (M.map f) = (cB N M).map f := by
  simp only [cB, toBlocks₁₁_map, toBlocks₂₁_map, ZB_map, dB_map, mapR_add, Matrix.map_mul, mapR_smul,
    Matrix.transpose_map]

theorem ΓB_map : ΓB (N.map f) (M.map f) = (ΓB N M).map f := by
  have h := f.map_adjugate N.toBlocks₁₁
  simp only [RingHom.mapMatrix_apply] at h
  simp only [ΓB, bB_map, cB_map, toBlocks₁₁_map, ← h, mapR_neg, Matrix.map_mul]

theorem HB_map : HB (N.map f) = (HB N).map f := by
  simp only [HB, ZB_map, dB_map, fromBlocks_map, mapR_neg, mapR_smul, Matrix.map_zero _ (map_zero f),
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- **`NB` commutes with ring homomorphisms** -/
theorem NB_map : NB (N.map f) (M.map f) = (NB N M).map f := by
  simp only [NB, HB_map, ΓB_map, dB_map, toBlocks₁₁_map, Matrix.map_mul, Matrix.transpose_map,
    fromBlocks_map, mapR_smul, map_pow, Matrix.map_zero _ (map_zero f)]

end cleared

section clearedField

variable {K : Type*} [Field K] {m s : ℕ}

theorem rank_NB_le (N M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K) : (NB N M).rank ≤ m + (ΓB N M).rank := by
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    ((rank_fromBlocks_le _ _).trans (Nat.add_le_add_right ?_ _)))
  exact (Matrix.rank_le_card_width _).trans (by simp)

variable {N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K} (M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K)
  (hN : Nᵀ = -N) (hA : IsUnit N.toBlocks₁₁.det) (hrank : N.rank ≤ m)
  (hfirst : ∀ z z', N *ᵥ z = 0 → N *ᵥ z' = 0 → z ⬝ᵥ (M *ᵥ z') = 0)

include hA in
theorem ZB_eq : ZB N = dB N • blockZ N := by
  rw [ZB, blockZ, Matrix.inv_def, Matrix.smul_mul, smul_neg, smul_smul,
    show dB N * Ring.inverse N.toBlocks₁₁.det = 1 from Ring.mul_inverse_cancel _ hA, one_smul]

include hA in
theorem bB_eq : bB N M = dB N • (M.toBlocks₁₁ * blockZ N + M.toBlocks₁₂) := by
  rw [bB, ZB_eq hA, Matrix.mul_smul, smul_add]

include hA in
theorem cB_eq : cB N M = dB N • ((blockZ N)ᵀ * M.toBlocks₁₁ + M.toBlocks₂₁) := by
  rw [cB, ZB_eq hA, transpose_smul, Matrix.smul_mul, smul_add]

include hN hA hrank in
/-- **`d⁵ 𝓛_* = NB`** -/
theorem lstar_adaptedBlock : dB N ^ 5 • (adaptedBlock M hN hA hrank hfirst).lstar = NB N M := by
  have hadj : N.toBlocks₁₁.adjugate = dB N • N.toBlocks₁₁⁻¹ := by
    rw [Matrix.inv_def, smul_smul, show dB N * Ring.inverse N.toBlocks₁₁.det = 1 from
      Ring.mul_inverse_cancel _ hA, one_smul]
  set b := M.toBlocks₁₁ * blockZ N + M.toBlocks₁₂
  set c := (blockZ N)ᵀ * M.toBlocks₁₁ + M.toBlocks₂₁
  have hΓ : ΓB N M = dB N ^ 3 • gam N.toBlocks₁₁ b c := by
    simp only [ΓB, gam, bB_eq M hA, cB_eq M hA, hadj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [smul_neg]; congr 2; ring
  have hH : HB N = dB N • blockH N := by
    simp only [HB, blockH, ZB_eq hA, fromBlocks_smul, smul_neg, smul_zero]
  show dB N ^ 5 • ((blockH N)ᵀ * dstar N.toBlocks₁₁ b c * blockH N) = NB N M
  rw [NB, hH, hΓ, dstar]
  rw [show fromBlocks (dB N ^ 3 • N.toBlocks₁₁) 0 0 (dB N ^ 3 • gam N.toBlocks₁₁ b c) =
    dB N ^ 3 • fromBlocks N.toBlocks₁₁ 0 0 (gam N.toBlocks₁₁ b c) by rw [fromBlocks_smul, smul_zero, smul_zero]]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; ring

end clearedField

end Claim4
