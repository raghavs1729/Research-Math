import P.Claim4.SatBasis
import P.Bases.Saturated

/-!
# A rank-`q` matrix with equal left and right kernels through a saturated column basis

Paper Lemma plucker (a) and the first step of the proof of Prop. bg: for `L` over `F(T)` of rank `q` whose left
and right kernels agree (`L_*` of Lemma leadminor: both kernels are `𝒦(T)`), there are a polynomial `n × q` matrix
`U` and an invertible `C` with `L = U C Uᵀ` (`exists_colBasis`), where
* the columns of `U` are a basis of the polynomial vectors of the column space (saturated), so the maximal minors
  of `U` have no common nonunit factor;
* the left kernel of `L` is the kernel of `Uᵀ`.
Consequently every minor of order `q` of `L` is `det C · det U_I · det U_J` (`minor_eq`).
-/

open Polynomial Matrix Module

noncomputable section

namespace Claim4

variable {F : Type*} [Field F]

local notation "Rt" => FractionRing F[X]

local notation "φ" => algebraMap F[X] (FractionRing F[X])

/-- clearing the denominators of a matrix -/
theorem exists_clear_mat {n : ℕ} (L : Matrix (Fin n) (Fin n) Rt) :
    ∃ (d : F[X]) (L₀ : Matrix (Fin n) (Fin n) F[X]), d ≠ 0 ∧ L₀.map φ = φ d • L := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors F[X]) Finset.univ
    (fun p : Fin n × Fin n => L p.1 p.2)
  choose y hy using fun p => hb p (Finset.mem_univ p)
  refine ⟨b, Matrix.of fun i j => y (i, j), nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hy (i, j), Algebra.smul_def]

theorem phi_ne_zero {d : F[X]} (hd : d ≠ 0) : φ d ≠ 0 := by
  rw [Ne, ← map_zero φ]; exact fun h => hd (IsFractionRing.injective F[X] Rt h)

/-- a square matrix with zero determinant has rank below its size -/
theorem rank_lt_of_det_eq_zero {K : Type*} [Field K] {q : ℕ} (C : Matrix (Fin q) (Fin q) K) (h : C.det = 0) :
    C.rank < q := by
  obtain ⟨v, hv, hCv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hker : LinearMap.ker C.mulVecLin ≠ ⊥ := by
    intro hb
    apply hv
    have : v ∈ LinearMap.ker C.mulVecLin := hCv
    rw [hb] at this; exact this
  have h1 := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at h1
  have h2 : 0 < finrank K (LinearMap.ker C.mulVecLin) :=
    Nat.pos_of_ne_zero fun h0 => hker (Submodule.finrank_eq_zero.1 h0)
  omega

/-- a matrix with independent columns has a left inverse -/
theorem exists_left_inv {K : Type*} [Field K] {n q : ℕ} (U : Matrix (Fin n) (Fin q) K)
    (hU : LinearIndependent K U.col) : ∃ P : Matrix (Fin q) (Fin n) K, P * U = 1 := by
  classical
  obtain ⟨I, -, hI⟩ := PolyBasis.exists_det_submatrix_ne_zero U hU
  let S : Matrix (Fin q) (Fin n) K := Matrix.of fun a v => if v = I a then 1 else 0
  have hSU : S * U = U.submatrix I id := by
    ext a b; simp [S, Matrix.mul_apply]
  refine ⟨(U.submatrix I id)⁻¹ * S, ?_⟩
  rw [Matrix.mul_assoc, hSU, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hI)]

/-- **the saturated column basis** -/
theorem exists_colBasis {n : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (q : ℕ) (hrank : L.rank = q)
    (hker : ∀ y, y ᵥ* L = 0 ↔ L *ᵥ y = 0) :
    ∃ (U : Matrix (Fin n) (Fin q) F[X]) (C : Matrix (Fin q) (Fin q) Rt),
      LinearIndependent Rt (U.map φ).col ∧ C.det ≠ 0 ∧ L = U.map φ * C * (U.map φ)ᵀ ∧
      (∀ p : F[X], (∀ I : Fin q → Fin n, p ∣ (U.submatrix I id).det) → IsUnit p) ∧
      (∀ y, y ᵥ* L = 0 ↔ (U.map φ)ᵀ *ᵥ y = 0) := by
  classical
  have hinj := IsFractionRing.injective F[X] Rt
  obtain ⟨d, L₀, hd, hL₀⟩ := exists_clear_mat L
  have hd' := phi_ne_zero hd
  -- the left kernel as a polynomial kernel
  obtain ⟨κ, Yb, -, hMY, -, hspY, hindY⟩ := exists_satBasis L₀ᵀ
  have hL₀T : (L₀ᵀ).map φ = φ d • Lᵀ := by rw [Matrix.transpose_map, hL₀, Matrix.transpose_smul]
  have hleft : ∀ y, y ᵥ* L = 0 ↔ (L₀ᵀ).map φ *ᵥ y = 0 := by
    intro y
    rw [hL₀T, Matrix.smul_mulVec, Matrix.mulVec_transpose]
    constructor
    · intro h; rw [h, smul_zero]
    · intro h; exact (smul_eq_zero.1 h).resolve_left hd'
  have hYbL : (Yb.map φ)ᵀ * L = 0 := by
    have h0 : (L₀ᵀ).map φ * Yb.map φ = 0 := by rw [← Matrix.map_mul, hMY, Matrix.map_zero _ (map_zero φ)]
    ext j i
    have hj : (Yb.map φ).col j ᵥ* L = 0 := (hleft _).2 (by
      funext a; have := congrFun (congrFun h0 a) j; simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Matrix.col_apply] using this)
    have := congrFun hj i
    simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.col_apply] using this
  have hLYb : L * Yb.map φ = 0 := by
    ext i j
    have hj : L *ᵥ (Yb.map φ).col j = 0 := (hker _).1 (by
      funext a; have := congrFun (congrFun hYbL j) a; simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct,
        Matrix.col_apply] using this)
    have := congrFun hj i
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using this
  have hκ : κ + q = n := by
    have h := card_add_rank ((L₀ᵀ).map φ) (Yb.map φ) (by rw [← Matrix.map_mul, hMY,
      Matrix.map_zero _ (map_zero φ)]) hspY hindY
    have hs : (φ d • Lᵀ).rank = Lᵀ.rank := by
      rw [show φ d • Lᵀ = (φ d • (1 : Matrix (Fin n) (Fin n) Rt)) * Lᵀ by rw [Matrix.smul_mul, Matrix.one_mul]]
      exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by
        rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact (isUnit_iff_ne_zero.2 hd').pow _)
    rwa [hL₀T, hs, Matrix.rank_transpose, hrank] at h
  -- the column space as a polynomial kernel
  obtain ⟨q', U, hindU, hMU, hsatU, hspU, hindU'⟩ := exists_satBasis Ybᵀ
  have hq' : q' = q := by
    have h := card_add_rank ((Ybᵀ).map φ) (U.map φ) (by rw [← Matrix.map_mul, hMU,
      Matrix.map_zero _ (map_zero φ)]) hspU hindU'
    have hr : ((Ybᵀ).map φ).rank = κ := by
      rw [Matrix.transpose_map, Matrix.rank_transpose, ← Matrix.finrank_span_range_col,
        finrank_span_eq_card hindY, Fintype.card_fin]
    omega
  subst q'
  -- columns and rows of `L` lie in the span of `U`
  have hcolspan : ∀ v : Fin n → Rt, (Yb.map φ)ᵀ *ᵥ v = 0 → ∃ b, v = U.map φ *ᵥ b := by
    intro v hv; exact hspU v (by rw [Matrix.transpose_map]; exact hv)
  choose X hX using fun j : Fin n => hcolspan (L.col j) (by
    funext a; have := congrFun (congrFun hYbL a) j
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using this)
  choose X' hX' using fun i : Fin n => hcolspan (L.row i) (by
    funext a; have := congrFun (congrFun hLYb i) a
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.row_apply, Matrix.transpose_apply,
      mul_comm] using this)
  have hLX : L = U.map φ * Matrix.of (fun a j => X j a) := by
    ext i j; have := congrFun (hX j) i
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using this
  have hLX' : L = Matrix.of (fun i a => X' i a) * (U.map φ)ᵀ := by
    ext i j; have := congrFun (hX' i) j
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.row_apply, mul_comm] using this
  obtain ⟨P, hP⟩ := exists_left_inv (U.map φ) hindU'
  set C := P * Matrix.of (fun i a => X' i a)
  have hLC : L = U.map φ * C * (U.map φ)ᵀ := by
    have h1 : Matrix.of (fun a j => X j a) = P * L := by
      rw [hLX, ← Matrix.mul_assoc, hP, Matrix.one_mul]
    rw [hLX, h1]
    conv_lhs => rw [hLX']
    simp only [C, Matrix.mul_assoc]
  have hC : C.det ≠ 0 := by
    intro h0
    have h1 := rank_lt_of_det_eq_zero C h0
    have h2 : L.rank ≤ C.rank := by
      rw [hLC]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega
  refine ⟨U, C, hindU', hC, hLC, fun p hp => PolyBasis.minors_coprime_of_saturated Ybᵀ U hindU hMU hsatU p hp,
    fun y => ?_⟩
  -- the left kernel is the kernel of `Uᵀ`
  have hUT : ∀ w : Fin q → Rt, w ᵥ* (U.map φ)ᵀ = 0 → w = 0 := by
    intro w hw
    have := congrArg (fun z => P *ᵥ z) (show (U.map φ) *ᵥ w = 0 by
      rw [← Matrix.vecMul_transpose]; exact hw)
    simp only [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hCinv : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  constructor
  · intro h
    rw [hLC, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at h
    have h1 := hUT _ h
    have h2 : y ᵥ* U.map φ = 0 := by
      have := congrArg (fun z => z ᵥ* C⁻¹) h1
      simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at this
      rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCinv, Matrix.mul_one] at this
    rw [Matrix.mulVec_transpose]; exact h2
  · intro h
    rw [Matrix.mulVec_transpose] at h
    rw [hLC, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul, Matrix.zero_vecMul]

/-- the minors of `U C Uᵀ` -/
theorem minor_eq {n q : ℕ} (U : Matrix (Fin n) (Fin q) Rt) (C : Matrix (Fin q) (Fin q) Rt)
    (I J : Fin q → Fin n) :
    ((U * C * Uᵀ).submatrix I J).det = (U.submatrix I id).det * C.det * (U.submatrix J id).det := by
  have : (U * C * Uᵀ).submatrix I J = U.submatrix I id * C * (U.submatrix J id)ᵀ := by
    ext a b; simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [this, det_mul, det_mul, det_transpose]

end Claim4
