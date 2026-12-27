import P.Claim4.ColBasis

/-!
# Two-sided version of ColBasis: `L = U C Vᵀ` (no symmetry of the kernels)

For `L` over `F(T)` of rank `q`: `U` a saturated polynomial basis of the column space, `V` one of the row space,
`C` invertible, `L = U C Vᵀ`; the left kernel is `ker Uᵀ` and the right kernel is `ker Vᵀ`
(`exists_colRowBasis`). Used for the count with left and right sections separately (`n_L + n_R`,
secondsections.md l.184–212), which needs no symmetry of the quadratic coefficient `Γ`.
-/

open Polynomial Matrix Module

noncomputable section

namespace Claim4

variable {F : Type*} [Field F]

local notation "Rt" => FractionRing F[X]

local notation "φ" => algebraMap F[X] (FractionRing F[X])

/-- a saturated polynomial basis of the column space of a rank-`q` matrix -/
theorem exists_colSat {n m : ℕ} (L : Matrix (Fin n) (Fin m) Rt) (q : ℕ) (hrank : L.rank = q) :
    ∃ (U : Matrix (Fin n) (Fin q) F[X]) (X' : Matrix (Fin q) (Fin m) Rt),
      LinearIndependent Rt (U.map φ).col ∧ L = U.map φ * X' ∧
      (∀ p : F[X], (∀ I : Fin q → Fin n, p ∣ (U.submatrix I id).det) → IsUnit p) ∧
      (∀ y, y ᵥ* L = 0 ↔ (U.map φ)ᵀ *ᵥ y = 0) := by
  classical
  have hinj := IsFractionRing.injective F[X] Rt
  -- clear denominators
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors F[X]) Finset.univ
    (fun p : Fin n × Fin m => L p.1 p.2)
  choose z hz using fun p => hb p (Finset.mem_univ p)
  set d : F[X] := (b : F[X])
  have hd : d ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hd' := phi_ne_zero hd
  set L₀ : Matrix (Fin n) (Fin m) F[X] := Matrix.of fun i j => z (i, j)
  have hL₀ : L₀.map φ = φ d • L := by
    ext i j; simp only [L₀, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hz (i, j), Algebra.smul_def]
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
    refine Matrix.ext fun j i => ?_
    have hj : (Yb.map φ).col j ᵥ* L = 0 := (hleft _).2 (by
      funext a; have := congrFun (congrFun h0 a) j; simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Matrix.col_apply] using this)
    have := congrFun hj i
    simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.col_apply] using this
  have hκ : κ + q = n := by
    have h := card_add_rank ((L₀ᵀ).map φ) (Yb.map φ) (by rw [← Matrix.map_mul, hMY,
      Matrix.map_zero _ (map_zero φ)]) hspY hindY
    have hs : (φ d • Lᵀ).rank = Lᵀ.rank := by
      rw [show φ d • Lᵀ = (φ d • (1 : Matrix (Fin m) (Fin m) Rt)) * Lᵀ by rw [Matrix.smul_mul, Matrix.one_mul]]
      exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by
        rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact (isUnit_iff_ne_zero.2 hd').pow _)
    rwa [hL₀T, hs, Matrix.rank_transpose, hrank] at h
  obtain ⟨q', U, hindU, hMU, hsatU, hspU, hindU'⟩ := exists_satBasis Ybᵀ
  have hq' : q' = q := by
    have h := card_add_rank ((Ybᵀ).map φ) (U.map φ) (by rw [← Matrix.map_mul, hMU,
      Matrix.map_zero _ (map_zero φ)]) hspU hindU'
    have hr : ((Ybᵀ).map φ).rank = κ := by
      rw [Matrix.transpose_map, Matrix.rank_transpose, ← Matrix.finrank_span_range_col,
        finrank_span_eq_card hindY, Fintype.card_fin]
    omega
  subst q'
  choose X hX using fun j : Fin m => hspU (L.col j) (by
    rw [Matrix.transpose_map]
    funext a; have := congrFun (congrFun hYbL a) j
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using this)
  have hLX : L = U.map φ * Matrix.of (fun a j => X j a) := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (hX j) i
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using this
  refine ⟨U, _, hindU', hLX, fun p hp => PolyBasis.minors_coprime_of_saturated Ybᵀ U hindU hMU hsatU p hp,
    fun y => ?_⟩
  -- the left kernel is the kernel of `Uᵀ`: `Uᵀ` has the same kernel as `Ybᵀ`'s orthogonal
  rw [hleft]
  constructor
  · intro h
    -- `y` is a combination of the columns of `Yb`
    obtain ⟨c, rfl⟩ := hspY y h
    have h0 : (U.map φ)ᵀ * Yb.map φ = 0 := by
      have : (U.map φ)ᵀ * Yb.map φ = ((Ybᵀ * U)ᵀ).map φ := by
        refine Matrix.ext fun i j => ?_
        simp [Matrix.mul_apply, Matrix.transpose_apply, map_sum, mul_comm]
      rw [this, hMU, Matrix.transpose_zero, Matrix.map_zero _ (map_zero φ)]
    rw [Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  · intro h
    -- `yᵀ U = 0`; hence `yᵀ L = yᵀ U X = 0`
    have h1 : y ᵥ* L = 0 := by
      have h2 : y ᵥ* U.map φ = 0 := by rw [← Matrix.mulVec_transpose]; exact h
      rw [hLX, ← Matrix.vecMul_vecMul, h2, Matrix.zero_vecMul]
    exact (hleft y).1 h1

/-- **`L = U C Vᵀ`** -/
theorem exists_colRowBasis {n : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (q : ℕ) (hrank : L.rank = q) :
    ∃ (U V : Matrix (Fin n) (Fin q) F[X]) (C : Matrix (Fin q) (Fin q) Rt),
      LinearIndependent Rt (U.map φ).col ∧ LinearIndependent Rt (V.map φ).col ∧
      C.det ≠ 0 ∧ L = U.map φ * C * (V.map φ)ᵀ ∧
      (∀ p : F[X], (∀ I : Fin q → Fin n, p ∣ (U.submatrix I id).det) → IsUnit p) ∧
      (∀ p : F[X], (∀ I : Fin q → Fin n, p ∣ (V.submatrix I id).det) → IsUnit p) ∧
      (∀ y, y ᵥ* L = 0 ↔ (U.map φ)ᵀ *ᵥ y = 0) ∧
      (∀ y, L *ᵥ y = 0 ↔ (V.map φ)ᵀ *ᵥ y = 0) := by
  obtain ⟨U, X, hindU, hLX, hcopU, hkerU⟩ := exists_colSat L q hrank
  obtain ⟨V, X', hindV, hLX', hcopV, hkerV⟩ := exists_colSat Lᵀ q (by rw [Matrix.rank_transpose, hrank])
  obtain ⟨P, hP⟩ := exists_left_inv (U.map φ) hindU
  set C := P * X'ᵀ
  have hLC : L = U.map φ * C * (V.map φ)ᵀ := by
    have h1 : L = X'ᵀ * (V.map φ)ᵀ := by
      rw [← Matrix.transpose_mul, ← hLX', Matrix.transpose_transpose]
    have h2 : X = P * L := by rw [hLX, ← Matrix.mul_assoc, hP, Matrix.one_mul]
    rw [hLX, h2]
    conv_lhs => rw [h1]
    simp only [C, Matrix.mul_assoc]
  have hC : C.det ≠ 0 := by
    intro h0
    have h1 := rank_lt_of_det_eq_zero C h0
    have h2 : L.rank ≤ C.rank := by
      rw [hLC]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega
  refine ⟨U, V, C, hindU, hindV, hC, hLC, hcopU, hcopV, hkerU, fun y => ?_⟩
  rw [← hkerV, Matrix.vecMul_transpose]

/-- the minors of `U C Vᵀ` -/
theorem minor_eq₂ {n q : ℕ} (U V : Matrix (Fin n) (Fin q) Rt) (C : Matrix (Fin q) (Fin q) Rt)
    (I J : Fin q → Fin n) :
    ((U * C * Vᵀ).submatrix I J).det = (U.submatrix I id).det * C.det * (V.submatrix J id).det := by
  have : (U * C * Vᵀ).submatrix I J = U.submatrix I id * C * (V.submatrix J id)ᵀ := by
    ext a b; simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [this, det_mul, det_mul, det_transpose]

end Claim4
