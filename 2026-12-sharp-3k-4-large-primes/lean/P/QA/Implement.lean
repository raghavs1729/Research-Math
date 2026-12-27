import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# QA/Implement — `φ_j` is implemented by a unitary map (w3-mono.tex, proof of `thm:w3-blocks`, l.270–292)

**Statement** (`implement`). Let `w, w'` be unit vectors of `ℂ^m`, `R_w = 1 + (i − 1) w w*` (the reflection
`I + (e^{2πia} − 1) w w*` at `a = 1/4`), and `Φ` a linear map of `m × m` matrices that, on traceless matrices,
preserves brackets and adjoints, intertwines `Ad R_w` with `Ad R_{w'}`, and preserves the trace form
`tr(XY)`. Then `Φ X = T X T*` for every traceless `X`, with `T` unitary and `T w = w'`.

Steps as in the source: `Φ` maps the `−i`-eigenspace `{y w* : y ⊥ w}` of `Ad R_w` onto that of `Ad R_{w'}`,
defining `ψ` with `Φ(y w*) = ψ(y) w'*`; the trace form makes `ψ` isometric; `T = (w ↦ w') ⊕ ψ`; and the
elements `y w*`, `w y*` and their brackets span the traceless matrices.
-/

open Matrix Complex

namespace QA

variable {m : ℕ}

local notation "Mat" => Matrix (Fin m) (Fin m) ℂ
local notation "Vec" => Fin m → ℂ

/-- `y z*` -/
def outer (y z : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ := vecMulVec y (star z)

theorem outer_apply (y z : Vec) (i j : Fin m) : outer y z i j = y i * star (z j) := rfl

theorem outer_mulVec (y z u : Vec) : outer y z *ᵥ u = (star z ⬝ᵥ u) • y := by
  ext i
  simp only [outer, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem outer_mul_outer (y z u v : Vec) : outer y z * outer u v = (star z ⬝ᵥ u) • outer y v := by
  ext i j
  simp only [outer, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem mul_outer (A : Mat) (y z : Vec) : A * outer y z = outer (A *ᵥ y) z := by
  ext i j
  simp only [outer, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem outer_mul (A : Mat) (y z : Vec) : outer y z * A = outer y (Aᴴ *ᵥ z) := by
  ext i j
  simp only [outer, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem conjTranspose_outer (y z : Vec) : (outer y z)ᴴ = outer z y := by
  ext i j; simp [outer_apply, conjTranspose_apply, mul_comm]

theorem trace_outer (y z : Vec) : (outer y z).trace = star z ⬝ᵥ y := by
  simp only [Matrix.trace, diag, outer_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem outer_smul_left (c : ℂ) (y z : Vec) : outer (c • y) z = c • outer y z := by
  ext i j; simp [outer_apply, mul_assoc]

theorem outer_smul_right (c : ℂ) (y z : Vec) : outer y (c • z) = star c • outer y z := by
  ext i j; simp [outer_apply, mul_left_comm]

theorem outer_add_left (y y' z : Vec) : outer (y + y') z = outer y z + outer y' z := by
  ext i j; simp [outer_apply, add_mul]

theorem outer_sub_left (y y' z : Vec) : outer (y - y') z = outer y z - outer y' z := by
  ext i j; simp [outer_apply, sub_mul]

/-- the reflection `R_w = 1 + (i − 1) w w*` and its inverse -/
def Rf (w : Vec) : Mat := 1 + (I - 1) • outer w w
def Rfi (w : Vec) : Mat := 1 + (-I - 1) • outer w w

theorem Rf_mulVec (w v : Vec) : Rf w *ᵥ v = v + ((I - 1) * (star w ⬝ᵥ v)) • w := by
  rw [Rf, add_mulVec, one_mulVec, smul_mulVec, outer_mulVec, smul_smul]

theorem Rfi_mulVec (w v : Vec) : Rfi w *ᵥ v = v + ((-I - 1) * (star w ⬝ᵥ v)) • w := by
  rw [Rfi, add_mulVec, one_mulVec, smul_mulVec, outer_mulVec, smul_smul]

theorem conjTranspose_Rfi (w : Vec) : (Rfi w)ᴴ = Rf w := by
  rw [Rfi, Rf, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_outer]
  congr 2
  simp

/-- `Ad R_w (y w*) = −i y w*` for `y ⊥ w` -/
theorem Ad_outer {w y : Vec} (hw : star w ⬝ᵥ w = 1) (hy : star w ⬝ᵥ y = 0) :
    Rf w * outer y w * Rfi w = (-I) • outer y w := by
  rw [mul_outer, Rf_mulVec, hy, mul_zero, zero_smul, add_zero, outer_mul, conjTranspose_Rfi, Rf_mulVec, hw,
    mul_one]
  have : w + (I - 1) • w = I • w := by rw [← one_smul ℂ w, smul_smul, ← add_smul]; simp
  rw [this, outer_smul_right]
  simp

theorem Rfi_self {w : Vec} (hw : star w ⬝ᵥ w = 1) : Rfi w *ᵥ w = (-I) • w := by
  rw [Rfi_mulVec, hw, mul_one, ← one_smul ℂ w, smul_smul, smul_smul, ← add_smul]; simp

theorem Rfi_perp {w u : Vec} (hu : star w ⬝ᵥ u = 0) : Rfi w *ᵥ u = u := by
  rw [Rfi_mulVec, hu, mul_zero, zero_smul, add_zero]

/-- **the eigenspace step**: a matrix with `Ad R_{w'} Z = −i Z` is `y' w'*` with `y' = Z w' ⊥ w'` -/
theorem eig {w' : Vec} (hw' : star w' ⬝ᵥ w' = 1) {Z : Mat} (hZ : Rf w' * Z * Rfi w' = (-I) • Z) :
    Z = outer (Z *ᵥ w') w' ∧ star w' ⬝ᵥ (Z *ᵥ w') = 0 := by
  have hI1 : (I - 1 : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  -- `Z w' ⊥ w'`
  have h1 : star w' ⬝ᵥ (Z *ᵥ w') = 0 := by
    have e := congrArg (fun M => M *ᵥ w') hZ
    simp only [← mulVec_mulVec, Rfi_self hw', mulVec_smul, smul_mulVec] at e
    have e2 : Rf w' *ᵥ (Z *ᵥ w') = Z *ᵥ w' := smul_right_injective _ (neg_ne_zero.mpr I_ne_zero) e
    rw [Rf_mulVec] at e2
    have e3 := congrArg (fun v => star w' ⬝ᵥ v) e2
    simp only [dotProduct_add, dotProduct_smul, hw', smul_eq_mul, mul_one, add_eq_left] at e3
    exact (mul_eq_zero.mp e3).resolve_left hI1
  -- `Z u = 0` for `u ⊥ w'`
  have h2 : ∀ u, star w' ⬝ᵥ u = 0 → Z *ᵥ u = 0 := by
    intro u hu
    have e := congrArg (fun M => M *ᵥ u) hZ
    simp only [← mulVec_mulVec, Rfi_perp hu, smul_mulVec, Rf_mulVec] at e
    have e3 := congrArg (fun v => star w' ⬝ᵥ v) e
    simp only [dotProduct_add, dotProduct_smul, hw', smul_eq_mul, mul_one] at e3
    have hz : star w' ⬝ᵥ (Z *ᵥ u) = 0 := by
      have : (2 * I) * (star w' ⬝ᵥ (Z *ᵥ u)) = 0 := by linear_combination e3
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    rw [hz, mul_zero, zero_smul, add_zero] at e
    have : (1 + I) • (Z *ᵥ u) = 0 := by
      rw [add_smul, one_smul]; nth_rewrite 1 [e]; rw [neg_smul, neg_add_cancel]
    refine (smul_eq_zero.mp this).resolve_left ?_
    intro h; have := congrArg Complex.re h; simp at this
  refine ⟨?_, h1⟩
  ext i j
  set e : Vec := Pi.single j 1
  have hu : star w' ⬝ᵥ (e - (star w' ⬝ᵥ e) • w') = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hw', smul_eq_mul, mul_one, sub_self]
  have hZe : Z *ᵥ e = (star w' ⬝ᵥ e) • (Z *ᵥ w') := by
    have := h2 _ hu
    rw [mulVec_sub, mulVec_smul, sub_eq_zero] at this
    exact this
  have hij : Z i j = (Z *ᵥ e) i := by simp [e, mulVec, dotProduct, Pi.single_apply]
  rw [hij, hZe, outer_apply]
  simp [e, dotProduct, Pi.single_apply, mul_comm]

section decomp

variable {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1)
include hw

theorem Pm_mul_Pm : outer w w * outer w w = outer w w := by rw [outer_mul_outer, hw, one_smul]

theorem Pm_mul_Qm : outer w w * (1 - outer w w) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, Pm_mul_Pm hw, sub_self]

theorem Qm_mul_Pm : (1 - outer w w) * outer w w = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, Pm_mul_Pm hw, sub_self]

theorem Qm_mul_Qm : (1 - outer w w) * (1 - outer w w) = 1 - outer w w := by
  rw [Matrix.sub_mul, Matrix.one_mul, Pm_mul_Qm hw, sub_zero]

theorem perp_Qm (v : Vec) : star w ⬝ᵥ ((1 - outer w w) *ᵥ v) = 0 := by
  rw [sub_mulVec, one_mulVec, outer_mulVec, dotProduct_sub, dotProduct_smul, hw, smul_eq_mul, mul_one, sub_self]

omit hw in
theorem conjTranspose_Qm : (1 - outer w w)ᴴ = 1 - outer w w := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_outer]

omit hw in
theorem sum_outer_single (M : Mat) : ∑ k, outer (M *ᵥ Pi.single k 1) (Pi.single k 1) = M := by
  ext i j
  simp only [Matrix.sum_apply, outer_apply, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, star_ite, star_one, star_zero]
  simp

/-- **every traceless matrix is `(Q X w) w* + w (Q X* w)* + Σ_k [y_k w*, w y'_k*]`**, with all vectors
orthogonal to `w` -/
theorem decomp {X : Mat} (hX : X.trace = 0) :
    X = outer ((1 - outer w w) *ᵥ (X *ᵥ w)) w + outer w ((1 - outer w w) *ᵥ (Xᴴ *ᵥ w)) +
      ∑ k, (outer (((1 - outer w w) * X * (1 - outer w w)) *ᵥ Pi.single k 1) w *
          outer w ((1 - outer w w) *ᵥ Pi.single k 1) -
        outer w ((1 - outer w w) *ᵥ Pi.single k 1) *
          outer (((1 - outer w w) * X * (1 - outer w w)) *ᵥ Pi.single k 1) w) := by
  set P := outer w w
  set Q : Mat := 1 - outer w w
  set M := Q * X * Q
  -- the three pieces
  have hA : outer (Q *ᵥ (X *ᵥ w)) w = Q * X * P := by
    rw [mulVec_mulVec, ← mul_outer]
  have hQH : Qᴴ = Q := conjTranspose_Qm
  have hB : outer w (Q *ᵥ (Xᴴ *ᵥ w)) = P * X * Q := by
    rw [show P = outer w w from rfl, outer_mul, outer_mul, hQH]
  have hbr : ∀ k, outer (M *ᵥ Pi.single k 1) w * outer w (Q *ᵥ Pi.single k 1) -
      outer w (Q *ᵥ Pi.single k 1) * outer (M *ᵥ Pi.single k 1) w =
      outer (M *ᵥ Pi.single k 1) (Q *ᵥ Pi.single k 1) -
        (star (Q *ᵥ Pi.single k 1) ⬝ᵥ (M *ᵥ Pi.single k 1)) • P := by
    intro k; rw [outer_mul_outer, outer_mul_outer, hw, one_smul]
  have hsum1 : ∑ k, outer (M *ᵥ Pi.single k 1) (Q *ᵥ Pi.single k 1) = M := by
    have : ∀ k, outer (M *ᵥ Pi.single k 1) (Q *ᵥ Pi.single k 1) =
        outer (M *ᵥ Pi.single k 1) (Pi.single k 1) * Q := fun k => by
      rw [outer_mul, hQH]
    simp only [this, ← Finset.sum_mul, sum_outer_single]
    simp only [M, Matrix.mul_assoc, Qm_mul_Qm hw, Q]
  have hsum2 : ∑ k, star (Q *ᵥ Pi.single k 1) ⬝ᵥ (M *ᵥ Pi.single k 1) = M.trace := by
    conv_rhs => rw [← hsum1]
    rw [trace_sum]
    exact Finset.sum_congr rfl fun k _ => (trace_outer _ _).symm
  -- `X = QXP + PXQ + QXQ + PXP`, and `PXP = −tr(QXQ) P`
  have hsplit : X = Q * X * P + P * X * Q + M + P * X * P := by
    have h1 : Q + P = 1 := sub_add_cancel 1 P
    calc X = (Q + P) * X * (Q + P) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [M, Matrix.add_mul, Matrix.mul_add]; abel
  have hPXP : P * X * P = (star w ⬝ᵥ (X *ᵥ w)) • P := by
    rw [Matrix.mul_assoc, mul_outer, outer_mul_outer]
  have htr : M.trace + star w ⬝ᵥ (X *ᵥ w) = 0 := by
    have e := congrArg Matrix.trace hsplit
    rw [hX, trace_add, trace_add, trace_add, hPXP, trace_smul, trace_outer, hw, smul_eq_mul, mul_one] at e
    have t1 : (Q * X * P).trace = 0 := by
      rw [trace_mul_cycle, Pm_mul_Qm hw, Matrix.zero_mul, trace_zero]
    have t2 : (P * X * Q).trace = 0 := by
      rw [trace_mul_cycle, Qm_mul_Pm hw, Matrix.zero_mul, trace_zero]
    rw [t1, t2, zero_add, zero_add] at e
    exact e.symm
  have hwX : star w ⬝ᵥ (X *ᵥ w) = -M.trace := by linear_combination htr
  rw [hPXP, hwX, neg_smul] at hsplit
  rw [hA, hB, Finset.sum_congr rfl (fun k _ => hbr k), Finset.sum_sub_distrib, hsum1, ← Finset.sum_smul,
    hsum2]
  clear_value P Q M
  conv_lhs => rw [hsplit]
  abel

end decomp

theorem conj_dot (x e : Fin m → ℂ) : star x ⬝ᵥ e = star (star e ⬝ᵥ x) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem inner_decomp {e x y : Fin m → ℂ} (a b : ℂ) (he : star e ⬝ᵥ e = 1) (hx : star e ⬝ᵥ x = 0)
    (hy : star e ⬝ᵥ y = 0) : star (a • e + x) ⬝ᵥ (b • e + y) = star a * b + star x ⬝ᵥ y := by
  have hx' : star x ⬝ᵥ e = 0 := by rw [conj_dot, hx, star_zero]
  have hs : star (a • e + x) = star a • star e + star x := by funext i; simp [Pi.star_apply]
  rw [hs]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, he, hy,
    hx', smul_eq_mul, mul_one, mul_zero, add_zero]
  ring

/-- **`φ_j` is implemented by a unitary map** -/
theorem implement {w w' : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) (hw' : star w' ⬝ᵥ w' = 1)
    (Φ : Mat →ₗ[ℂ] Mat)
    (hbr : ∀ X Y : Mat, X.trace = 0 → Y.trace = 0 → Φ (X * Y - Y * X) = Φ X * Φ Y - Φ Y * Φ X)
    (hstar : ∀ X : Mat, X.trace = 0 → Φ Xᴴ = (Φ X)ᴴ)
    (hR : ∀ X : Mat, X.trace = 0 → Φ (Rf w * X * Rfi w) = Rf w' * Φ X * Rfi w')
    (htr : ∀ X Y : Mat, X.trace = 0 → Y.trace = 0 → (Φ X * Φ Y).trace = (X * Y).trace) :
    ∃ T : Mat, Tᴴ * T = 1 ∧ T *ᵥ w = w' ∧ ∀ X : Mat, X.trace = 0 → Φ X = T * X * Tᴴ := by
  set Q : Mat := 1 - outer w w
  have perp : ∀ v, star w ⬝ᵥ (Q *ᵥ v) = 0 := perp_Qm hw
  have Qperp : ∀ y, star w ⬝ᵥ y = 0 → Q *ᵥ y = y := fun y h => by
    rw [sub_mulVec, one_mulVec, outer_mulVec, h, zero_smul, sub_zero]
  have tr0 : ∀ y, star w ⬝ᵥ y = 0 → (outer y w).trace = 0 := fun y h => by rw [trace_outer]; exact h
  have tr0' : ∀ y, star w ⬝ᵥ y = 0 → (outer w y).trace = 0 := fun y h => by
    rw [trace_outer, conj_dot, h, star_zero]
  -- the eigenspace step
  have heig : ∀ y, star w ⬝ᵥ y = 0 →
      Φ (outer y w) = outer (Φ (outer y w) *ᵥ w') w' ∧ star w' ⬝ᵥ (Φ (outer y w) *ᵥ w') = 0 := by
    intro y hy
    apply eig hw'
    rw [← hR _ (tr0 y hy), Ad_outer hw hy, map_smul]
  -- `ψ`
  let ψ : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun v => Φ (outer (Q *ᵥ v) w) *ᵥ w'
      map_add' := fun u v => by simp only [mulVec_add, outer_add_left, map_add, add_mulVec]
      map_smul' := fun c v => by
        simp only [mulVec_smul, outer_smul_left, map_smul, smul_mulVec, RingHom.id_apply] }
  have hψ : ∀ v, ψ v = Φ (outer (Q *ᵥ v) w) *ᵥ w' := fun v => rfl
  have hψperp : ∀ v, star w' ⬝ᵥ ψ v = 0 := fun v => (heig _ (perp v)).2
  have hψy : ∀ y, star w ⬝ᵥ y = 0 → Φ (outer y w) = outer (ψ y) w' := fun y hy => by
    rw [hψ, Qperp y hy]; exact (heig y hy).1
  have hψQ : ∀ v, ψ (Q *ᵥ v) = ψ v := fun v => by rw [hψ, hψ, Qperp _ (perp v)]
  have hΦw : ∀ y, star w ⬝ᵥ y = 0 → Φ (outer w y) = outer w' (ψ y) := fun y hy => by
    rw [← conjTranspose_outer, hstar _ (tr0 y hy), hψy y hy, conjTranspose_outer]
  -- `ψ` is isometric on `w^⊥`
  have hisom : ∀ y y', star w ⬝ᵥ y = 0 → star w ⬝ᵥ y' = 0 → star (ψ y) ⬝ᵥ ψ y' = star y ⬝ᵥ y' := by
    intro y y' hy hy'
    have := htr _ _ (tr0 y' hy') (tr0' y hy)
    rw [hψy y' hy', hΦw y hy, outer_mul_outer, outer_mul_outer, hw', hw, one_smul, one_smul, trace_outer,
      trace_outer] at this
    exact this
  -- `T = (w ↦ w') ⊕ ψ`
  let TL : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun v => (star w ⬝ᵥ v) • w' + ψ v
      map_add' := fun u v => by rw [dotProduct_add, add_smul, map_add]; abel
      map_smul' := fun c v => by
        rw [dotProduct_smul, smul_eq_mul, mul_smul, map_smul, RingHom.id_apply, smul_add] }
  set T : Mat := LinearMap.toMatrix' TL
  have hT : ∀ v, T *ᵥ v = (star w ⬝ᵥ v) • w' + ψ v := fun v => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hdecomp : ∀ v, v = (star w ⬝ᵥ v) • w + Q *ᵥ v := fun v => by
    rw [sub_mulVec, one_mulVec, outer_mulVec]; abel
  have hTinner : ∀ u v, star (T *ᵥ v) ⬝ᵥ (T *ᵥ u) = star v ⬝ᵥ u := by
    intro u v
    rw [hT, hT, inner_decomp _ _ hw' (hψperp v) (hψperp u), ← hψQ u, ← hψQ v,
      hisom _ _ (perp v) (perp u)]
    conv_rhs => rw [hdecomp v, hdecomp u]
    rw [inner_decomp _ _ hw (perp v) (perp u)]
  have hTT : Tᴴ * T = 1 := by
    ext i j
    have := hTinner (Pi.single j 1) (Pi.single i 1)
    simp only [mulVec_single_one] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    convert this using 1
    · simp [dotProduct, conjTranspose_apply, col]
    · simp [dotProduct, Pi.single_apply, eq_comm]
  have hTw : T *ᵥ w = w' := by
    rw [hT, hw, one_smul, hψ]
    have : Q *ᵥ w = 0 := by rw [sub_mulVec, one_mulVec, outer_mulVec, hw, one_smul, sub_self]
    rw [this]
    have h0 : outer (0 : Fin m → ℂ) w = 0 := by ext i j; simp [outer_apply]
    rw [h0, map_zero, zero_mulVec, add_zero]
  have hTy : ∀ y, star w ⬝ᵥ y = 0 → T *ᵥ y = ψ y := fun y hy => by rw [hT, hy, zero_smul, zero_add]
  -- the generators
  have g1 : ∀ y, star w ⬝ᵥ y = 0 → Φ (outer y w) = T * outer y w * Tᴴ := fun y hy => by
    rw [mul_outer, outer_mul, conjTranspose_conjTranspose, hTw, hTy y hy, hψy y hy]
  have g2 : ∀ y, star w ⬝ᵥ y = 0 → Φ (outer w y) = T * outer w y * Tᴴ := fun y hy => by
    rw [mul_outer, outer_mul, conjTranspose_conjTranspose, hTw, hTy y hy, hΦw y hy]
  have g3 : ∀ y y', star w ⬝ᵥ y = 0 → star w ⬝ᵥ y' = 0 →
      Φ (outer y w * outer w y' - outer w y' * outer y w) =
        T * (outer y w * outer w y' - outer w y' * outer y w) * Tᴴ := fun y y' hy hy' => by
    rw [hbr _ _ (tr0 y hy) (tr0' y' hy'), g1 y hy, g2 y' hy']
    have e : ∀ A B : Mat, T * A * Tᴴ * (T * B * Tᴴ) = T * (A * B) * Tᴴ := fun A B => by
      calc T * A * Tᴴ * (T * B * Tᴴ) = T * A * (Tᴴ * T) * B * Tᴴ := by simp only [Matrix.mul_assoc]
        _ = T * (A * B) * Tᴴ := by rw [hTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e, e, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine ⟨T, hTT, hTw, fun X hX => ?_⟩
  have hA := g1 ((1 - outer w w) *ᵥ (X *ᵥ w)) (perp _)
  have hB := g2 ((1 - outer w w) *ᵥ (Xᴴ *ᵥ w)) (perp _)
  have hperpM : ∀ k, star w ⬝ᵥ (((1 - outer w w) * X * (1 - outer w w)) *ᵥ Pi.single k 1) = 0 := by
    intro k; rw [Matrix.mul_assoc, ← mulVec_mulVec]; exact perp _
  have hC := fun k => g3 (((1 - outer w w) * X * (1 - outer w w)) *ᵥ Pi.single k 1)
    ((1 - outer w w) *ᵥ Pi.single k 1) (hperpM k) (perp (Pi.single k 1))
  clear_value T ψ TL Q
  rw [decomp hw hX, map_add, map_add, map_sum, hA, hB, Finset.sum_congr rfl (fun k _ => hC k), Matrix.mul_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]

end QA
