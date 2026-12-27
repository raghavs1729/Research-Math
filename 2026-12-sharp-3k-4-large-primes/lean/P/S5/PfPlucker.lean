import P.Pfaffian.Alternating
import P.Pfaffian.Square
import P.Pfaffian.Orders
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# S5/PfPlucker — the Pfaffians of a skew matrix are proportional to the Plücker coordinates of its
kernel

For a skew matrix `ω` (`n × n`, over a field of characteristic `0`), a matrix `B` (`n × p`) of
independent kernel vectors and a principal Pfaffian `Pf(ω_{J₀}) ≠ 0` of order `q` with `p + q = n`,
there is `c ≠ 0` with `Pf(ω_J) = c · det[B | e_J]` for every injective `J : Fin q → n` (`pf_plucker`;
`det[B | e_J]` is, up to sign, the Plücker coordinate of the column space of `B` at the complement of
`J`). This is the statement "the dual `Ψ` of `ω^r` spans `Λ^p ker ω`" of graphroots.md l.188–192.

Proof (no exterior algebra): `[B | e_{J₀}]` is invertible; writing any `u = B A + e_{J₀} C`, both
`Pf(uᵀ ω u)` and `det[B | u]` are `det C` times their value at `u = e_{J₀}`.
-/

open Matrix

noncomputable section

namespace Circle.S5c

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- the matrix of the unit vectors `e_{J k}` -/
def eMat {q : ℕ} (J : Fin q → n) : Matrix n (Fin q) K := Matrix.of fun i k => if i = J k then 1 else 0

theorem eMat_transpose_mul_mul {q : ℕ} (ω : Matrix n n K) (J : Fin q → n) :
    (eMat J)ᵀ * ω * eMat J = ω.submatrix J J := by
  ext k l
  simp [eMat, Matrix.mul_apply, Matrix.transpose_apply]

theorem isAltMat_transpose_mul_mul [CharZero K] {m : Type*} [Fintype m] {ω : Matrix n n K}
    (hω : ω.IsAltMat) (w : Matrix n m K) : (wᵀ * ω * w).IsAltMat := by
  have hsw : ∀ k l, (wᵀ * ω * w) l k = -(wᵀ * ω * w) k l := by
    intro k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hω.2 i j]
    ring
  refine ⟨fun k => ?_, fun k l => hsw k l⟩
  have h := hsw k k
  have h2 : (2 : K) * (wᵀ * ω * w) k k = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `det[B | u]`, columns reordered by `e` -/
def plk {p q : ℕ} (e : n ≃ Fin p ⊕ Fin q) (B : Matrix n (Fin p) K) (u : Matrix n (Fin q) K) : K :=
  ((Matrix.fromCols B u).submatrix id e).det

theorem plk_mul {p q : ℕ} (e : n ≃ Fin p ⊕ Fin q) (B : Matrix n (Fin p) K) (w : Matrix n (Fin q) K)
    (A : Matrix (Fin p) (Fin q) K) (C : Matrix (Fin q) (Fin q) K) :
    plk e B (B * A + w * C) = plk e B w * C.det := by
  have h1 : Matrix.fromCols B (B * A + w * C) = Matrix.fromCols B w * Matrix.fromBlocks 1 A 0 C := by
    rw [fromCols_mul_fromBlocks]; simp
  unfold plk
  rw [h1, Matrix.submatrix_mul _ _ id e e e.bijective, det_mul, det_submatrix_equiv_self,
    det_fromBlocks_zero₂₁, det_one, one_mul]

theorem pf_gram_mul [CharZero K] {p q : ℕ} {ω : Matrix n n K} (hω : ω.IsAltMat)
    (B : Matrix n (Fin p) K) (hB : ω * B = 0) (w : Matrix n (Fin q) K)
    (A : Matrix (Fin p) (Fin q) K) (C : Matrix (Fin q) (Fin q) K) :
    pf ((B * A + w * C)ᵀ * ω * (B * A + w * C)) = C.det * pf (wᵀ * ω * w) := by
  have hBt : Bᵀ * ω = 0 := by
    have : Bᵀ * ω = -(ω * B)ᵀ := by
      rw [transpose_mul]
      have hωt : ωᵀ = -ω := by ext i j; simp [hω.2 i j]
      rw [hωt]; simp
    rw [this, hB, transpose_zero, neg_zero]
  have h : (B * A + w * C)ᵀ * ω * (B * A + w * C) = Cᵀ * (wᵀ * ω * w) * C := by
    have z1 : ∀ X : Matrix n (Fin q) K, Bᵀ * (ω * X) = 0 := fun X => by
      rw [← Matrix.mul_assoc, hBt, Matrix.zero_mul]
    have z2 : ω * (B * A) = 0 := by rw [← Matrix.mul_assoc, hB, Matrix.zero_mul]
    simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, z1, z2,
      Matrix.mul_zero, add_zero, zero_add]
  rw [h, pf_transpose_mul_mul (isAltMat_transpose_mul_mul hω w)]

/-- **Pfaffians and Plücker coordinates of the kernel** -/
theorem pf_plucker [CharZero K] {p q : ℕ} (e : n ≃ Fin p ⊕ Fin q) {ω : Matrix n n K}
    (hω : ω.IsAltMat) (B : Matrix n (Fin p) K) (hB : ω * B = 0)
    (hinj : ∀ a : Fin p → K, B *ᵥ a = 0 → a = 0) (J0 : Fin q → n)
    (hJ0 : pf (ω.submatrix J0 J0) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ J : Fin q → n, pf (ω.submatrix J J) = c * plk e B (eMat J) := by
  classical
  set w : Matrix n (Fin q) K := eMat J0
  set M : Matrix n n K := (Matrix.fromCols B w).submatrix id e with hM
  -- `[B | e_{J₀}]` is invertible
  have hdetJ : (ω.submatrix J0 J0).det ≠ 0 := by
    rw [← pf_sq (hω.submatrix J0)]; exact pow_ne_zero 2 hJ0
  have hM0 : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    set x : Fin p ⊕ Fin q → K := v ∘ e.symm
    have hx : Matrix.fromCols B w *ᵥ x = 0 := by
      have : M *ᵥ v = Matrix.fromCols B w *ᵥ x := by
        ext i
        simp only [hM, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, x, Function.comp]
        rw [← Equiv.sum_comp e]
        simp
      rw [← this, hv]
    rw [fromCols_mulVec] at hx
    set a : Fin p → K := x ∘ Sum.inl
    set b : Fin q → K := x ∘ Sum.inr
    have hab : B *ᵥ a + w *ᵥ b = 0 := hx
    have hwb : ω *ᵥ (w *ᵥ b) = 0 := by
      have : w *ᵥ b = -(B *ᵥ a) := eq_neg_of_add_eq_zero_right hab
      rw [this, mulVec_neg, mulVec_mulVec, hB, zero_mulVec, neg_zero]
    have hb : b = 0 := by
      have h1 : (ω.submatrix J0 J0) *ᵥ b = 0 := by
        rw [← eMat_transpose_mul_mul ω J0, ← mulVec_mulVec, ← mulVec_mulVec, hwb, mulVec_zero]
      by_contra hb0
      exact hdetJ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨b, hb0, h1⟩)
    have ha : a = 0 := by
      apply hinj
      rw [hb, mulVec_zero, add_zero] at hab
      exact hab
    apply hv0
    funext i
    have : x (e i) = 0 := by
      rcases h : e i with k | k
      · exact congrFun ha k
      · exact congrFun hb k
    simpa [x] using this
  -- every `u` is `B A + w C`
  have hdec : ∀ u : Matrix n (Fin q) K, ∃ (A : Matrix (Fin p) (Fin q) K) (C : Matrix (Fin q) (Fin q) K),
      u = B * A + w * C := by
    intro u
    set D : Matrix (Fin p ⊕ Fin q) (Fin q) K := (M⁻¹ * u).submatrix e.symm id
    refine ⟨D.toRows₁, D.toRows₂, ?_⟩
    have h1 : u = M * (M⁻¹ * u) := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM0), Matrix.one_mul]
    have h2 : M * (M⁻¹ * u) = Matrix.fromCols B w * D := by
      rw [hM]
      have := Matrix.submatrix_mul (Matrix.fromCols B w) D id e id e.bijective
      simp only [Matrix.submatrix_id_id] at this
      rw [this]
      congr 1
      ext i j; simp [D, hM]
    rw [h1, h2, ← fromCols_mul_fromRows, fromRows_toRows]
  have hΦ : ∀ u : Matrix n (Fin q) K, pf (uᵀ * ω * u) * plk e B w = plk e B u * pf (wᵀ * ω * w) := by
    intro u
    obtain ⟨A, C, rfl⟩ := hdec u
    rw [pf_gram_mul hω B hB w A C, plk_mul]
    ring
  have hplkw : plk e B w = M.det := rfl
  refine ⟨pf (wᵀ * ω * w) / plk e B w, ?_, fun J => ?_⟩
  · rw [eMat_transpose_mul_mul]
    exact div_ne_zero hJ0 (by rw [hplkw]; exact hM0)
  · have h := hΦ (eMat J)
    rw [eMat_transpose_mul_mul] at h
    field_simp [show plk e B w ≠ 0 by rw [hplkw]; exact hM0]
    rw [h]; ring

end Circle.S5c
