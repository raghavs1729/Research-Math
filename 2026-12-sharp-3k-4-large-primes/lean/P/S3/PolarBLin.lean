import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# S3/PolarBLin — linear algebra for B3.14 (iii)

* `idem_diag`: an idempotent matrix over a field is conjugate to a diagonal `0/1` matrix with as many ones
  as its rank;
* `charpoly_smul_coeff`: `coeff_i (charpoly (c • A)) = c^{n−i} coeff_i (charpoly A)` (`c ≠ 0`, `i ≤ n`);
* `charpoly_conj`: `charpoly (V A U) = charpoly A` when `U V = 1`.
-/

open Matrix Polynomial

noncomputable section

namespace S3.PB

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

theorem charpoly_conj (A U V : Matrix n n K) (h : U * V = 1) : (V * A * U).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, h, one_mul]

open Classical in
/-- **an idempotent matrix is diagonalizable with eigenvalues `0, 1`** -/
theorem idem_diag (B : Matrix n n K) (hB : B * B = B) :
    ∃ (U V : Matrix n n K) (d : n → K), U * V = 1 ∧ V * B * U = diagonal d ∧
      (∀ j, d j = 0 ∨ d j = 1) ∧ (Finset.univ.filter (fun j => d j = 1)).card = B.rank := by
  classical
  set f : Module.End K (n → K) := Matrix.toLin' B with hfdef
  have hf : IsIdempotentElem f := by
    show f * f = f
    rw [hfdef, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hB]
  have h := LinearMap.IsIdempotentElem.isCompl hf
  let b1 := Module.finBasis K (LinearMap.range f)
  let b2 := Module.finBasis K (LinearMap.ker f)
  let bb := (b1.prod b2).map (Submodule.prodEquivOfIsCompl _ _ h)
  have hc : Fintype.card (Fin (Module.finrank K (LinearMap.range f)) ⊕ Fin (Module.finrank K (LinearMap.ker f))) =
      Fintype.card n := by
    rw [← Module.finrank_eq_card_basis bb, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq hc
  let b := bb.reindex e
  let d : n → K := fun j => if (e.symm j).isLeft then 1 else 0
  refine ⟨(Pi.basisFun K n).toMatrix b, b.toMatrix (Pi.basisFun K n), d,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, ?_, fun j => ?_, ?_⟩
  · have h1 := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := b) (b' := Pi.basisFun K n)
      (c := b) (c' := Pi.basisFun K n) (f := f)
    rw [LinearMap.toMatrix_eq_toMatrix', hfdef, LinearMap.toMatrix'_toLin'] at h1
    rw [h1]
    ext i j
    rw [LinearMap.toMatrix_apply, diagonal_apply]
    have hbj : b j = bb (e.symm j) := by simp [b]
    rcases hj : e.symm j with a | a
    · have hmem : (b j : n → K) ∈ LinearMap.range f := by
        rw [hbj, hj]; simp [bb, Submodule.coe_prodEquivOfIsCompl']
      rw [(LinearMap.IsIdempotentElem.mem_range_iff hf).1 hmem, b.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp [d, hj]
      · simp [hij, Ne.symm hij]
    · have hmem : (b j : n → K) ∈ LinearMap.ker f := by
        rw [hbj, hj]; simp [bb, Submodule.coe_prodEquivOfIsCompl']
      rw [LinearMap.mem_ker.1 hmem, map_zero, Finsupp.zero_apply]
      by_cases hij : i = j
      · subst hij; simp [d, hj]
      · simp [hij]
  · simp only [d]; split_ifs <;> simp
  · have h2 : (Finset.univ.filter (fun j => d j = 1)) =
        (Finset.univ.map e.toEmbedding).filter (fun j => (e.symm j).isLeft) := by
      ext j; simp [d]
    rw [h2, Finset.filter_map, Finset.card_map]
    have h3 : (Finset.univ.filter ((fun j => (e.symm j).isLeft = true) ∘ e.toEmbedding)) =
        (Finset.univ : Finset (Fin _)).map Function.Embedding.inl := by
      ext x; rcases x with x | x <;> simp
    rw [h3, Finset.card_map, Finset.card_univ, Fintype.card_fin, ← Matrix.finrank_range_mulVecLin]
    rfl

/-- `p.comp (c X)` has coefficients `c^i p_i` -/
theorem coeff_comp_C_mul_X (p : K[X]) (c : K) (i : ℕ) : (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial k a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    simp only [coeff_monomial]
    split_ifs <;> simp_all [mul_comm]

/-- **scaling the matrix scales the coefficients of the characteristic polynomial** -/
theorem charpoly_smul_coeff (c : K) (hc : c ≠ 0) (A : Matrix n n K) {i : ℕ} (hi : i ≤ Fintype.card n) :
    (c • A).charpoly.coeff i = c ^ (Fintype.card n - i) * A.charpoly.coeff i := by
  have key : (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
    have e1 : (c • A).charpoly.comp (C c * X) =
        ((charmatrix (c • A)).map (Polynomial.compRingHom (C c * X))).det := by
      rw [Matrix.charpoly, ← Polynomial.coe_compRingHom_apply, RingHom.map_det]; rfl
    have e2 : (charmatrix (c • A)).map (Polynomial.compRingHom (C c * X)) = C c • charmatrix A := by
      ext a b : 1
      simp only [Matrix.map_apply, Matrix.smul_apply, Polynomial.coe_compRingHom_apply, charmatrix_apply]
      by_cases hab : a = b
      · subst hab
        simp only [diagonal_apply_eq, sub_comp, X_comp, smul_eq_mul, C_mul, mul_comp, C_comp]; ring
      · simp only [diagonal_apply_ne _ hab, sub_comp, zero_comp, smul_eq_mul, C_mul, mul_comp, C_comp]; ring
    rw [e1, e2, det_smul, Matrix.charpoly, C_pow]
  have h2 := congrArg (fun p => p.coeff i) key
  simp only [coeff_comp_C_mul_X, coeff_C_mul] at h2
  have hci : c ^ i ≠ 0 := pow_ne_zero _ hc
  apply mul_left_cancel₀ hci
  rw [h2, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]

end S3.PB
