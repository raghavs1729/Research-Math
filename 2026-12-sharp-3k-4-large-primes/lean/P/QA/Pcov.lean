import P.QA.CovB
import P.QA.PcovBase
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# QA/Pcov — the bounded covariant `𝒫` (w3-second.tex, "The bounded covariant", l.230–239)

`n₀` pairs of directions, pair `j` on the list `il j`; `ℂ^ν = (ℂ²)^{⊗ n₀}` is `Ax n₀ = Fin n₀ → Fin 2`, and `P_j`,
`Q_j` act as `e₁₂`, `e₂₁` on the `j`-th factor. For a form `τ` and inputs `x`, `y_j`, `y'_j` (the direction inputs
are first projected onto their list, so they lie in `D_{il j}` as in the source)
`ℒ(δ) = ι_x τ ⊗ I + δ Σ_j (ι_{y_j} τ ⊗ P_j + ι_{y'_j} τ ⊗ Q_j)`.
The array of minors of order `q` is compressed with two further families of inputs `U, W ∈ (D ⊗ ℂ^ν)^q`
(Cauchy–Binet: `det (Uᵀ ℒ W) = Σ_{I,J} det U_I · (minor_{I,J} ℒ) · det W_J`, so the coefficients of the minors are
the coefficients of this polynomial in `U, W`). `𝒫` is the coefficient of `δ^b` of `det (Uᵀ ℒ(δ) W)`.

Proved here: the value of `𝒫` (`ev_Pcov`), covariance under block-diagonal changes (`isCovB_Pcov`), and homogeneity
of degree `q` in the form (`isHom_Pcov`).
-/

open Matrix Polynomial Circle
open scoped Kronecker

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ n₀ q : ℕ}

/-- the inputs: the base, the directions `(j, 0) = y_j`, `(j, 1) = y'_j`, and the columns `(σ, s, e)` of `U`
(`σ = 0`) and `W` (`σ = 1`) -/
abbrev PIn (n₀ q : ℕ) := Unit ⊕ (Fin n₀ × Fin 2) ⊕ (Fin 2 × Fin q × Ax n₀)

/-- the list of an index -/
def lst : Idx m₁ m₂ m₃ → Fin 3 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

/-- projection onto list `i` -/
def prjV {S : Type*} [Zero S] (i : Fin 3) (v : Idx m₁ m₂ m₃ → S) : Idx m₁ m₂ m₃ → S :=
  fun a => if lst a = i then v a else 0

/-- contraction in the first slot, over any commutative ring -/
def ctrS {S : Type*} [CommRing S] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → S)
    (x : Idx m₁ m₂ m₃ → S) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) S := fun v w => ∑ u, x u * τ u v w

variable {S : Type*} [CommRing S]

/-- `ℒ(δ)` -/
def Lmat (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → S)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → S) : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Idx m₁ m₂ m₃ × Ax n₀) S[X] :=
  (ctrS τ (k (Sum.inl ()))).map C ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) S[X]) +
    (X : S[X]) • ∑ j, ((ctrS τ (prjV (il j) (k (Sum.inr (Sum.inl (j, 0)))))).map C ⊗ₖ PjM j +
      (ctrS τ (prjV (il j) (k (Sum.inr (Sum.inl (j, 1)))))).map C ⊗ₖ QjM j)

/-- the compressing families `U` (`σ = 0`) and `W` (`σ = 1`) -/
def Umat (σ : Fin 2) (k : PIn n₀ q → Idx m₁ m₂ m₃ → S) : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Fin q) S :=
  fun a s => k (Sum.inr (Sum.inr (σ, s, a.2))) a.1

/-- the value of `𝒫`: the coefficient of `δ^b` of `det (Uᵀ ℒ(δ) W)` -/
def Pval (il : Fin n₀ → Fin 3) (b : ℕ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → S)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → S) : S :=
  (det (((Umat 0 k).map C)ᵀ * Lmat il τ k * (Umat 1 k).map C)).coeff b

/-- **the covariant `𝒫`** -/
def Pcov (m₁ m₂ m₃ : ℕ) (il : Fin n₀ → Fin 3) (q b : ℕ) : MvPolynomial (CVar (Idx m₁ m₂ m₃) (PIn n₀ q)) ℂ :=
  Pval il b (fun a b d => MvPolynomial.X (Sum.inl (a, b, d))) fun c u => MvPolynomial.X (Sum.inr (c, u))

section natural

variable {S' : Type*} [CommRing S'] (f : S →+* S')

theorem prjV_map (i : Fin 3) (v : Idx m₁ m₂ m₃ → S) : prjV i (fun a => f (v a)) = fun a => f (prjV i v a) := by
  funext a; simp only [prjV]; split_ifs <;> simp

theorem ctrS_map (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → S) (x : Idx m₁ m₂ m₃ → S) :
    ctrS (fun a b d => f (τ a b d)) (fun a => f (x a)) = (ctrS τ x).map f := by
  ext v w; simp [ctrS, map_sum, map_mul]

theorem PjM_map (j : Fin n₀) : (PjM j : Matrix (Ax n₀) (Ax n₀) S).map f = PjM j := by
  ext e e'; simp only [map_apply, PjM]; split_ifs <;> simp

theorem QjM_map (j : Fin n₀) : (QjM j : Matrix (Ax n₀) (Ax n₀) S).map f = QjM j := by
  ext e e'; simp only [map_apply, QjM]; split_ifs <;> simp

theorem kron_map {l m n p : Type*} (A : Matrix l m S) (B : Matrix n p S) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext i j; simp [kroneckerMap_apply]

theorem Lmat_map (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → S)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → S) :
    Lmat il (fun a b d => f (τ a b d)) (fun c a => f (k c a)) = (Lmat il τ k).map (mapRingHom f) := by
  ext ⟨a, e⟩ ⟨b, e'⟩
  simp only [Lmat, prjV_map, ctrS_map, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    kroneckerMap_apply, smul_eq_mul, coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
    Polynomial.map_C, Polynomial.map_X]
  simp only [PjM, QjM, Matrix.one_apply, apply_ite (Polynomial.map f), Polynomial.map_one, Polynomial.map_zero]

theorem Pval_map (il : Fin n₀ → Fin 3) (b : ℕ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → S)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → S) :
    Pval il b (fun a b d => f (τ a b d)) (fun c a => f (k c a)) = f (Pval il b τ k) := by
  have hU : ∀ σ, (Umat σ (fun c a => f (k c a))).map C = ((Umat σ k).map C).map (mapRingHom f) := by
    intro σ; ext; simp [Umat]
  simp only [Pval]
  rw [hU 0, hU 1, Lmat_map, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, coe_mapRingHom, coeff_map]

end natural

theorem ev_Pcov (il : Fin n₀ → Fin 3) (b : ℕ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) : Ev (Pcov m₁ m₂ m₃ il q b) τ k = Pval il b τ k := by
  rw [Ev, Pcov]
  have h := Pval_map (MvPolynomial.aeval (Sum.elim (fun t => τ t.1 t.2.1 t.2.2) fun c => k c.1 c.2) :
    MvPolynomial (CVar (Idx m₁ m₂ m₃) (PIn n₀ q)) ℂ →ₐ[ℂ] ℂ).toRingHom il b
    (fun a b d => MvPolynomial.X (Sum.inl (a, b, d))) fun c u => MvPolynomial.X (Sum.inr (c, u))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  exact h.symm

section cov

variable (il : Fin n₀ → Fin 3) (b : ℕ)

theorem prjV_mulVec (A : Matrix (Fin m₁) (Fin m₁) ℂ) (B : Matrix (Fin m₂) (Fin m₂) ℂ)
    (C' : Matrix (Fin m₃) (Fin m₃) ℂ) (i : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ) :
    blk3 A B C' *ᵥ prjV i v = prjV i (blk3 A B C' *ᵥ v) := by
  funext a
  rcases a with a | a | a <;> fin_cases i <;>
    simp [prjV, lst, blk3, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks]

/-- `(Gᵀ ⊗ I)(M ⊗ P)(G ⊗ I) = (GᵀMG) ⊗ P` -/
theorem kron_conj (G M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (P : Matrix (Ax n₀) (Ax n₀) ℂ[X]) :
    ((G ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)).map C)ᵀ * (M.map C ⊗ₖ P) * (G ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)).map C
      = (Gᵀ * M * G).map C ⊗ₖ P := by
  rw [kron_map, Matrix.map_one _ (map_zero _) (map_one _), ← kroneckerMap_transpose, transpose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.map_mul, Matrix.map_mul,
    transpose_map]

theorem Lmat_transform (A : Matrix (Fin m₁) (Fin m₁) ℂ) (B : Matrix (Fin m₂) (Fin m₂) ℂ)
    (C' : Matrix (Fin m₃) (Fin m₃) ℂ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) :
    Lmat il (transform τ (blk3 A B C')) k =
      ((blk3 A B C' ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)).map C)ᵀ * Lmat il τ (actK (blk3 A B C') k) *
        (blk3 A B C' ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)).map C := by
  simp only [Lmat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
    Finset.sum_mul, kron_conj]
  have e : ∀ x, ctrS (transform τ (blk3 A B C')) x = (blk3 A B C')ᵀ * ctrS τ (blk3 A B C' *ᵥ x) * blk3 A B C' :=
    fun x => ctr_transform τ _ x
  simp only [e, actK, prjV_mulVec]

theorem Umat_actK (G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (σ : Fin 2) (k : PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) :
    (Umat σ (actK G k)).map C = (G ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)).map C * (Umat σ k).map C := by
  rw [← Matrix.map_mul]
  congr 1
  ext ⟨a, e⟩ s
  simp only [Umat, actK, mulVec, dotProduct, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem isCovB_Pcov : IsCovB (Pcov m₁ m₂ m₃ il q b) := by
  intro τ A B C' k
  rw [ev_Pcov, ev_Pcov, Pval, Pval, Umat_actK, Umat_actK, Lmat_transform, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem Lmat_smul (c : ℂ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) : Lmat il (c • τ) k = C c • Lmat il τ k := by
  have e : ∀ x, (ctrS (c • τ) x).map C = C c • (ctrS τ x).map C := fun x => by
    refine Matrix.ext fun v w => ?_
    simp only [ctrS, Matrix.map_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, map_sum,
      map_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  simp only [Lmat, e, Matrix.smul_kronecker, smul_add, Finset.smul_sum, smul_comm (C c) (X : ℂ[X])]

/-- homogeneity of degree `q` (`IsHom (Pcov ..) q`, written out; `IsHom` lives in `QA/WeightC.lean`) -/
theorem isHom_Pcov (c : ℂ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) : Ev (Pcov m₁ m₂ m₃ il q b) (c • τ) k = c ^ q * Ev (Pcov m₁ m₂ m₃ il q b) τ k := by
  rw [ev_Pcov, ev_Pcov, Pval, Pval, Lmat_smul, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin,
    ← C_pow, coeff_C_mul]

end cov

end Fuchs
