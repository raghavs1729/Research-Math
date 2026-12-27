import P.QA.Pcov
import P.QA.SchurA
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# QA/PcovNV — nonvanishing of `𝒫` from Schur data at one point (input 2 of `QA.QuarterPInput`, reduced)

`ℒ(δ) = L₀ + δ L₁` with `L₀ = ι_x τ ⊗ I`, `L₁ = Σ_j (ι_{πy_j} τ ⊗ P_j + ι_{πy'_j} τ ⊗ Q_j)` (`Lmat_eq`). If, at one
form `τ` and base/direction inputs, there are columns `U₁, W₁` (`r` of them) with `U₁ᵀ L₀ W₁` invertible, columns
`U', W'` (`s` of them) in the left and right radicals of `L₀` with `U'ᵀ L₁ W' = 0`, and the Schur matrix
`(U'ᵀ L₁ W₁)(U₁ᵀ L₀ W₁)⁻¹(U₁ᵀ L₁ W')` is nonsingular, then `𝒫` with `q = |ρ| + |σ|`, `b = 2|σ|` does not vanish there
(`QA.coeff_det_compress`). This is how `lem:leadminor` gives the nonvanishing in `lem:w3-constant`: at generic data
`L₀` has rank `2rν`, `lem:schur2` (a) gives `U'ᵀ L₁ W' = 0` on the radical, and the Schur matrix is `Γ` of rank
`b_D ν` (`eq:Gammasigns`).
-/

open Matrix Polynomial Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ n₀ : ℕ}

open scoped Kronecker

/-- `L₀` -/
def L0m (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Idx m₁ m₂ m₃ × Ax n₀) ℂ :=
  ctrS τ x ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)

/-- `L₁` -/
def L1m (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) :
    Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Idx m₁ m₂ m₃ × Ax n₀) ℂ :=
  ∑ j, (ctrS τ (prjV (il j) (y (j, 0))) ⊗ₖ PjM j + ctrS τ (prjV (il j) (y (j, 1))) ⊗ₖ QjM j)

theorem Lmat_eq {q : ℕ} (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) :
    Lmat il τ k = (L0m τ (k (Sum.inl ()))).map C +
      (X : ℂ[X]) • (L1m il τ fun t => k (Sum.inr (Sum.inl t))).map C := by
  refine Matrix.ext fun a b => ?_
  simp only [Lmat, L0m, L1m, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply,
    kroneckerMap_apply, map_mul, map_sum, map_add, PjM, QjM, Matrix.one_apply, apply_ite C, map_one, map_zero]

/-- the inputs realizing given data -/
def kOf {q : ℕ} (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (U W : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Fin q) ℂ) : PIn n₀ q → Idx m₁ m₂ m₃ → ℂ
  | Sum.inl _ => x
  | Sum.inr (Sum.inl t) => y t
  | Sum.inr (Sum.inr (σ, c, e)) => fun a => if σ = 0 then U (a, e) c else W (a, e) c

theorem Umat_kOf {q : ℕ} (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (U W : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Fin q) ℂ) :
    Umat 0 (kOf x y U W) = U ∧ Umat 1 (kOf x y U W) = W := by
  constructor <;> ext a c <;> simp [Umat, kOf]

/-- **nonvanishing of `𝒫` from Schur data** -/
theorem pcov_ne_zero_of {ρ σ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ] (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (U₁ W₁ : Matrix (Idx m₁ m₂ m₃ × Ax n₀) ρ ℂ) (U' W' : Matrix (Idx m₁ m₂ m₃ × Ax n₀) σ ℂ)
    (hA : IsUnit (U₁.transpose * L0m (n₀ := n₀) τ x * W₁).det) (hU : U'.transpose * L0m (n₀ := n₀) τ x = 0)
    (hW : L0m (n₀ := n₀) τ x * W' = 0)
    (h11 : U'.transpose * L1m il τ y * W' = 0)
    (hΓ : IsUnit ((U'.transpose * L1m il τ y * W₁) * (U₁.transpose * L0m (n₀ := n₀) τ x * W₁)⁻¹ *
      (U₁.transpose * L1m il τ y * W')).det) :
    ∃ k, Ev (Pcov m₁ m₂ m₃ il (Fintype.card ρ + Fintype.card σ) (2 * Fintype.card σ)) τ k ≠ 0 := by
  set e : Fin (Fintype.card ρ + Fintype.card σ) ≃ ρ ⊕ σ :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin ρ).symm (Fintype.equivFin σ).symm)
  set U := (fromCols U₁ U').submatrix id e
  set W := (fromCols W₁ W').submatrix id e
  refine ⟨kOf x y U W, ?_⟩
  obtain ⟨hU0, hW1⟩ := Umat_kOf x y U W
  rw [ev_Pcov, Pval, hU0, hW1, Lmat_eq]
  have hk : (fun t => kOf x y U W (Sum.inr (Sum.inl t))) = y := rfl
  have hx : kOf x y U W (Sum.inl ()) = x := rfl
  rw [hk, hx]
  have hre : (U.map C)ᵀ * ((L0m τ x).map C + (X : ℂ[X]) • (L1m il τ y).map C) * W.map C =
      ((((fromCols U₁ U').map C)ᵀ * ((L0m τ x).map C + (X : ℂ[X]) • (L1m il τ y).map C) *
        (fromCols W₁ W').map C)).submatrix e e := by
    simp only [U, W, ← submatrix_map, transpose_submatrix, submatrix_mul_equiv, Matrix.submatrix_id_id]
    rfl
  rw [hre, det_submatrix_equiv_self, QA.coeff_det_compress _ _ _ _ _ _ hA hU hW h11]
  refine mul_ne_zero hA.ne_zero ?_
  rw [det_neg]
  exact mul_ne_zero (pow_ne_zero _ (by simp)) hΓ.ne_zero

/-!
## (2) the hypothesis `U'ᵀ L₁ W' = 0` of `pcov_ne_zero_of` from maximal rank of `ι_x τ`

`lem:schur2` (a) applied to `M₀ = ι_x τ` and `M = ι_p τ`: if `x` attains the largest rank `r₀` of the contractions
`ι_{x'} τ`, then `ι_p τ` vanishes on the radical of `ι_x τ` (`ι_x τ + ε ι_p τ = ι_{x + εp} τ`), and so does each
`ι_p τ ⊗ X` on the radical of `ι_x τ ⊗ I` (`kron_rad`). This is "two instances (i)" of the source with the tensor
factor `ℂ^ν`.
-/




theorem kron_rad {K : Type*} [Field K] {n a c d : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
    [Fintype c] [Fintype d] (M₀ M : Matrix n n K) (X : Matrix a a K)
    (hM : ∀ u v : n → K, u ᵥ* M₀ = 0 → M₀ *ᵥ v = 0 → u ⬝ᵥ (M *ᵥ v) = 0)
    (U' : Matrix (n × a) c K) (W' : Matrix (n × a) d K) (hU : U'ᵀ * (M₀ ⊗ₖ (1 : Matrix a a K)) = 0)
    (hW : (M₀ ⊗ₖ (1 : Matrix a a K)) * W' = 0) : U'ᵀ * (M ⊗ₖ X) * W' = 0 := by
  have hu : ∀ (i : c) (e : a), (fun p => U' (p, e) i) ᵥ* M₀ = 0 := by
    intro i e
    funext p'
    have h := congrFun (congrFun hU i) (p', e)
    simp only [Matrix.mul_apply, transpose_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Fintype.sum_prod_type, Matrix.zero_apply] at h
    simp only [vecMul, dotProduct, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  have hw : ∀ (j : d) (e : a), M₀ *ᵥ (fun p => W' (p, e) j) = 0 := by
    intro j e
    funext p
    have h := congrFun (congrFun hW (p, e)) j
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Fintype.sum_prod_type, Matrix.zero_apply] at h
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  ext i j
  have key : ∀ e e', (fun p => U' (p, e) i) ⬝ᵥ (M *ᵥ fun p => W' (p, e') j) = 0 :=
    fun e e' => hM _ _ (hu i e) (hw j e')
  simp only [mulVec, dotProduct] at key
  simp only [Matrix.mul_apply, transpose_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.zero_apply,
    Finset.sum_mul]
  calc ∑ p' : n, ∑ e' : a, ∑ p : n, ∑ e : a, U' (p, e) i * (M p p' * X e e') * W' (p', e') j
      = ∑ e : a, ∑ e' : a, X e e' * ∑ p : n, U' (p, e) i * ∑ p' : n, M p p' * W' (p', e') j := by
        simp only [Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ⟨fun x => (x.2.2.2, x.2.1, x.2.2.1, x.1), fun y => (y.2.2.2, y.2.1, y.2.2.1, y.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ fun x => ?_
        simp only [Equiv.coe_fn_mk]
        ring
    _ = 0 := by simp [key]

theorem ctrS_add_smul (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (x p : Idx m₁ m₂ m₃ → ℂ) (ε : ℂ) :
    ctrS τ x + ε • ctrS τ p = ctrS τ (x + ε • p) := by
  ext v w
  simp only [ctrS, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Pi.add_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- **nonvanishing of `𝒫` at a point of maximal rank** -/
theorem pcov_ne_zero_of_maxRank {r₀ : ℕ} {ρ σ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ] (il : Fin n₀ → Fin 3)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ) (hV : IsUnit (V₁ᵀ * ctrS τ x * Z₁).det)
    (hmax : ∀ x' : Idx m₁ m₂ m₃ → ℂ, (ctrS τ x').rank ≤ r₀)
    (U₁ W₁ : Matrix (Idx m₁ m₂ m₃ × Ax n₀) ρ ℂ) (U' W' : Matrix (Idx m₁ m₂ m₃ × Ax n₀) σ ℂ)
    (hA : IsUnit (U₁.transpose * L0m (n₀ := n₀) τ x * W₁).det) (hU : U'.transpose * L0m (n₀ := n₀) τ x = 0)
    (hW : L0m (n₀ := n₀) τ x * W' = 0)
    (hΓ : IsUnit ((U'.transpose * L1m il τ y * W₁) * (U₁.transpose * L0m (n₀ := n₀) τ x * W₁)⁻¹ *
      (U₁.transpose * L1m il τ y * W')).det) :
    ∃ k, Ev (Pcov m₁ m₂ m₃ il (Fintype.card ρ + Fintype.card σ) (2 * Fintype.card σ)) τ k ≠ 0 := by
  refine pcov_ne_zero_of il τ x y U₁ W₁ U' W' hA hU hW ?_ hΓ
  have hrad : ∀ p : Idx m₁ m₂ m₃ → ℂ, ∀ u v : Idx m₁ m₂ m₃ → ℂ, u ᵥ* ctrS τ x = 0 → ctrS τ x *ᵥ v = 0 →
      u ⬝ᵥ (ctrS τ p *ᵥ v) = 0 := fun p u v hu hv =>
    QA.schur_a (ctrS τ x) (ctrS τ p) V₁ Z₁ hV (fun ε => by rw [ctrS_add_smul]; exact hmax _) hu hv
  simp only [L1m, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add, Matrix.add_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [kron_rad _ _ _ (hrad _) U' W' hU hW, kron_rad _ _ _ (hrad _) U' W' hU hW, add_zero]


/-!
## (3) nonvanishing of `𝒫` from the matrix `Γ` (`lem:leadminor` + `eq:Gammasigns`, reduced)

At a form `τ` and a base input `x` of maximal rank `r₀` (an invertible compression `A₀ = V₁ᵀ ι_xτ Z₁` of size `r₀`),
with columns `H_L`, `H_R` in the left and right radicals of `ι_x τ`, put
`Γ̂ = ((H_L ⊗ I)ᵀ L₁ (Z₁ ⊗ I)) (A₀⁻¹ ⊗ I) ((V₁ ⊗ I)ᵀ L₁ (H_R ⊗ I))` (`L₁ = Σ_j ι_{πy_j}τ ⊗ P_j + ι_{πy'_j}τ ⊗ Q_j`):
up to sign the matrix `Γ` of `lem:schur2` (c) on `H ⊗ ℂ^ν`. If `Γ̂` has a nonsingular compression `Sᵀ Γ̂ T` of size `s`,
then `𝒫` with `q = r₀ ν + s` and `b = 2s` does not vanish at `τ`. In the source, `Γ` has rank `b_D ν` for generic
directions (`eq:Gammasigns`), so `s = b_D ν` and `q = (2r + b_D)ν`.
-/




/-- `Γ̂` -/
def Ghat {r₀ h : ℕ} (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) : Matrix (Fin h × Ax n₀) (Fin h × Ax n₀) ℂ :=
  ((HL ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ))ᵀ * L1m il τ y * (Z₁ ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ))) *
    ((V₁ᵀ * ctrS τ x * Z₁)⁻¹ ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)) *
    ((V₁ ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ))ᵀ * L1m il τ y * (HR ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)))

/-- **nonvanishing of `𝒫` from `Γ̂`** -/
theorem pcov_ne_zero_of_Ghat {r₀ h s : ℕ} (il : Fin n₀ → Fin 3)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ) (hV : IsUnit (V₁ᵀ * ctrS τ x * Z₁).det)
    (hmax : ∀ x' : Idx m₁ m₂ m₃ → ℂ, (ctrS τ x').rank ≤ r₀)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (hL : HLᵀ * ctrS τ x = 0) (hR : ctrS τ x * HR = 0)
    (S T : Matrix (Fin h × Ax n₀) (Fin s) ℂ) (hΓ : IsUnit (Sᵀ * Ghat il τ x y V₁ Z₁ HL HR * T).det) :
    ∃ k, Ev (Pcov m₁ m₂ m₃ il (r₀ * 2 ^ n₀ + s) (2 * s)) τ k ≠ 0 := by
  set I : Matrix (Ax n₀) (Ax n₀) ℂ := 1
  have hL0 : L0m (n₀ := n₀) τ x = ctrS τ x ⊗ₖ I := rfl
  have hT : ∀ {a : Type} [Fintype a] (H : Matrix (Idx m₁ m₂ m₃) a ℂ), (H ⊗ₖ I).transpose = Hᵀ ⊗ₖ I := by
    intro a _ H
    rw [← kroneckerMap_transpose, transpose_one]
  have hA : (V₁ ⊗ₖ I).transpose * L0m (n₀ := n₀) τ x * (Z₁ ⊗ₖ I) = (V₁ᵀ * ctrS τ x * Z₁) ⊗ₖ I := by
    rw [hT, hL0, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hU : ((HL ⊗ₖ I) * S).transpose * L0m (n₀ := n₀) τ x = 0 := by
    rw [transpose_mul, Matrix.mul_assoc, hT, hL0, ← mul_kronecker_mul, hL, Matrix.zero_kronecker, Matrix.mul_zero]
  have hW : L0m (n₀ := n₀) τ x * ((HR ⊗ₖ I) * T) = 0 := by
    rw [← Matrix.mul_assoc, hL0, ← mul_kronecker_mul, hR, Matrix.zero_kronecker, Matrix.zero_mul]
  have hAu : IsUnit ((V₁ ⊗ₖ I).transpose * L0m (n₀ := n₀) τ x * (Z₁ ⊗ₖ I)).det := by
    rw [hA, det_kronecker]
    simp only [I, det_one, one_pow, mul_one]
    exact hV.pow _
  have hinv : ((V₁ᵀ * ctrS τ x * Z₁) ⊗ₖ I)⁻¹ = (V₁ᵀ * ctrS τ x * Z₁)⁻¹ ⊗ₖ I := by
    rw [inv_kronecker, inv_one]
  obtain ⟨k, hk⟩ := pcov_ne_zero_of_maxRank il τ x y V₁ Z₁ hV hmax (V₁ ⊗ₖ I) (Z₁ ⊗ₖ I) ((HL ⊗ₖ I) * S)
    ((HR ⊗ₖ I) * T) hAu hU hW (by
      rw [hA, hinv]
      convert hΓ using 2
      simp only [Ghat, transpose_mul, Matrix.mul_assoc, I])
  have key : ∀ q b : ℕ, Fintype.card (Fin r₀ × Ax n₀) + Fintype.card (Fin s) = q →
      2 * Fintype.card (Fin s) = b → ∃ k, Ev (Pcov m₁ m₂ m₃ il q b) τ k ≠ 0 := by
    rintro q b rfl rfl
    exact ⟨k, hk⟩
  exact key _ _ (by simp [Fintype.card_prod, Fintype.card_fun]) (by simp)


end Fuchs
