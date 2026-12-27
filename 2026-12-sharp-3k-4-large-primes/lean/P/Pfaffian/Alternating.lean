import P.Pfaffian.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# The Pfaffian as an alternating map; congruence (MISSING M5)

For a bilinear map `ω` with `ω x x = 0`, `v ↦ pf (altGram ω v)` is an alternating multilinear map of
`m` vectors (`pfForm`). The row expansion of `pf` is mathlib's `AlternatingMap.alternatizeUncurryFin`
applied to `y ↦ ω x y • pfForm`; the case of two equal first vectors is
`alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric`.

Consequences: `pf (Aᵀ * M * A) = det A * pf M` (`pf_transpose_mul_mul`),
`pf (M.submatrix σ σ) = sign σ * pf M` (`pf_submatrix_perm`), and the complementary Pfaffian vector
is a kernel vector (`mulVec_pfAdj`).
-/

open Finset

namespace Matrix

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- the Gram matrix of a family of vectors -/
def altGram (ω : V →ₗ[R] V →ₗ[R] R) {n : Type*} (v : n → V) : Matrix n n R :=
  Matrix.of fun i j => ω (v i) (v j)

theorem altGram_submatrix (ω : V →ₗ[R] V →ₗ[R] R) {n p : Type*} (v : n → V) (f : p → n) :
    (altGram ω v).submatrix f f = altGram ω (v ∘ f) := rfl

section form

variable (ω : V →ₗ[R] V →ₗ[R] R)

/-- one row expansion: `x ↦ (u ↦ ∑ⱼ (-1)^j ω x uⱼ A(u without j))` -/
def pfStep {m : ℕ} (A : V [⋀^Fin m]→ₗ[R] R) : V →ₗ[R] V [⋀^Fin (m + 1)]→ₗ[R] R :=
  AlternatingMap.alternatizeUncurryFinLM ∘ₗ ((LinearMap.smulRightₗ (M := V [⋀^Fin m]→ₗ[R] R)).flip A ∘ₗ ω)

theorem pfStep_apply {m : ℕ} (A : V [⋀^Fin m]→ₗ[R] R) (x : V) (u : Fin (m + 1) → V) :
    pfStep ω A x u = ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * ω x (u j) * A (Fin.removeNth j u) := by
  simp only [pfStep, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
    AlternatingMap.alternatizeUncurryFinLM_apply, AlternatingMap.alternatizeUncurryFin_apply,
    LinearMap.smulRightₗ_apply, LinearMap.smulRight_apply, AlternatingMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul]; push_cast; ring

theorem pf_altGram_cons {m : ℕ} (A : V [⋀^Fin m]→ₗ[R] R) (hA : ∀ v, A v = pf (altGram ω v)) (x : V)
    (u : Fin (m + 1) → V) : pf (altGram ω (Fin.cons x u : Fin (m + 2) → V)) = pfStep ω A x u := by
  rw [pf_succ_succ, pfStep_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [altGram_submatrix, hA]
  rfl

variable {ω}

/-- the two first vectors equal: the double expansion is symmetric, hence zero -/
theorem pfStep_cons_self (hω : ∀ x, ω x x = 0) {m : ℕ} (A : V [⋀^Fin m]→ₗ[R] R)
    (hA : ∀ v, A v = pf (altGram ω v))
    (hA' : ∀ k, (hk : k + 2 = m) → ∃ A' : V [⋀^Fin k]→ₗ[R] R, ∀ v, A' v = pf (altGram ω v))
    (x : V) (u : Fin m → V) : pfStep ω A x (Fin.cons x u) = 0 := by
  match m, A, hA, hA', u with
  | 0, A, hA, _, u =>
    rw [pfStep_apply, Fin.sum_univ_one]; simp [hω]
  | 1, A, hA, _, u =>
    have : A = 0 := by ext v; rw [hA]; rfl
    subst this; simp [pfStep]
  | k + 2, A, hA, hA', u =>
    obtain ⟨A', hA'⟩ := hA' k rfl
    let f : V →ₗ[R] V →ₗ[R] V [⋀^Fin k]→ₗ[R] R :=
      LinearMap.smulRightₗ (ω x) (LinearMap.smulRightₗ (ω x) A')
    have hsym : ∀ y z, f y z = f z y := by
      intro y z; simp only [f, LinearMap.smulRightₗ_apply, LinearMap.smulRight_apply,
        LinearMap.smul_apply, smul_smul, mul_comm]
    have h0 := AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hsym
    have key : pfStep ω A x (Fin.cons x u) =
        -(AlternatingMap.alternatizeUncurryFin (AlternatingMap.alternatizeUncurryFinLM ∘ₗ f)) u := by
      rw [pfStep_apply, Fin.sum_univ_succ, AlternatingMap.alternatizeUncurryFin_apply,
        Fin.cons_zero, hω, mul_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : Fin.removeNth j.succ (Fin.cons x u : Fin (k + 3) → V) =
          Fin.cons x (Fin.removeNth j u) := Fin.cons_comp_succ_succAbove x u j
      rw [Fin.cons_succ, e1, hA, pf_altGram_cons ω A' hA']
      simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearMap.smulRightₗ_apply,
        LinearMap.smulRight_apply, map_smul, AlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul]
      simp only [pfStep, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
        LinearMap.smulRightₗ_apply, Fin.val_succ, pow_succ]
      push_cast; ring
    rw [key, h0]; simp

/-- `v ↦ pf (altGram ω v)` is alternating multilinear -/
theorem exists_pfAlt (hω : ∀ x, ω x x = 0) :
    ∀ m, ∃ A : V [⋀^Fin m]→ₗ[R] R, ∀ v, A v = pf (altGram ω v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m, ih with
  | 0, _ => exact ⟨AlternatingMap.constOfIsEmpty R V (Fin 0) 1, fun v => rfl⟩
  | 1, _ => exact ⟨0, fun v => rfl⟩
  | m + 2, ih =>
    obtain ⟨A, hA⟩ := ih m (by omega)
    have hA' : ∀ k, (hk : k + 2 = m) → ∃ A' : V [⋀^Fin k]→ₗ[R] R, ∀ v, A' v = pf (altGram ω v) :=
      fun k hk => ih k (by omega)
    let G := pfStep ω A
    have hZ : ∀ (x : V) (u : Fin (m + 1) → V) (k : Fin (m + 1)), u k = x → G x u = 0 := by
      intro x u k hk
      by_cases h0 : k = 0
      · subst h0
        rw [← Fin.cons_self_tail u, hk]
        exact pfStep_cons_self hω A hA hA' x _
      · rw [← neg_eq_zero, ← AlternatingMap.map_swap (G x) u (Ne.symm h0)]
        have : u ∘ Equiv.swap 0 k = Fin.cons x (Fin.tail (u ∘ Equiv.swap 0 k)) := by
          conv_lhs => rw [← Fin.cons_self_tail (u ∘ Equiv.swap 0 k)]
          simp [hk]
        rw [this]
        exact pfStep_cons_self hω A hA hA' x _
    let MM : (Fin (m + 2) → V) →ₘₗ[R] R :=
      LinearMap.uncurryLeft (AlternatingMap.toMultilinearMapLM ∘ₗ G)
    have hMM : ∀ v, MM v = G (v 0) (Fin.tail v) := fun v => rfl
    refine ⟨{ MM with map_eq_zero_of_eq' := ?_ }, ?_⟩
    · intro v i j hv hij
      show MM v = 0
      rw [hMM]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact hZ _ _ j hv.symm
      | succ i =>
        induction j using Fin.cases with
        | zero => exact hZ _ _ i hv
        | succ j =>
          exact (G (v 0)).map_eq_zero_of_eq (Fin.tail v) hv (fun h => hij (by rw [h]))
    · intro v
      show MM v = _
      rw [hMM, ← pf_altGram_cons ω A hA, Fin.cons_self_tail]

/-- `v ↦ pf (altGram ω v)` as an alternating map, for `ω` alternating -/
noncomputable def pfForm (hω : ∀ x, ω x x = 0) (m : ℕ) : V [⋀^Fin m]→ₗ[R] R :=
  (exists_pfAlt hω m).choose

theorem pfForm_apply (hω : ∀ x, ω x x = 0) {m : ℕ} (v : Fin m → V) :
    pfForm hω m v = pf (altGram ω v) :=
  (exists_pfAlt hω m).choose_spec v

end form

theorem IsAltMat.toLinearMap₂'_self {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n R}
    (hM : M.IsAltMat) (x : n → R) : Matrix.toLinearMap₂' R M x x = 0 := by
  rw [Matrix.toLinearMap₂'_apply']
  simp only [_root_.dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (by simp) (by simp)
  · intro p _
    simp only [hM.2 p.1 p.2]; ring
  · rintro ⟨a, b⟩ _ hp heq
    apply hp
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp [hM.1]

theorem altGram_toLinearMap₂' {n : Type*} [Fintype n] [DecidableEq n] (M B : Matrix n n R) :
    altGram (Matrix.toLinearMap₂' R M) (fun i => B i) = B * M * Bᵀ := by
  ext i j
  rw [altGram, of_apply, Matrix.toLinearMap₂'_apply', Matrix.mul_apply, dotProduct_mulVec]
  simp [_root_.dotProduct, vecMul, Matrix.mul_apply]

theorem altGram_toLinearMap₂'_single {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) :
    altGram (Matrix.toLinearMap₂' R M) (fun i => Pi.single i 1) = M := by
  ext i j
  simp [altGram, Matrix.toLinearMap₂'_apply', _root_.dotProduct, Matrix.mulVec, Pi.single_apply]

/-- congruence, row form: `pf (B M Bᵀ) = det B · pf M` -/
theorem pf_mul_mul_transpose {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (hM : M.IsAltMat)
    (B : Matrix (Fin m) (Fin m) R) : pf (B * M * Bᵀ) = B.det * pf M := by
  let F := pfForm hM.toLinearMap₂'_self m
  have h := congrArg (fun f => f (fun i => B i)) (F.eq_smul_basis_det (Pi.basisFun R (Fin m)))
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Pi.basisFun_det_apply] at h
  rw [pfForm_apply, altGram_toLinearMap₂'] at h
  have hb : ⇑(Pi.basisFun R (Fin m)) = fun i => Pi.single i 1 :=
    funext fun i => Pi.basisFun_apply R (Fin m) i
  rw [h, mul_comm, hb, pfForm_apply, altGram_toLinearMap₂'_single]
  rfl

/-- congruence: `pf (Aᵀ M A) = det A · pf M` -/
theorem pf_transpose_mul_mul {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (hM : M.IsAltMat)
    (A : Matrix (Fin m) (Fin m) R) : pf (Aᵀ * M * A) = A.det * pf M := by
  have := pf_mul_mul_transpose hM Aᵀ
  rwa [transpose_transpose, det_transpose] at this

theorem pf_submatrix_perm {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (hM : M.IsAltMat)
    (σ : Equiv.Perm (Fin m)) : pf (M.submatrix σ σ) = (Equiv.Perm.sign σ : ℤ) * pf M := by
  let F := pfForm hM.toLinearMap₂'_self m
  have h := F.map_perm (fun i => Pi.single i 1) σ
  rw [pfForm_apply, pfForm_apply, ← altGram_submatrix, altGram_toLinearMap₂'_single, Units.smul_def,
    zsmul_eq_mul] at h
  exact h

/-- the vector of complementary Pfaffians `((-1)^k pf (M without k))ₖ` -/
def pfAdj {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Fin (m + 1) → R :=
  fun k => (-1) ^ (k : ℕ) * pf (M.submatrix k.succAbove k.succAbove)

/-- the complementary Pfaffian vector lies in the kernel: `(M · pfAdj M)ᵢ` is the Pfaffian of `M`
bordered by its own row `i`, a Gram matrix with a repeated vector -/
theorem mulVec_pfAdj {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hM : M.IsAltMat) :
    M *ᵥ pfAdj M = 0 := by
  ext i
  have hω := hM.toLinearMap₂'_self
  let e : Fin (m + 1) → Fin (m + 1) → R := fun k => Pi.single k 1
  have h0 : pfForm hω (m + 2) (Fin.cons (e i) e) = 0 :=
    (pfForm hω (m + 2)).map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm
  rw [pfForm_apply, pf_altGram_cons _ (pfForm hω m) (pfForm_apply hω), pfStep_apply] at h0
  rw [Pi.zero_apply, ← h0, Matrix.mulVec, _root_.dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pfForm_apply, pfAdj, show Fin.removeNth k e = e ∘ k.succAbove from rfl, ← altGram_submatrix]
  have hg : altGram (Matrix.toLinearMap₂' R M) e = M := altGram_toLinearMap₂'_single M
  have : (Matrix.toLinearMap₂' R M) (e i) (e k) = M i k := by
    conv_rhs => rw [← hg]
    rfl
  rw [hg, this]; ring

end Matrix
