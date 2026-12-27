import P.QA.PcovBase
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# QA/PureRank — "the rank on a pure tensor" (w1-second.tex l.207–215), in factored form

For `ν × ν` matrices `X₀, X₁, X₂` that commute pairwise, the `3ν × 3ν` matrix
`𝔐 = [[0, X₂, -X₁], [-X₂, 0, X₀], [X₁, -X₀, 0]]` (entry `(i', i'')` is `Σ_i ε(i, i', i'') X_i`) kills the column
`Ξ = [X₀; X₁; X₂]`; hence, with `d = det X₀`, `d • 𝔐 = (𝔐 F) E` through a space of dimension `2ν`
(`F`, `E` explicit, `E` built from the adjugate of `X₀`). This is the source's rank bound `rk 𝔐 ≤ 2ν` without
division. Also: the operators `P_j`, `Q_j` on different tensor factors commute.
-/

open Matrix

noncomputable section

namespace Fuchs

variable {n₀ : ℕ}

section factors

variable {R : Type*} [CommRing R]

/-- `e_{st}` on the `j`-th factor -/
def Ej (j : Fin n₀) (s t : Fin 2) : Matrix (Ax n₀) (Ax n₀) R :=
  fun e e' => if e j = s ∧ e' = Function.update e j t then 1 else 0

theorem PjM_eq (j : Fin n₀) : (PjM j : Matrix (Ax n₀) (Ax n₀) R) = Ej j 0 1 := rfl

theorem QjM_eq (j : Fin n₀) : (QjM j : Matrix (Ax n₀) (Ax n₀) R) = Ej j 1 0 := rfl

theorem Ej_mul {j j' : Fin n₀} (h : j ≠ j') (s t s' t' : Fin 2) (e e' : Ax n₀) :
    (Ej j s t * Ej j' s' t' : Matrix (Ax n₀) (Ax n₀) R) e e' =
      if e j = s ∧ e j' = s' ∧ e' = Function.update (Function.update e j t) j' t' then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update e j t)]
  · simp only [Ej, Function.update_self, Function.update_of_ne h.symm, and_true, true_and]
    by_cases h1 : e j = s <;> by_cases h2 : e j' = s' <;> simp [h1, h2]
  · intro f _ hf
    simp [Ej, hf, Ne.symm hf]
  · simp

theorem Ej_comm {j j' : Fin n₀} (h : j ≠ j') (s t s' t' : Fin 2) :
    (Ej j s t * Ej j' s' t' : Matrix (Ax n₀) (Ax n₀) R) = Ej j' s' t' * Ej j s t := by
  ext e e'
  rw [Ej_mul h, Ej_mul (Ne.symm h), Function.update_comm h]
  by_cases h1 : e j = s <;> by_cases h2 : e j' = s' <;> simp [h1, h2]

end factors

section pure

variable {T : Type*} [CommRing T]

/-- the Levi-Civita symbol -/
def eps (i i' i'' : Fin 3) : ℤ :=
  if (i, i', i'') = (0, 1, 2) ∨ (i, i', i'') = (1, 2, 0) ∨ (i, i', i'') = (2, 0, 1) then 1
  else if (i, i', i'') = (0, 2, 1) ∨ (i, i', i'') = (2, 1, 0) ∨ (i, i', i'') = (1, 0, 2) then -1 else 0

/-- `𝔐` -/
def Mf (Xi : Fin 3 → Matrix (Ax n₀) (Ax n₀) T) : Matrix (Fin 3 × Ax n₀) (Fin 3 × Ax n₀) T :=
  fun a b => ∑ i, (eps i a.1 b.1 : T) * Xi i a.2 b.2

/-- `Ξ` -/
def Xs (Xi : Fin 3 → Matrix (Ax n₀) (Ax n₀) T) : Matrix (Fin 3 × Ax n₀) (Ax n₀) T := fun a e => Xi a.1 a.2 e

theorem Mf_mul_Xs (Xi : Fin 3 → Matrix (Ax n₀) (Ax n₀) T) (hc : ∀ i i', Xi i * Xi i' = Xi i' * Xi i) :
    Mf Xi * Xs Xi = 0 := by
  ext ⟨i', e⟩ e'
  have h := fun i i' => congrFun (congrFun (hc i i') e) e'
  simp only [Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, Mf, Xs, Fintype.sum_prod_type, Finset.sum_mul, Fin.sum_univ_three, Matrix.zero_apply]
  fin_cases i' <;> simp [eps, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc, h 0 1, h 0 2, h 1 2]

/-- `F`: the inclusion of the last two blocks -/
def Ff (T : Type*) [CommRing T] (n₀ : ℕ) : Matrix (Fin 3 × Ax n₀) (Fin 2 × Ax n₀) T := fun a b => if a.1 = b.1.succ ∧ a.2 = b.2 then 1 else 0

/-- `E` -/
def Ef (Xi : Fin 3 → Matrix (Ax n₀) (Ax n₀) T) : Matrix (Fin 2 × Ax n₀) (Fin 3 × Ax n₀) T := fun a b =>
  if b.1 = 0 then -(Xi a.1.succ * adjugate (Xi 0)) a.2 b.2
  else if b.1 = a.1.succ then (if a.2 = b.2 then det (Xi 0) else 0) else 0

/-- the first block row -/
def E₁ (T : Type*) [CommRing T] (n₀ : ℕ) : Matrix (Ax n₀) (Fin 3 × Ax n₀) T := fun e b => if b.1 = 0 ∧ e = b.2 then 1 else 0

theorem det_smul_one_eq (Xi : Fin 3 → Matrix (Ax n₀) (Ax n₀) T) :
    det (Xi 0) • (1 : Matrix (Fin 3 × Ax n₀) (Fin 3 × Ax n₀) T) =
      Xs Xi * adjugate (Xi 0) * E₁ T n₀ + Ff T n₀ * Ef Xi := by
  have h0 := Matrix.mul_adjugate (Xi 0)
  ext ⟨i, e⟩ ⟨i', e'⟩
  have hX : ∀ i, (Xs Xi * adjugate (Xi 0) * E₁ T n₀) (i, e) (i', e') =
      if i' = 0 then (Xi i * adjugate (Xi 0)) e e' else 0 := by
    intro i
    simp only [Matrix.mul_apply, E₁, Xs, mul_ite, mul_one, mul_zero]
    split_ifs with hi
    · rw [Finset.sum_eq_single e']
      · simp [hi]
      · intro b _ hb; simp [hi, hb]
      · simp
    · simp [hi]
  have hF : (Ff T n₀ * Ef Xi : Matrix (Fin 3 × Ax n₀) (Fin 3 × Ax n₀) T) (i, e) (i', e') =
      if hi : i = 0 then 0 else Ef Xi (i.pred hi, e) (i', e') := by
    simp only [Matrix.mul_apply, Ff, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type]
    split_ifs with hi
    · simp [hi, Fin.succ_ne_zero]
    · rw [Finset.sum_eq_single (i.pred hi)]
      · rw [Finset.sum_eq_single e] <;> simp (config := { contextual := true }) [Fin.succ_pred]
      · intro t _ ht
        refine Finset.sum_eq_zero fun f _ => ?_
        rw [if_neg]
        rintro ⟨h1, -⟩
        subst h1
        exact ht (Fin.pred_succ t).symm
      · simp
  rw [Matrix.add_apply, hX, hF, Matrix.smul_apply, Matrix.one_apply]
  have h0e := congrFun (congrFun h0 e) e'
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h0e
  fin_cases i <;> fin_cases i' <;> simp [Ef, h0e, Prod.ext_iff] <;> split_ifs <;> simp_all

/-- **`det X₀ • 𝔐 = (𝔐 F) E`** -/
theorem det_smul_Mf (Xi : Fin 3 → Matrix (Ax n₀) (Ax n₀) T) (hc : ∀ i i', Xi i * Xi i' = Xi i' * Xi i) :
    det (Xi 0) • Mf Xi = Mf Xi * Ff T n₀ * Ef Xi := by
  rw [← Matrix.mul_one (Mf Xi), ← Matrix.mul_smul, det_smul_one_eq, Matrix.mul_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Mf_mul_Xs Xi hc, Matrix.zero_mul, Matrix.zero_mul, zero_add, Matrix.mul_one,
    Matrix.mul_assoc]

end pure

end Fuchs
