import P.QA.PcovNV
import P.QA.SchurB
import P.QA.PureRank

/-!
# QA/GammaSigns — `eq:Gammasigns`: `Γ̂ = Σ_j C_j ⊗ [P_j, Q_j]`

w1-second.tex l.104–125. With `C(α, β) = H_Lᵀ M_α Z₁ A₀⁻¹ V₁ᵀ M_β H_R` (`M_{(j,0)} = ι_{πy_j}τ`, `M_{(j,1)} = ι_{πy'_j}τ`),
`Γ̂ = Σ_{α,β} C(α, β) ⊗ X_α X_β`. At a point of maximal rank, `C` is antisymmetric (`QA.schur_b_antisymm`, entrywise),
and `X_α`, `X_β` commute unless they are `P_j`, `Q_j` of one pair; `[P_j, Q_j] = e₁₁ − e₂₂` on factor `j`. Hence
`Γ̂ = Σ_j C((j,0),(j,1)) ⊗ D_j` with `D_j` diagonal, entries `±1` (`Ghat_eq`): block diagonal over the sign patterns
`e ∈ Ax n₀`, the block at `e` being `Σ_j ±C((j,0),(j,1))`.
-/

open Matrix Polynomial Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ n₀ : ℕ}

open scoped Kronecker

section factors

variable {R : Type*} [CommRing R]

theorem Ej_mul_same (j : Fin n₀) (s t t' u : Fin 2) :
    (Ej j s t * Ej j t' u : Matrix (Ax n₀) (Ax n₀) R) = if t = t' then Ej j s u else 0 := by
  ext e e'
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update e j t)]
  · by_cases htt : t = t'
    · subst htt
      simp only [if_true, Ej, Function.update_self, Function.update_idem, and_true, true_and]
      split_ifs <;> simp_all
    · rw [if_neg htt]
      simp [Ej, Function.update_self, htt]
  · intro f _ hf
    simp [Ej, hf]
  · simp

/-- `D_j = [P_j, Q_j]` -/
def Dj (j : Fin n₀) : Matrix (Ax n₀) (Ax n₀) R := Ej j 0 0 - Ej j 1 1

theorem PQ_comm (j : Fin n₀) : (PjM j * QjM j - QjM j * PjM j : Matrix (Ax n₀) (Ax n₀) R) = Dj j := by
  simp [PjM_eq, QjM_eq, Ej_mul_same, Dj]

theorem PP_zero (j : Fin n₀) : (PjM j * PjM j : Matrix (Ax n₀) (Ax n₀) R) = 0 := by
  simp [PjM_eq, Ej_mul_same]

theorem QQ_zero (j : Fin n₀) : (QjM j * QjM j : Matrix (Ax n₀) (Ax n₀) R) = 0 := by
  simp [QjM_eq, Ej_mul_same]

end factors

/-- the operator of a direction `α = (j, t)` -/
def Xop (α : Fin n₀ × Fin 2) : Matrix (Ax n₀) (Ax n₀) ℂ := if α.2 = 0 then PjM α.1 else QjM α.1

theorem L1m_eq (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) :
    L1m il τ y = ∑ α : Fin n₀ × Fin 2, ctrS τ (prjV (il α.1) (y α)) ⊗ₖ Xop α := by
  rw [L1m, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  simp [Xop]

/-- `C(α, β)` -/
def Cab {r₀ h : ℕ} (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (α β : Fin n₀ × Fin 2) : Matrix (Fin h) (Fin h) ℂ :=
  HLᵀ * ctrS τ (prjV (il α.1) (y α)) * Z₁ * (V₁ᵀ * ctrS τ x * Z₁)⁻¹ * (V₁ᵀ * ctrS τ (prjV (il β.1) (y β)) * HR)

theorem kron_one_sandwich {a b : Type} [Fintype a] [Fintype b]
    (P : Matrix (Idx m₁ m₂ m₃) a ℂ) (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (Q : Matrix (Idx m₁ m₂ m₃) b ℂ)
    (Xm : Matrix (Ax n₀) (Ax n₀) ℂ) :
    (P ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ))ᵀ * (M ⊗ₖ Xm) * (Q ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)) =
      (Pᵀ * M * Q) ⊗ₖ Xm := by
  rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- **`Γ̂ = Σ_{α,β} C(α, β) ⊗ X_α X_β`** -/
theorem Ghat_expand {r₀ h : ℕ} (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) :
    Ghat il τ x y V₁ Z₁ HL HR = ∑ α, ∑ β, Cab il τ x y V₁ Z₁ HL HR α β ⊗ₖ (Xop α * Xop β) := by
  rw [Ghat, L1m_eq]
  simp only [Matrix.mul_sum, Matrix.sum_mul, kron_one_sandwich]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Cab]

theorem entry_col {n a b : Type} [Fintype n] (P : Matrix n a ℂ) (N : Matrix n n ℂ) (Q : Matrix n b ℂ) (i : a)
    (j : b) : (Pᵀ * N * Q) i j =
      ((Matrix.of fun k (_ : Fin 1) => P k i : Matrix n (Fin 1) ℂ)ᵀ * N *
        (Matrix.of fun k (_ : Fin 1) => Q k j : Matrix n (Fin 1) ℂ)) 0 0 := by
  simp [Matrix.mul_apply]

theorem ctrS_add (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (p p' : Idx m₁ m₂ m₃ → ℂ) :
    ctrS τ p + ctrS τ p' = ctrS τ (p + p') := by
  ext v w
  simp only [ctrS, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- **antisymmetry of `C`** at a point of maximal rank -/
theorem Cab_antisymm {r₀ h : ℕ} (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ)
    (hV : IsUnit (V₁ᵀ * ctrS τ x * Z₁).det) (hmax : ∀ x' : Idx m₁ m₂ m₃ → ℂ, (ctrS τ x').rank ≤ r₀)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (hL : HLᵀ * ctrS τ x = 0) (hR : ctrS τ x * HR = 0)
    (α β : Fin n₀ × Fin 2) : Cab il τ x y V₁ Z₁ HL HR α β = -Cab il τ x y V₁ Z₁ HL HR β α := by
  set Mα := ctrS τ (prjV (il α.1) (y α))
  set Mβ := ctrS τ (prjV (il β.1) (y β))
  have hrk : ∀ N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ, N ∈ ({Mα, Mβ, Mα + Mβ} : Set _) →
      ∀ ε : ℂ, (ctrS τ x + ε • N).rank ≤ r₀ := by
    intro N hN ε
    rcases hN with rfl | rfl | rfl
    · rw [ctrS_add_smul]; exact hmax _
    · rw [ctrS_add_smul]; exact hmax _
    · rw [ctrS_add, ctrS_add_smul]; exact hmax _
  have e : ∀ γ δ : Fin n₀ × Fin 2, Cab il τ x y V₁ Z₁ HL HR γ δ = HLᵀ * (ctrS τ (prjV (il γ.1) (y γ)) * Z₁ *
      (V₁ᵀ * ctrS τ x * Z₁)⁻¹ * (V₁ᵀ * ctrS τ (prjV (il δ.1) (y δ)))) * HR := by
    intro γ δ; simp only [Cab, Matrix.mul_assoc]
  ext i j
  rw [e, e, Matrix.neg_apply, entry_col HL _ HR i j, entry_col HL _ HR i j]
  have hu : (fun k => HL k i) ᵥ* ctrS τ x = 0 := by
    funext q; simpa [vecMul, dotProduct, Matrix.mul_apply] using congrFun (congrFun hL i) q
  have hv : ctrS τ x *ᵥ (fun k => HR k j) = 0 := by
    funext q; simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hR q) j
  have h := QA.schur_b_antisymm (ctrS τ x) Mα Mβ V₁ Z₁ hV hrk hu hv
  simp only [QA.Bpr, Matrix.mul_assoc] at h
  simpa only [Matrix.mul_assoc] using h

theorem kron_sub {a b : Type} (A : Matrix a b ℂ) (B B' : Matrix (Ax n₀) (Ax n₀) ℂ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext i j; simp [kroneckerMap_apply, mul_sub]

theorem kron_neg {a b : Type} (A : Matrix a b ℂ) (B : Matrix (Ax n₀) (Ax n₀) ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j; simp [kroneckerMap_apply]

theorem neg_kron {a b : Type} (A : Matrix a b ℂ) (B : Matrix (Ax n₀) (Ax n₀) ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j; simp [kroneckerMap_apply]

/-- the commutators of the direction operators -/
theorem comm_Xop (α β : Fin n₀ × Fin 2) : Xop α * Xop β - Xop β * Xop α =
    if α.1 = β.1 then (if α.2 = 0 ∧ β.2 = 1 then Dj α.1 else if α.2 = 1 ∧ β.2 = 0 then -Dj α.1 else 0) else 0 := by
  obtain ⟨j, t⟩ := α
  obtain ⟨j', t'⟩ := β
  by_cases h : j = j'
  · subst h
    simp only [if_true]
    fin_cases t <;> fin_cases t' <;>
      simp [Xop, PP_zero, QQ_zero, ← PQ_comm]
  · rw [if_neg h]
    have hc : Xop (j, t) * Xop (j', t') = Xop (j', t') * Xop (j, t) := by
      simp only [Xop, PjM_eq, QjM_eq]
      split_ifs <;> exact Ej_comm h _ _ _ _
    rw [hc, sub_self]

/-- **`eq:Gammasigns`**: `Γ̂ = Σ_j C((j,0),(j,1)) ⊗ D_j` for antisymmetric `C` -/
theorem Ghat_eq {r₀ h : ℕ} (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ)
    (hanti : ∀ α β, Cab il τ x y V₁ Z₁ HL HR α β = -Cab il τ x y V₁ Z₁ HL HR β α) :
    Ghat il τ x y V₁ Z₁ HL HR = ∑ j, Cab il τ x y V₁ Z₁ HL HR (j, 0) (j, 1) ⊗ₖ Dj j := by
  set C := Cab il τ x y V₁ Z₁ HL HR
  have h2 : (2 : ℂ) • Ghat il τ x y V₁ Z₁ HL HR = ∑ α, ∑ β, C α β ⊗ₖ (Xop α * Xop β - Xop β * Xop α) := by
    have hS : (∑ α, ∑ β, C α β ⊗ₖ (Xop α * Xop β) : Matrix (Fin h × Ax n₀) (Fin h × Ax n₀) ℂ) =
        -∑ α, ∑ β, C α β ⊗ₖ (Xop β * Xop α) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hanti b a, neg_kron]
    rw [Ghat_expand, two_smul]
    nth_rewrite 2 [hS]
    simp only [kron_sub, Finset.sum_sub_distrib, sub_eq_add_neg, kronecker_add, kron_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    rfl
  have h3 : ∑ α, ∑ β, C α β ⊗ₖ (Xop α * Xop β - Xop β * Xop α) = (2 : ℂ) • ∑ j, C (j, 0) (j, 1) ⊗ₖ Dj j := by
    simp only [comm_Xop]
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp only [if_true, Fin.sum_univ_two]
      simp [kronecker_zero, hanti (j, 1) (j, 0), neg_kron, kron_neg, two_smul]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => ?_
      rw [if_neg (Ne.symm hj'), kronecker_zero]
    · simp
  have h4 := h2.trans h3
  have h22 : (2 : ℂ) ≠ 0 := two_ne_zero
  have := congrArg (fun M => (2 : ℂ)⁻¹ • M) h4
  simpa [smul_smul, inv_mul_cancel₀ h22] using this

end Fuchs
