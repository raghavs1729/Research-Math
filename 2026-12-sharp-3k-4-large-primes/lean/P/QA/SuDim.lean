import P.QA.Complexify
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# QA/SuDim — `dim_ℝ su(m) = m² − 1`, so `su(m) ≅ su(m')` forces `m = m'` (w3-mono.tex, proof of
`thm:w3-blocks`: "so `m_j = m_i` by dimension")

Proof: `(A, B) ↦ A + iB` is a real linear isomorphism `su(m) × su(m) ≅ sl(m, ℂ)`, and
`dim_ℝ sl(m, ℂ) = 2 dim_ℂ sl(m, ℂ) = 2(m² − 1)`.
-/

open Matrix Complex Module

namespace QA

variable {m : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Mat" => Matrix (Fin m) (Fin m) ℂ

theorem finrank_sl (hm : 0 < m) : finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin m) ℂ ℂ)) = m ^ 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin m) ℂ ℂ)
  have hr : LinearMap.range (Matrix.traceLinearMap (Fin m) ℂ ℂ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨c • Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1, ?_⟩
    simp [traceLinearMap_apply, trace_smul]
  rw [hr, finrank_top, finrank_self, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at h
  have : m * m = m ^ 2 := by ring
  omega

/-- `su(m) × su(m) ≅ sl(m, ℂ)` over `ℝ` -/
noncomputable def suProdEquiv :
    (suLie m × suLie m) ≃ₗ[ℝ] LinearMap.ker (Matrix.traceLinearMap (Fin m) ℂ ℂ) where
  toFun p := ⟨(p.1 : Mat) + I • (p.2 : Mat), by
    rw [LinearMap.mem_ker, traceLinearMap_apply]; exact trace_of_su p.1.2 p.2.2⟩
  map_add' p q := Subtype.ext (by
    show ((p.1 : Mat) + (q.1 : Mat)) + I • ((p.2 : Mat) + (q.2 : Mat)) =
      ((p.1 : Mat) + I • (p.2 : Mat)) + ((q.1 : Mat) + I • (q.2 : Mat))
    rw [smul_add]; abel)
  map_smul' r p := Subtype.ext (by
    show r • (p.1 : Mat) + I • (r • (p.2 : Mat)) = r • ((p.1 : Mat) + I • (p.2 : Mat))
    rw [real_smul_eq, real_smul_eq, real_smul_eq, smul_add, smul_comm])
  invFun X := (⟨reP X, reP_mem (by have := X.2; rwa [LinearMap.mem_ker, traceLinearMap_apply] at this)⟩,
    ⟨imP X, imP_mem (by have := X.2; rwa [LinearMap.mem_ker, traceLinearMap_apply] at this)⟩)
  left_inv p := by
    have h1 : (p.1 : Mat) ∈ suSet m := p.1.2
    have h2 : (p.2 : Mat) ∈ suSet m := p.2.2
    apply Prod.ext <;> apply Subtype.ext
    · show reP ((p.1 : Mat) + I • (p.2 : Mat)) = p.1
      exact reP_of h1 h2
    · show imP ((p.1 : Mat) + I • (p.2 : Mat)) = p.2
      exact imP_of h1 h2
  right_inv X := Subtype.ext (by show reP (X : Mat) + I • imP (X : Mat) = X; exact re_add_im _)

theorem finrank_su (hm : 0 < m) : finrank ℝ (suLie m) = m ^ 2 - 1 := by
  have h1 := (suProdEquiv (m := m)).finrank_eq
  rw [finrank_prod, finrank_real_of_complex, finrank_sl hm] at h1
  omega

/-- **`m_i = m_j` by dimension** -/
theorem eq_of_su_equiv {m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (φ : suLie m ≃ₗ⁅ℝ⁆ suLie m') : m = m' := by
  have h := (φ.toLinearEquiv).finrank_eq
  rw [finrank_su hm, finrank_su hm'] at h
  have h1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have h2 : 1 ≤ m' ^ 2 := Nat.one_le_pow _ _ hm'
  have : m ^ 2 = m' ^ 2 := by omega
  exact Nat.pow_left_injective two_ne_zero this

/-- (eq:w3-intertwine): a map whose graph is stable under `(c, d)` intertwines `c` and `d` -/
theorem graph_intertwine {α β : Type*} (φ : α → β) (H : Set (α × β)) (hH : ∀ x y, (x, y) ∈ H ↔ y = φ x)
    (c : α → α) (d : β → β) (hcd : ∀ x y, (x, y) ∈ H → (c x, d y) ∈ H) (x : α) : φ (c x) = d (φ x) :=
  ((hH _ _).mp (hcd x (φ x) ((hH x (φ x)).mpr rfl))).symm

/-- **the isomorphisms of `thm:w3-blocks` are implemented by unitary maps** (two lists of counts `m, m'`): the
counts agree and `φ = Ad T` with `T : ℂ^m → ℂ^{m'}` unitary, `T w = w'` -/
theorem su_equiv_implement' {m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (φ : suLie m ≃ₗ⁅ℝ⁆ suLie m')
    {w : Fin m → ℂ} {w' : Fin m' → ℂ} (hw : star w ⬝ᵥ w = 1) (hw' : star w' ⬝ᵥ w' = 1)
    (hR : ∀ A : suLie m, (φ ⟨Rf w * A * Rfi w, conjR_mem_su hw A.2⟩ : Matrix (Fin m') (Fin m') ℂ) =
      Rf w' * (φ A : Matrix (Fin m') (Fin m') ℂ) * Rfi w') :
    m = m' ∧ ∃ T : Matrix (Fin m') (Fin m) ℂ, Tᴴ * T = 1 ∧ T *ᵥ w = w' ∧
      ∀ A : suLie m, (φ A : Matrix (Fin m') (Fin m') ℂ) = T * (A : Mat) * Tᴴ := by
  obtain rfl := eq_of_su_equiv hm hm' φ
  exact ⟨rfl, su_equiv_implement hm φ hw hw' hR⟩

end QA
