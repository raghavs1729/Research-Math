import P.QA.SuDim

/-!
# QA/BlocksAlg — the algebraic part of `thm:w3-blocks` (w3-mono.tex l.252–315)

**Statement** (`blocks_algebra`). Let `m₁, m₂, m₃ ≥ 2`, `w_i` unit vectors, and `𝔥` a real Lie subalgebra of
`su(m₁) × su(m₂) × su(m₃)` whose three projections are onto and which is stable under conjugation by
`(R_{w₁}, R_{w₂}, R_{w₃})` (in the source `𝔥 = [𝔤, 𝔤]`, stable under `G ∋ R`). Then the lists form blocks: either
`𝔥` is everything, or two lists `i, j` have the same count and `𝔥` is the graph `X_j = T X_i T*` of conjugation by
a unitary `T` with `T w_i = w_j` (the third free), or all three counts agree and `𝔥` is the graph of two such
conjugations.

Assembled from `QA.lie_goursat_three`, `QA.simpleIdeals_su`, `QA.su_not_abelian`, `QA.graph_intertwine`
(here inline) and `QA.su_equiv_implement'`.
-/

open Matrix Complex

namespace QA

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ}

/-- conjugation by `R_w` on `su(m)` -/
def AdR {m : ℕ} {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) (A : suLie m) : suLie m :=
  ⟨Rf w * A * Rfi w, conjR_mem_su hw A.2⟩

theorem AdR_zero {m : ℕ} {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) : AdR hw 0 = 0 :=
  Subtype.ext (by simp [AdR])

/-- **the algebraic part of `thm:w3-blocks`** -/
theorem blocks_algebra (h₁ : 2 ≤ m₁) (h₂ : 2 ≤ m₂) (h₃ : 2 ≤ m₃) {w₁ : Fin m₁ → ℂ} {w₂ : Fin m₂ → ℂ}
    {w₃ : Fin m₃ → ℂ} (hw₁ : star w₁ ⬝ᵥ w₁ = 1) (hw₂ : star w₂ ⬝ᵥ w₂ = 1) (hw₃ : star w₃ ⬝ᵥ w₃ = 1)
    (H : LieSubalgebra ℝ (suLie m₁ × (suLie m₂ × suLie m₃)))
    (hp₁ : ∀ x, ∃ y z, (x, (y, z)) ∈ H) (hp₂ : ∀ y, ∃ x z, (x, (y, z)) ∈ H)
    (hp₃ : ∀ z, ∃ x y, (x, (y, z)) ∈ H)
    (hstab : ∀ x y z, (x, (y, z)) ∈ H → (AdR hw₁ x, (AdR hw₂ y, AdR hw₃ z)) ∈ H) :
    (∀ x y z, (x, (y, z)) ∈ H) ∨
    (m₁ = m₂ ∧ ∃ T : Matrix (Fin m₂) (Fin m₁) ℂ, Tᴴ * T = 1 ∧ T *ᵥ w₁ = w₂ ∧
      ∀ x y z, (x, (y, z)) ∈ H ↔ (y : Matrix (Fin m₂) (Fin m₂) ℂ) = T * (x : Matrix (Fin m₁) (Fin m₁) ℂ) * Tᴴ) ∨
    (m₁ = m₃ ∧ ∃ T : Matrix (Fin m₃) (Fin m₁) ℂ, Tᴴ * T = 1 ∧ T *ᵥ w₁ = w₃ ∧
      ∀ x y z, (x, (y, z)) ∈ H ↔ (z : Matrix (Fin m₃) (Fin m₃) ℂ) = T * (x : Matrix (Fin m₁) (Fin m₁) ℂ) * Tᴴ) ∨
    (m₂ = m₃ ∧ ∃ T : Matrix (Fin m₃) (Fin m₂) ℂ, Tᴴ * T = 1 ∧ T *ᵥ w₂ = w₃ ∧
      ∀ x y z, (x, (y, z)) ∈ H ↔ (z : Matrix (Fin m₃) (Fin m₃) ℂ) = T * (y : Matrix (Fin m₂) (Fin m₂) ℂ) * Tᴴ) ∨
    (m₁ = m₂ ∧ m₁ = m₃ ∧ ∃ (T : Matrix (Fin m₂) (Fin m₁) ℂ) (T' : Matrix (Fin m₃) (Fin m₁) ℂ),
      Tᴴ * T = 1 ∧ T *ᵥ w₁ = w₂ ∧ T'ᴴ * T' = 1 ∧ T' *ᵥ w₁ = w₃ ∧
      ∀ x y z, (x, (y, z)) ∈ H ↔ ((y : Matrix (Fin m₂) (Fin m₂) ℂ) = T * (x : Matrix (Fin m₁) (Fin m₁) ℂ) * Tᴴ ∧
        (z : Matrix (Fin m₃) (Fin m₃) ℂ) = T' * (x : Matrix (Fin m₁) (Fin m₁) ℂ) * T'ᴴ)) := by
  have hm₁ : 0 < m₁ := by omega
  have hm₂ : 0 < m₂ := by omega
  have hm₃ : 0 < m₃ := by omega
  rcases lie_goursat_three simpleIdeals_su simpleIdeals_su simpleIdeals_su (su_not_abelian h₃) H hp₁ hp₂ hp₃ with
    t | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, e', he⟩
  · exact Or.inl t
  · -- `{1, 2}` a block
    have hR : ∀ A : suLie m₁, (e (AdR hw₁ A) : Matrix (Fin m₂) (Fin m₂) ℂ) = Rf w₂ * (e A : Matrix _ _ ℂ) * Rfi w₂ := by
      intro A
      have h := hstab A (e A) 0 ((he _ _ _).mpr rfl)
      rw [he] at h
      exact (congrArg Subtype.val h).symm
    obtain ⟨hmm, T, hTT, hTw, hT⟩ := su_equiv_implement' hm₁ hm₂ e hw₁ hw₂ hR
    refine Or.inr (Or.inl ⟨hmm, T, hTT, hTw, fun x y z => ?_⟩)
    rw [he, ← hT, Subtype.ext_iff]
  · -- `{1, 3}` a block
    have hR : ∀ A : suLie m₁, (e (AdR hw₁ A) : Matrix (Fin m₃) (Fin m₃) ℂ) = Rf w₃ * (e A : Matrix _ _ ℂ) * Rfi w₃ := by
      intro A
      have h := hstab A 0 (e A) ((he _ _ _).mpr rfl)
      rw [he] at h
      exact (congrArg Subtype.val h).symm
    obtain ⟨hmm, T, hTT, hTw, hT⟩ := su_equiv_implement' hm₁ hm₃ e hw₁ hw₃ hR
    refine Or.inr (Or.inr (Or.inl ⟨hmm, T, hTT, hTw, fun x y z => ?_⟩))
    rw [he, ← hT, Subtype.ext_iff]
  · -- `{2, 3}` a block
    have hR : ∀ A : suLie m₂, (e (AdR hw₂ A) : Matrix (Fin m₃) (Fin m₃) ℂ) = Rf w₃ * (e A : Matrix _ _ ℂ) * Rfi w₃ := by
      intro A
      have h := hstab 0 A (e A) ((he _ _ _).mpr rfl)
      rw [he] at h
      exact (congrArg Subtype.val h).symm
    obtain ⟨hmm, T, hTT, hTw, hT⟩ := su_equiv_implement' hm₂ hm₃ e hw₂ hw₃ hR
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hmm, T, hTT, hTw, fun x y z => ?_⟩)))
    rw [he, ← hT, Subtype.ext_iff]
  · -- one block of three lists
    have hR : ∀ A : suLie m₁, (e (AdR hw₁ A) : Matrix (Fin m₂) (Fin m₂) ℂ) = Rf w₂ * (e A : Matrix _ _ ℂ) * Rfi w₂ := by
      intro A
      have h := hstab A (e A) (e' A) ((he _ _ _).mpr ⟨rfl, rfl⟩)
      rw [he] at h
      exact (congrArg Subtype.val h.1).symm
    have hR' : ∀ A : suLie m₁, (e' (AdR hw₁ A) : Matrix (Fin m₃) (Fin m₃) ℂ) = Rf w₃ * (e' A : Matrix _ _ ℂ) * Rfi w₃ := by
      intro A
      have h := hstab A (e A) (e' A) ((he _ _ _).mpr ⟨rfl, rfl⟩)
      rw [he] at h
      exact (congrArg Subtype.val h.2).symm
    obtain ⟨hmm, T, hTT, hTw, hT⟩ := su_equiv_implement' hm₁ hm₂ e hw₁ hw₂ hR
    obtain ⟨hmm', T', hTT', hTw', hT'⟩ := su_equiv_implement' hm₁ hm₃ e' hw₁ hw₃ hR'
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hmm, hmm', T, T', hTT, hTw, hTT', hTw', fun x y z => ?_⟩)))
    rw [he, ← hT, ← hT', Subtype.ext_iff, Subtype.ext_iff]

end QA
