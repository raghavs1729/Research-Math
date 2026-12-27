import P.QA.SL
import P.QA.Goursat
import Mathlib.Algebra.Lie.OfAssociative

/-!
# QA/SuLie — `su(n)` as a real Lie algebra (w3-mono.tex `lem:w3-simple`, `lem:w3-goursat`)

`suLie n` is the Lie subalgebra of traceless skew-Hermitian matrices of `gl(n, ℂ)` (over `ℝ`). For `n ≥ 2` it
satisfies the hypotheses of `QA.lie_goursat`, `QA.lie_goursat_three`: only trivial ideals
(`simpleIdeals_su`, from `QA.su_ideal`) and not abelian (`su_not_abelian`).
-/

open Matrix

namespace QA

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- `su(n)` as a real Lie subalgebra of `n × n` complex matrices -/
def suLie (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  toSubmodule := suSub n
  lie_mem' {X Y} hX hY := by
    rw [Ring.lie_def]; exact bracket_mem_su hX hY

theorem mem_suLie {X : Matrix (Fin n) (Fin n) ℂ} : X ∈ suLie n ↔ X ∈ suSet n := Iff.rfl

theorem simpleIdeals_su : SimpleIdeals ℝ (suLie n) := by
  intro N hN
  by_cases h0 : N = ⊥
  · exact Or.inl h0
  right
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff N).mp h0
  set 𝔞 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := N.map (suLie n).toSubmodule.subtype
  have hmem : ∀ A, A ∈ 𝔞 ↔ ∃ x ∈ N, (x : Matrix (Fin n) (Fin n) ℂ) = A := fun A => by
    simp [𝔞]
  have hsub : ∀ A ∈ 𝔞, A ∈ suSet n := fun A hA => by
    obtain ⟨x, -, rfl⟩ := (hmem A).mp hA; exact x.2
  have hbr : ∀ X ∈ suSet n, ∀ A ∈ 𝔞, X * A - A * X ∈ 𝔞 := by
    intro X hX A hA
    obtain ⟨x, hx, rfl⟩ := (hmem A).mp hA
    refine (hmem _).mpr ⟨⁅(⟨X, hX⟩ : suLie n), x⁆, hN _ x hx, ?_⟩
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  have hA : (a : Matrix (Fin n) (Fin n) ℂ) ∈ 𝔞 := (hmem _).mpr ⟨a, ha, rfl⟩
  have hA0 : (a : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := fun h => ha0 (Subtype.ext h)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hyx⟩ := (hmem _).mp (su_ideal 𝔞 hsub hbr hA hA0 x.2)
  rwa [← Subtype.ext hyx]

theorem su_not_abelian (hn : 2 ≤ n) : ∃ a b : suLie n, ⁅a, b⁆ ≠ 0 := by
  by_contra h
  push_neg at h
  -- then every bracket vanishes, so the span of brackets is `0`, contradicting `su_perfect`
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set X₀ : Matrix (Fin n) (Fin n) ℂ := Eu i0 i1 - Eu i1 i0
  have hX₀ : X₀ ∈ suSet n := ⟨by
      ext a b
      simp only [X₀, Eu, conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply, single_apply, star_sub]
      by_cases h1 : i0 = a <;> by_cases h2 : i1 = b <;> by_cases h3 : i1 = a <;> by_cases h4 : i0 = b <;>
        simp_all,
    by simp [X₀, trace_sub, trace_single_eq_of_ne _ _ _ h01, trace_single_eq_of_ne _ _ _ (Ne.symm h01)]⟩
  have hspan := su_perfect hn hX₀
  have hle : Submodule.span ℝ {M | ∃ Y ∈ suSet n, ∃ Z ∈ suSet n, M = Y * Z - Z * Y} ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro M ⟨Y, hY, Z, hZ, rfl⟩
    have := congrArg Subtype.val (h (⟨Y, hY⟩ : suLie n) (⟨Z, hZ⟩ : suLie n))
    rw [LieSubalgebra.coe_bracket, Ring.lie_def] at this
    simpa using this
  have hX0 : X₀ = 0 := by simpa using hle hspan
  have := congrFun (congrFun hX0 i0) i1
  simp [X₀, Eu, h01, Ne.symm h01] at this

end QA
