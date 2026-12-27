import P.QE2.Blocks
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Group.Basic

/-!
# QE2/Near — continuity near a point: values at `t` of the full-digit families, and functions of `(t, X(t))`
-/

open Finset

noncomputable section

namespace Circle.QE2

open Circle Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the digit index set -/
abbrev DIdx (T : Trio m₁ m₂ m₃) (Q : ℕ) := ↥(Finset.univ.sigma (fullDigits T Q))

/-- `(y, t) ↦ (Σ_u y_{v,u} t^u)_v` -/
def evalD (T : Trio m₁ m₂ m₃) (Q : ℕ) (p : (DIdx T Q → ℂ) × ℂ) : Idx m₁ m₂ m₃ → ℂ := fun v =>
  ∑ u ∈ (fullDigits T Q v).attach, p.1 ⟨⟨v, u.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ v, u.2⟩⟩ * p.2 ^ (u.1 : ℤ)

theorem evalArr_eq_evalD (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) :
    evalArr T Q x t = evalD T Q (fun i => x i.1.1 i.1.2, t) := by
  funext v
  simp only [evalArr, evalD]
  rw [← Finset.sum_attach]

theorem continuousAt_evalD (T : Trio m₁ m₂ m₃) (Q : ℕ) (p0 : (DIdx T Q → ℂ) × ℂ) (h0 : p0.2 ≠ 0) :
    ContinuousAt (evalD T Q) p0 := by
  refine continuousAt_pi.2 fun v => ?_
  simp only [evalD]
  refine tendsto_finsetSum _ fun u _ => ?_
  refine ContinuousAt.mul ?_ ?_
  · exact ((continuous_apply _).comp continuous_fst).continuousAt
  · exact (continuousAt_zpow₀ _ _ (Or.inl h0)).comp continuous_snd.continuousAt

/-- **closeness of the values `X(t)`** -/
theorem evalArr_near (T : Trio m₁ m₂ m₃) (Q : ℕ) (x0 : Idx m₁ m₂ m₃ → ℤ → ℂ) {t0 : ℂ} (ht0 : t0 ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ),
      (∀ v u, u ∈ fullDigits T Q v → ‖x v u - x0 v u‖ < ε) → ‖t - t0‖ < ε →
        ‖t - t0‖ < δ ∧ ∀ v, ‖evalArr T Q x t v - evalArr T Q x0 t0 v‖ < δ := by
  obtain ⟨η, hη, hc⟩ := Metric.continuousAt_iff.mp
    (continuousAt_evalD T Q (fun i => x0 i.1.1 i.1.2, t0) ht0) δ hδ
  refine ⟨min η δ, lt_min hη hδ, fun x t hx ht => ⟨lt_of_lt_of_le ht (min_le_right _ _), fun v => ?_⟩⟩
  have hd : dist (fun i : DIdx T Q => x i.1.1 i.1.2, t) (fun i : DIdx T Q => x0 i.1.1 i.1.2, t0) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_pi_lt_iff hη).mpr fun i => ?_, ?_⟩
    · rw [dist_eq_norm]
      exact lt_of_lt_of_le (hx i.1.1 i.1.2 (Finset.mem_sigma.mp i.2).2) (min_le_left _ _)
    · rw [dist_eq_norm]; exact lt_of_lt_of_le ht (min_le_left _ _)
  have := hc hd
  rw [← evalArr_eq_evalD, ← evalArr_eq_evalD] at this
  have h2 := (dist_pi_lt_iff hδ).mp this v
  rwa [dist_eq_norm] at h2

/-- **closeness of a function of `(t, X(t))`**, continuous at the base point -/
theorem fun_near (T : Trio m₁ m₂ m₃) (Q : ℕ) (x0 : Idx m₁ m₂ m₃ → ℤ → ℂ) {t0 : ℂ} (ht0 : t0 ≠ 0)
    (G : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ) (hG : ContinuousAt G (t0, evalArr T Q x0 t0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ),
      (∀ v u, u ∈ fullDigits T Q v → ‖x v u - x0 v u‖ < ε) → ‖t - t0‖ < ε →
        ‖G (t, evalArr T Q x t) - G (t0, evalArr T Q x0 t0)‖ < δ := by
  obtain ⟨η, hη, hc⟩ := Metric.continuousAt_iff.mp hG δ hδ
  obtain ⟨ε, hε, hn⟩ := evalArr_near T Q x0 ht0 hη
  refine ⟨ε, hε, fun x t hx ht => ?_⟩
  obtain ⟨h1, h2⟩ := hn x t hx ht
  have hd : dist (t, evalArr T Q x t) (t0, evalArr T Q x0 t0) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by rw [dist_eq_norm]; exact h1, (dist_pi_lt_iff hη).mpr fun v => ?_⟩
    rw [dist_eq_norm]; exact h2 v
  have := hc hd
  rwa [dist_eq_norm] at this

/-- a positive number below finitely many positive numbers -/
theorem exists_pos_le_all {ι : Type*} [Fintype ι] (δs : ι → ℝ) (h : ∀ i, 0 < δs i) :
    ∃ δ > 0, ∀ i, δ ≤ δs i := by
  classical
  by_cases hι : Nonempty ι
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty δs, ?_, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δs
    rw [hi]; exact h i
  · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hι⟩

end Circle.QE2
