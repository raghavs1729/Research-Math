import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# S5/LocalOnto — local surjectivity and local injectivity from strict derivatives

Used in B5.7: (a) local solvability of the system (3) in the other unknowns (`local_onto`, from
`HasStrictFDerivAt.map_nhds_eq_of_surj`), and the germ identification of (c) (`exists_injOn`, from
`HasStrictFDerivAt.eventually_left_inverse`). Derivative values are computed along lines
(`HasFDerivAt.apply_eq_of_line`).
-/

open Filter Topology

noncomputable section

namespace Circle.S5c

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **local solvability**: if `G(p₀, e₀) = 0` and the partial derivative in `e` is onto, then for `p`
near `p₀` there is a solution `e` near `e₀` -/
theorem local_onto (G : P × E → F) (p0 : P) (e0 : E) (G' : P × E →L[ℂ] F)
    (hG : HasStrictFDerivAt G G' (p0, e0)) (h0 : G (p0, e0) = 0)
    (hsurj : ∀ y : F, ∃ w : E, G' (0, w) = y) :
    ∀ ε > 0, ∃ δ > 0, ∀ p, ‖p - p0‖ < δ → ∃ e, ‖e - e0‖ < ε ∧ G (p, e) = 0 := by
  intro ε hε
  let H : P × E → P × F := fun x => (x.1, G x)
  have hH : HasStrictFDerivAt H ((ContinuousLinearMap.fst ℂ P E).prod G') (p0, e0) :=
    hasStrictFDerivAt_fst.prodMk hG
  have hrange : ((ContinuousLinearMap.fst ℂ P E).prod G').range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨q, y⟩
    obtain ⟨w, hw⟩ := hsurj (y - G' (q, 0))
    refine ⟨(q, w), ?_⟩
    have : G' (q, w) = G' (q, 0) + G' (0, w) := by
      rw [← map_add]; simp
    simp [this, hw]
  have hmap := hH.map_nhds_eq_of_surj hrange
  have hball : Metric.ball (p0, e0) ε ∈ 𝓝 (p0, e0) := Metric.ball_mem_nhds _ hε
  have himg : H '' Metric.ball (p0, e0) ε ∈ 𝓝 (H (p0, e0)) := by
    rw [← hmap]; exact Filter.image_mem_map hball
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp himg
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have hin : (p, (0 : F)) ∈ Metric.ball (H (p0, e0)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [H, h0, dist_self]
    rw [dist_eq_norm]
    exact max_lt hp hδ
  obtain ⟨⟨p', e⟩, hmem, heq⟩ := hsub hin
  simp only [H, Prod.mk.injEq] at heq
  obtain ⟨rfl, hG0⟩ := heq
  refine ⟨e, ?_, hG0⟩
  rw [Metric.mem_ball, Prod.dist_eq] at hmem
  rw [← dist_eq_norm]
  exact lt_of_le_of_lt (le_max_right _ _) hmem

/-- a derivative evaluated through a line -/
theorem HasFDerivAt.apply_eq_of_line {f : E → F} {f' : E →L[ℂ] F} {x v : E} {y : F}
    (hf : HasFDerivAt f f' x) (hl : HasDerivAt (fun ε : ℂ => f (x + ε • v)) y 0) : f' v = y := by
  have hline : HasDerivAt (fun ε : ℂ => x + ε • v) v 0 := by
    have h1 : HasDerivAt (fun ε : ℂ => ε • v) ((1 : ℂ) • v) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const v
    have h2 : HasDerivAt (fun ε : ℂ => x + ε • v) ((1 : ℂ) • v) 0 :=
      (hasDerivAt_const_add_iff x).mpr h1
    simpa using h2
  have hf' : HasFDerivAt f f' (x + (0 : ℂ) • v) := by simpa using hf
  exact (hf'.comp_hasDerivAt (0 : ℂ) hline).unique hl

/-- **local injectivity** at a point where the strict derivative is an isomorphism -/
theorem exists_injOn {f : E → F} {f' : E ≃L[ℂ] F} {a : E}
    (hf : HasStrictFDerivAt f (f' : E →L[ℂ] F) a) : ∃ U ∈ 𝓝 a, Set.InjOn f U := by
  obtain ⟨U, hU, hinv⟩ := hf.eventually_left_inverse.exists_mem
  exact ⟨U, hU, fun x hx y hy hxy => by rw [← hinv x hx, ← hinv y hy, hxy]⟩

/-- an injective continuous endomorphism of a finite-dimensional space is an isomorphism -/
theorem exists_equiv_of_injective [FiniteDimensional ℂ E] (f' : E →L[ℂ] E)
    (hinj : Function.Injective f') : ∃ e : E ≃L[ℂ] E, (e : E →L[ℂ] E) = f' := by
  refine ⟨(LinearEquiv.ofInjectiveEndo (f' : E →ₗ[ℂ] E) hinj).toContinuousLinearEquiv, ?_⟩
  ext x
  rfl

end Circle.S5c
