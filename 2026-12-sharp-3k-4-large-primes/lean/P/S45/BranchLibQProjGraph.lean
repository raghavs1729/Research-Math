import P.S45.BranchLibQBase
import P.S45.BranchLibQFocalProductProof
import P.S3.VanishFin

/-!
# The graph points as a holomorphic image of a connected open set (B3.8)

`graphPoints` (`P/Circle/S3Defs.lean`) are `(e^t, e^{t b} y(t, v))`, `0 < |t| < ε`, `v ∈ E`, `‖v − v₀‖ < ρ`.
With `v = gE w` (coordinates of `E` at the non-representatives) they are the image `gMap '' gU` of
`gU = {(t, w) : 0 < |t| < ε, ‖gE w − v₀‖ < ρ}`, which is open and connected (the image of a convex set under
`(r, θ, w) ↦ (r e^{iθ}, w)`), and `gMap` is holomorphic on it.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)

/-- the coordinates `(z, x)` of the graph point with parameters `(t, w)` -/
def gMap (q : ℂ × (NRi hn → ℂ)) : ZX m₁ m₂ m₃ → ℂ :=
  fun o => Option.elim o (Complex.exp q.1)
    (fun a => Complex.exp (q.1 * (T.startOf a : ℂ)) * G.y q.1 (gE hn ℂ *ᵥ q.2) a)

/-- the parameter domain -/
def gU : Set (ℂ × (NRi hn → ℂ)) := {q | 0 < ‖q.1‖ ∧ ‖q.1‖ < G.ε ∧ ‖gE hn ℂ *ᵥ q.2 - G.v₀‖ < G.ρ}

/-- the graph points as points of `ℂ^{ZX}` -/
def gPts : Set (ZX m₁ m₂ m₃ → ℂ) := (fun pt => fun o => Option.elim o pt.1 pt.2) '' G.graphPoints T

theorem evalZX_eq (pt : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    evalZX pt g = eval (fun o => Option.elim o pt.1 pt.2) g := rfl

theorem gPts_eq : gPts T G = gMap T hn G '' gU hn G := by
  ext pt; constructor
  · rintro ⟨_, ⟨t, v, ht0, ht, hv, hvr, rfl⟩, rfl⟩
    refine ⟨(t, fun b => v b.1), ⟨ht0, ht, ?_⟩, ?_⟩
    · show ‖gE hn ℂ *ᵥ (fun b => v b.1) - G.v₀‖ < G.ρ
      rw [gE_mulVec_restrict hn hv]; exact hvr
    · funext o; rcases o with _ | a
      · rfl
      · show Complex.exp (t * (T.startOf a : ℂ)) * G.y t (gE hn ℂ *ᵥ fun b => v b.1) a = _
        rw [gE_mulVec_restrict hn hv]; rfl
  · rintro ⟨q, ⟨ht0, ht, hv⟩, rfl⟩
    refine ⟨_, ⟨q.1, gE hn ℂ *ᵥ q.2, ht0, ht, gE_mulVec_mem hn _, hv, rfl⟩, ?_⟩
    funext o; rcases o with _ | a <;> rfl

theorem isOpen_gU : IsOpen (gU hn G) := by
  have hc : Continuous fun q : ℂ × (NRi hn → ℂ) => gE hn ℂ *ᵥ q.2 :=
    continuous_const.matrix_mulVec continuous_snd
  have h1 : IsOpen {q : ℂ × (NRi hn → ℂ) | 0 < ‖q.1‖} := isOpen_lt continuous_const continuous_fst.norm
  have h2 : IsOpen {q : ℂ × (NRi hn → ℂ) | ‖q.1‖ < G.ε} := isOpen_lt continuous_fst.norm continuous_const
  have h3 : IsOpen {q : ℂ × (NRi hn → ℂ) | ‖gE hn ℂ *ᵥ q.2 - G.v₀‖ < G.ρ} :=
    isOpen_lt (hc.sub continuous_const).norm continuous_const
  exact h1.inter (h2.inter h3)

theorem isPreconnected_gU : IsPreconnected (gU hn G) := by
  set B : Set (NRi hn → ℂ) := {w | ‖gE hn ℂ *ᵥ w - G.v₀‖ < G.ρ}
  set A : Set ((ℝ × ℝ) × (NRi hn → ℂ)) := (Set.Ioo 0 G.ε ×ˢ Set.univ) ×ˢ B
  set ψ : (ℝ × ℝ) × (NRi hn → ℂ) → ℂ × (NRi hn → ℂ) :=
    fun a => ((a.1.1 : ℂ) * Complex.exp (a.1.2 * Complex.I), a.2)
  have hB : Convex ℝ B := by
    have : B = ((Matrix.mulVecLin (gE hn ℂ)).restrictScalars ℝ) ⁻¹' Metric.ball G.v₀ G.ρ := by
      ext w; simp [B, dist_eq_norm]
    rw [this]; exact (convex_ball _ _).linear_preimage _
  have hA : Convex ℝ A := ((convex_Ioo 0 G.ε).prod convex_univ).prod hB
  have hψ : Continuous ψ := by
    refine Continuous.prodMk ?_ continuous_snd
    exact (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
        continuous_const))
  have himg : ψ '' A = gU hn G := by
    ext q; constructor
    · rintro ⟨⟨⟨r, θ⟩, w⟩, ⟨⟨hr, -⟩, hw⟩, rfl⟩
      have hn' : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact ⟨by rw [hn']; exact hr.1, by rw [hn']; exact hr.2, hw⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨⟨‖q.1‖, Complex.arg q.1⟩, q.2⟩, ⟨⟨⟨h0, h1⟩, trivial⟩, h2⟩, ?_⟩
      exact Prod.ext (Complex.norm_mul_exp_arg_mul_I q.1) rfl
  rw [← himg]; exact hA.isPreconnected.image _ hψ.continuousOn

theorem gU_nonempty (hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hε : 0 < G.ε)
    (hρ : 0 < G.ρ) : (gU hn G).Nonempty := by
  refine ⟨((G.ε / 2 : ℝ), fun b => G.v₀ b.1), ?_, ?_, ?_⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]; rw [abs_of_pos (by positivity)]; positivity
  · simp only [Complex.norm_real, Real.norm_eq_abs]; rw [abs_of_pos (by positivity)]; linarith
  · show ‖gE hn ℂ *ᵥ (fun b => G.v₀ b.1) - G.v₀‖ < G.ρ
    rw [gE_mulVec_restrict hn hv₀, sub_self, norm_zero]; exact hρ

theorem differentiableOn_gMap
    (hhol : DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
      (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ)) :
    DifferentiableOn ℂ (gMap T hn G) (gU hn G) := by
  intro q hq
  refine DifferentiableAt.differentiableWithinAt ?_
  have hopen : IsOpen (Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hL : Differentiable ℂ fun q : ℂ × (NRi hn → ℂ) => gE hn ℂ *ᵥ q.2 :=
    ((Matrix.mulVecLin (gE hn ℂ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℂ ℂ (NRi hn → ℂ))).differentiable
  have hmem : (q.1, gE hn ℂ *ᵥ q.2) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
    ⟨by simpa using hq.2.1, by simpa [dist_eq_norm] using hq.2.2⟩
  have hp : DifferentiableAt ℂ (fun q : ℂ × (NRi hn → ℂ) => G.p q.1 (gE hn ℂ *ᵥ q.2)) q :=
    DifferentiableAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
      (f := fun q : ℂ × (NRi hn → ℂ) => (q.1, gE hn ℂ *ᵥ q.2)) q
      ((hhol _ hmem).differentiableAt (hopen.mem_nhds hmem)) (differentiableAt_fst.prodMk (hL q))
  rw [differentiableAt_pi]
  rintro (_ | a)
  · exact Complex.differentiable_exp.differentiableAt.comp q differentiableAt_fst
  · show DifferentiableAt ℂ (fun q : ℂ × (NRi hn → ℂ) => Complex.exp (q.1 * (T.startOf a : ℂ)) *
      (gE hn ℂ *ᵥ q.2 + q.1 • ∑ l, G.p q.1 (gE hn ℂ *ᵥ q.2) l • (eVec l : Idx m₁ m₂ m₃ → ℂ)) a) q
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine ((differentiableAt_fst.mul_const _).cexp).mul ?_
    refine ((differentiableAt_pi.1 (hL q)) a).add (differentiableAt_fst.mul ?_)
    have h := DifferentiableAt.sum (u := Finset.univ) (A := fun l (q : ℂ × (NRi hn → ℂ)) =>
      G.p q.1 (gE hn ℂ *ᵥ q.2) l * (eVec l : Idx m₁ m₂ m₃ → ℂ) a)
      fun l _ => ((differentiableAt_pi.1 hp) l).mul_const _
    have e : (∑ l, fun q : ℂ × (NRi hn → ℂ) => G.p q.1 (gE hn ℂ *ᵥ q.2) l * (eVec l : Idx m₁ m₂ m₃ → ℂ) a) =
        fun q => ∑ l, G.p q.1 (gE hn ℂ *ᵥ q.2) l * (eVec l : Idx m₁ m₂ m₃ → ℂ) a := by
      funext q; simp only [Finset.sum_apply]
    rw [e] at h; exact h

end S3Q
