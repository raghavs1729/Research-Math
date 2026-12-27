import P.S45.Iso3Lines
import P.S45.AlgBranchCore
import P.S3.OrdField

/-!
# S45/ChartDenseOpen — `Iso3.ChartDense` from an open set of polar coordinates

`chartDense_of_open`: if, off a proper closed set `{cZ = 0}`, every point `polarPt q` with `q` in a nonempty open
set `U` of `ℂ^{SV}` is a chart point `(e^t, Z_t (y(t, v) + w))` with `GoodPt G T t v w`, then the chart points are
Zariski dense (`Iso3.ChartDense T G`). Proof: the polar substitution `polarSubE` is injective
(`S3.PV.polarSubE_injective`) and a nonzero polynomial does not vanish on a nonempty open set
(`AlgBranch.eq_zero_of_open`). The hypothesis is the shape of Form 2 of B3.16 (`S3.G16.GraphChartAtRSC`,
), with `U` the points `q` of the neighbourhood `N` with `q none ≠ 0`.
-/

open MvPolynomial Matrix Circle S3 S3.PV

noncomputable section

namespace Circle

namespace S45

namespace Iso3

variable {m₁ m₂ m₃ : ℕ}

theorem eval_polarSubE (q : SV m₁ m₂ m₃ → ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    eval q (polarSubE f) = eval (S3.G16.polarPt q) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f o hf => simp only [map_mul, hf, eval_X]; rfl

/-- **the chart points are Zariski dense, from an open set of polar coordinates** -/
theorem chartDense_of_open (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (h : ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧ ∃ U : Set (SV m₁ m₂ m₃ → ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ q ∈ U, eval (S3.G16.polarPt q) cZ ≠ 0 →
        ∃ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), GoodPt G T t v w ∧
          S3.GPt.ptOf T t (G.y t v + w) = S3.G16.polarPt q) :
    ChartDense T G := by
  obtain ⟨cZ, hcZ, U, hU, hne, hpts⟩ := h
  intro c hc
  have hg : polarSubE (c * cZ) ≠ 0 := fun h0 =>
    mul_ne_zero hc hcZ (polarSubE_injective (by rw [h0, map_zero]))
  have : ∃ q ∈ U, eval q (polarSubE (c * cZ)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (AlgBranch.eq_zero_of_open hU hne hcon)
  obtain ⟨q, hq, hev⟩ := this
  rw [eval_polarSubE, eval_mul] at hev
  obtain ⟨t, v, w, hgood, hpt⟩ := hpts q hq (right_ne_zero_of_mul hev)
  exact ⟨t, v, w, hgood, by rw [hpt]; exact left_ne_zero_of_mul hev⟩

theorem polarPt_none (q : SV m₁ m₂ m₃ → ℂ) : S3.G16.polarPt q none = 1 + q none := by
  simp [S3.G16.polarPt, polarSubE]

/-- **the chart points are Zariski dense, from Form 2 of B3.16** (the clauses of `S3.G16.GraphChartAtRSC` that are
used, with `ω` in place of its `wOf`: any continuous map hitting `G.v₀`) -/
theorem chartDense_of_form2 (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hρ : 0 < G.ρ)
    (ω : (Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) → Idx m₁ m₂ m₃ → ℂ) (hω : Continuous ω) (hv₀ : ∃ vt₀, ω vt₀ = G.v₀)
    (h : ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
        ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, eval vt c ≠ 0 → ‖ω vt - G.v₀‖ < G.ρ →
          ∃ N ∈ nhds (S3.G16.baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ,
            ∀ q ∈ N, q none ≠ 0 →
              G.Pt (Complex.log (1 + q none)) (vc q) ∧
              wc q ∈ G.Kker T (Complex.log (1 + q none)) (vc q) ∧
              (∀ a, S3.G16.polarPt q (some a) =
                S3.G16.Zt T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
              (∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i ≠ 0) ∧
              (eval (S3.G16.polarPt q) cZ ≠ 0 →
                ∀ h, T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) *ᵥ h = 0 ↔
                  ∃ h₀ ∈ G.H0 T (Complex.log (1 + q none)) (vc q), ∃ c : ℂ, h = h₀ + c • wc q)) :
    ChartDense T G := by
  obtain ⟨cZ, hcZ, c, hc, hN⟩ := h
  obtain ⟨vt₀, hvt₀⟩ := hv₀
  -- a base point off `c` in the ball
  have hVo : IsOpen {vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ | ‖ω vt - G.v₀‖ < G.ρ} :=
    isOpen_lt (hω.sub continuous_const).norm continuous_const
  have hVne : {vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ | ‖ω vt - G.v₀‖ < G.ρ}.Nonempty :=
    ⟨vt₀, by show ‖ω vt₀ - G.v₀‖ < G.ρ; rw [hvt₀, sub_self, norm_zero]; exact hρ⟩
  have : ∃ vt, ‖ω vt - G.v₀‖ < G.ρ ∧ eval vt c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (AlgBranch.eq_zero_of_open hVo hVne hcon)
  obtain ⟨vt, hball, hcv⟩ := this
  obtain ⟨N, hNn, vc, wc, hq⟩ := hN vt hcv hball
  -- the open set
  have hcont : Continuous fun q : SV m₁ m₂ m₃ → ℂ => q none := continuous_apply none
  refine chartDense_of_open T G ⟨cZ, hcZ, interior N ∩ ({q | q none ≠ 0} ∩ {q | 1 + q none ≠ 0}),
    isOpen_interior.inter ((isOpen_ne_fun hcont continuous_const).inter
      (isOpen_ne_fun (continuous_const.add hcont) continuous_const)), ?_, ?_⟩
  · -- nonempty
    have hb : S3.G16.baseQ vt ∈ interior N := mem_interior_iff_mem_nhds.2 hNn
    have hup : Continuous fun ε : ℂ => Function.update (S3.G16.baseQ vt) none ε :=
      continuous_const.update none continuous_id
    have h0 : Function.update (S3.G16.baseQ vt) none (0 : ℂ) = S3.G16.baseQ vt := by
      rw [Function.update_eq_self_iff]; rfl
    have hpre : (fun ε : ℂ => Function.update (S3.G16.baseQ vt) none ε) ⁻¹' interior N ∈ nhds (0 : ℂ) :=
      hup.continuousAt.preimage_mem_nhds (by rw [h0]; exact isOpen_interior.mem_nhds hb)
    obtain ⟨r, hr, hball'⟩ := Metric.mem_nhds_iff.1 hpre
    set ε : ℂ := ((min r 1 / 2 : ℝ) : ℂ) with hε
    have hpos : 0 < min r 1 / 2 := by positivity
    have hεr : ε ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, hε, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      have := min_le_left r 1
      linarith
    refine ⟨Function.update (S3.G16.baseQ vt) none ε, hball' hεr, ?_, ?_⟩
    · show Function.update (S3.G16.baseQ vt) none ε none ≠ 0
      rw [Function.update_self, hε]
      exact_mod_cast hpos.ne'
    · show 1 + Function.update (S3.G16.baseQ vt) none ε none ≠ 0
      rw [Function.update_self, hε]
      have : (0 : ℝ) < 1 + min r 1 / 2 := by positivity
      exact_mod_cast this.ne'
  · rintro q ⟨hqN, hq0, hq1⟩ hcZq
    obtain ⟨hPt, hK, hpol, hnu, hker⟩ := hq q (interior_subset hqN) hq0
    refine ⟨Complex.log (1 + q none), vc q, wc q, ⟨hPt, hK, hnu, hker hcZq⟩, ?_⟩
    funext o
    rcases o with _ | a
    · show Complex.exp (Complex.log (1 + q none)) = _
      rw [Complex.exp_log hq1, polarPt_none]
    · exact (hpol a).symm

end Iso3

end S45

end Circle
