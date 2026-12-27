import P.S45.TanGraphFinal
import P.QD.QGTanGraph

/-!
# QD/QGTanGraph2 — `QuarterChartGInput` from the two named inputs, at the quarter

the tangent graph (files `TanGraphChartStmt`, `TanGraphAlg`, `TanGraphSpec`, `TanGraphPt`,
`TanGraphChart`, `TanGraphFinal` copied unchanged) proves `ChartGData` from `ChartBase` (section 3: the affine chart
of `ℓ` inside any open set of chart parameters) and `GraphEigenAll` (B3.16 at points, decomposition-free), using the
positive active orbit only for Galois-closedness and `Δ ≠ ∅`, and the matched minimum only for `MM.T` and nonempty
lists. Here the same with `QM.T`, the orbit facts from `IsQuarterActive`, lists nonempty by `quarter_pos` (script
substitution).

* `QChartBase QM S3`, `QGraphEigenAll QM S3 ED Δ` — the statements with `MM.T ↦ QM.T`.
* `quarterChartG_of : (∀ QM S3, QChartBase QM S3) → (∀ active orbit, QGraphEigenAll …) → QuarterChartGInput`.
-/

open MvPolynomial Filter Topology Matrix

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **named input (section 3)**: the affine chart of `ℓ` inside any open set of chart parameters -/
def QChartBase (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) : Prop :=
  ∀ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O → (∃ tv ∈ O, S3.G.Pt tv.1 tv.2) →
  ∃ (p : ℕ) (B : Set (Fin p → ℂ)) (r : ℝ) (tf : (Fin p → ℂ) → ℂ) (vf : (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (hf : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ),
    IsOpen B ∧ B.Nonempty ∧ 0 < r ∧ ContinuousOn tf B ∧ ContinuousOn vf B ∧ (∀ j, ContinuousOn (hf j) B) ∧
    (∀ b ∈ B, (tf b, vf b) ∈ O ∧ S3.G.Pt (tf b) (vf b) ∧
      ∀ j, hf j b ∈ S3.G.Kker QM.T (tf b) (vf b) ∧ S3.G.nu (tf b) (vf b) (hf j b) = Pi.single j 1) ∧
    ∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, ∀ O' ∈ 𝓝 u,
      chartMap (Xc S3.G QM.T tf vf) (Wc QM.T tf hf) '' O' ∈ 𝓝 (chartMap (Xc S3.G QM.T tf vf) (Wc QM.T tf hf) u)

/-- **named input (B3.16 at points, decomposition-free)** -/
def QGraphEigenAll (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O ∧ (∃ tv ∈ O, S3.G.Pt tv.1 tv.2) ∧ ∃ δ > (0 : ℝ),
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ t v, (t, v) ∈ O → S3.G.Pt t v → ∀ w ∈ S3.G.Kker QM.T t v, ‖w‖ < δ → (∀ i, S3.G.nu t v w i ≠ 0) →
      eval (ptZX (Complex.exp t, zt QM.T t (S3.G.y t v + w))) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptZX (Complex.exp t, zt QM.T t (S3.G.y t v + w))) Lam →
        ∃ s₀ ∈ Δ, ∑ a, Lam s₀ a * zt QM.T t (S3.G.y t v) a = 0 ∧
          ∀ s, 1 ≤ ED.d s → ∑ a, Lam s a * zt QM.T t (S3.G.y t v) a = 0 → s = s₀

theorem q_y_continuousOn (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) {p : ℕ} {B : Set (Fin p → ℂ)}
    {tf : (Fin p → ℂ) → ℂ} {vf : (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (htc : ContinuousOn tf B) (hvc : ContinuousOn vf B) (hpt : ∀ b ∈ B, S3.G.Pt (tf b) (vf b)) :
    ContinuousOn (fun b => S3.G.y (tf b) (vf b)) B := by
  have hp : ContinuousOn (fun b => S3.G.p (tf b) (vf b)) B := by
    have h1 := S3.hG.2.2.2.1.continuousOn
    refine h1.comp (htc.prodMk hvc) fun b hb => ?_
    obtain ⟨-, h2, -, h4⟩ := hpt b hb
    exact Set.mk_mem_prod (mem_ball_zero_iff.2 h2) (mem_ball_iff_norm.2 h4)
  unfold FocalChart.y
  refine hvc.add (htc.smul (continuousOn_finsetSum _ fun l _ => ?_))
  exact ((continuous_apply l).comp_continuousOn hp).smul continuousOn_const

theorem q_xc_continuousOn (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) {p : ℕ} {B : Set (Fin p → ℂ)}
    {tf : (Fin p → ℂ) → ℂ} {vf : (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (htc : ContinuousOn tf B) (hvc : ContinuousOn vf B) (hpt : ∀ b ∈ B, S3.G.Pt (tf b) (vf b)) :
    ContinuousOn (Xc S3.G QM.T tf vf) B := by
  have hy := zt_continuousOn QM.T htc (q_y_continuousOn QM S3 htc hvc hpt)
  refine continuousOn_pi.2 fun o => ?_
  rcases o with _ | a
  · exact Complex.continuous_exp.comp_continuousOn htc
  · exact (continuous_apply a).comp_continuousOn hy

/-- **`ChartGData` from `ChartBase` and `GraphEigenAll`** -/
theorem q_chartGData_of {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hB : QChartBase QM S3) (hE : QGraphEigenAll QM S3 ED Δ)
    (hΔ : IsQuarterActive QM S3 ED Δ) : QChartGData QM S3 ED Δ := by
  classical
  obtain ⟨O, hOo, hO0, δ, hδ, cZ, hcZ, hEig⟩ := hE
  obtain ⟨p, B, r, tf, vf, hf, hBo, hBne, hr, htc, hvc, hhc, hBpt, hΨo⟩ := hB O hOo hO0
  set X := Xc S3.G QM.T tf vf with hXdef
  set W := Wc QM.T tf hf with hWdef
  set Ψ := chartMap X W with hΨdef
  have hpt : ∀ b ∈ B, S3.G.Pt (tf b) (vf b) := fun b hb => (hBpt b hb).2.1
  have hXc : ContinuousOn X B := q_xc_continuousOn QM S3 htc hvc hpt
  have hWc : ∀ j, ContinuousOn (W j) B := fun j => zt_continuousOn QM.T htc (hhc j)
  have hΨc : ContinuousOn Ψ (B ×ˢ Set.univ) := chartMap_continuousOn hXc hWc
  -- shrinking
  obtain ⟨b₀, hb₀⟩ := hBne
  set g : (Fin p → ℂ) → ℝ := fun b => ∑ j, ‖hf j b‖ with hg
  set M : ℝ := 1 + g b₀ with hM
  have hg0 : 0 ≤ g b₀ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hMpos : 0 < M := by rw [hM]; linarith
  have hgc : ContinuousOn g B := continuousOn_finsetSum _ fun j _ => (hhc j).norm
  set B' := B ∩ g ⁻¹' Set.Iio M with hB'
  have hB'o : IsOpen B' := hgc.isOpen_inter_preimage hBo isOpen_Iio
  have hb₀' : b₀ ∈ B' := ⟨hb₀, show g b₀ < M by rw [hM]; linarith⟩
  set r' : ℝ := min r (δ / M) with hr'def
  have hr' : 0 < r' := lt_min hr (div_pos hδ hMpos)
  have hwδ : ∀ b ∈ B', ∀ c ∈ Metric.ball (0 : Fin 3 → ℂ) r', ‖∑ j, c j • hf j b‖ < δ := by
    intro b hb c hc
    have hc' : ‖c‖ < δ / M := lt_of_lt_of_le (mem_ball_zero_iff.1 hc) (min_le_right _ _)
    calc ‖∑ j, c j • hf j b‖ ≤ ∑ j, ‖c j • hf j b‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖c‖ * ‖hf j b‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm c j) (norm_nonneg _)
      _ = ‖c‖ * g b := by rw [Finset.mul_sum]
      _ ≤ ‖c‖ * M := mul_le_mul_of_nonneg_left (le_of_lt hb.2) (norm_nonneg _)
      _ < δ / M * M := mul_lt_mul_of_pos_right hc' hMpos
      _ = δ := div_mul_cancel₀ δ hMpos.ne'
  -- the polynomial basis and the data over `K̄`
  obtain ⟨m, P, J, hG, hdetP⟩ := gsp_poly_basis (S45.galClosed_active (Circle.QD.quarterU_le_Hgen ED Δ) hΔ.2.2.2.1)
  have hΔne : Δ.Nonempty := by
    obtain ⟨s, hs⟩ := hΔ.1.1
    exact ⟨s, hs⟩
  obtain ⟨h1, h2, h3⟩ := Circle.QD.quarter_pos QM
  obtain ⟨SD⟩ := exists_specData (by omega) (by omega) (by omega) hΔne P hG
  -- the open sets of parameters
  set C₀ : Set (Fin 3 → ℂ) := Metric.ball 0 r' ∩ {c | ∀ i, c i ≠ 0} with hC₀
  have hC₀o : IsOpen C₀ := by
    refine Metric.isOpen_ball.inter ?_
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const
  have hopen : ∀ U ⊆ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, IsOpen U → IsOpen (Ψ '' U) := by
    intro U hU hUo
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    exact hΨo u (hU hu) U (hUo.mem_nhds hu)
  set U₁ := B' ×ˢ C₀ with hU₁
  have hU₁sub : U₁ ⊆ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r := fun u hu =>
    ⟨hu.1.1, Metric.ball_subset_ball (min_le_left _ _) hu.2.1⟩
  have hU₁o : IsOpen U₁ := hB'o.prod hC₀o
  have hU₁ne : U₁.Nonempty := by
    refine ⟨(b₀, fun _ => ((r' / 2 : ℝ) : ℂ)), hb₀', ?_, fun _ => ?_⟩
    · show (fun _ : Fin 3 => ((r' / 2 : ℝ) : ℂ)) ∈ Metric.ball 0 r'
      rw [mem_ball_zero_iff, pi_norm_const, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · exact Complex.ofReal_ne_zero.2 (by positivity)
  have hcZo : IsOpen {x : ZX m₁ m₂ m₃ → ℂ | eval x cZ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval cZ) continuous_const
  set U₀ := U₁ ∩ Ψ ⁻¹' {x | eval x cZ ≠ 0} with hU₀
  have hΨc₁ : ContinuousOn Ψ U₁ := hΨc.mono fun u hu => ⟨(hU₁sub hu).1, Set.mem_univ _⟩
  have hU₀o : IsOpen U₀ := hΨc₁.isOpen_inter_preimage hU₁o hcZo
  have hU₀ne : U₀.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply hcZ
    refine ZD.eq_zero_of_open' (hopen U₁ hU₁sub hU₁o) (hU₁ne.image Ψ) ?_
    rintro _ ⟨u, hu, rfl⟩
    by_contra h
    have : u ∈ U₀ := ⟨hu, h⟩
    rw [hne] at this; exact this
  have hUo : IsOpen (Ψ '' U₀) := hopen U₀ (fun u hu => hU₁sub hu.1) hU₀o
  obtain ⟨V, hVU, hVo, hVne, Fb, hFb⟩ := exists_branches (fval SD) hUo (hU₀ne.image Ψ)
  set W₀ := U₀ ∩ Ψ ⁻¹' V with hW₀
  have hW₀o : IsOpen W₀ := (hΨc₁.mono Set.inter_subset_left).isOpen_inter_preimage hU₀o hVo
  set BV := Prod.fst '' W₀ with hBV
  have hBVo : IsOpen BV := isOpenMap_fst _ hW₀o
  have hBVne : BV.Nonempty := by
    obtain ⟨x, hx⟩ := hVne
    obtain ⟨u, hu, rfl⟩ := hVU hx
    exact ⟨u.1, u, ⟨hu, hx⟩, rfl⟩
  have hBVsub : BV ⊆ B' := by rintro _ ⟨u, hu, rfl⟩; exact hu.1.1.1
  -- the directions lie in the span of `P` at the points of `V`
  have hspan : ∀ b ∈ BV, ∀ c, (b, c) ∈ W₀ → ∀ j,
      W j b ∈ Submodule.span ℂ (Set.range fun k => fun a => eval (Ψ (b, c)) (P k a)) := by
    intro b hb c hbc j
    have hbB : b ∈ B := (hBVsub hb).1
    obtain ⟨hO, hPt, hK⟩ := hBpt b hbB
    have hcC : c ∈ C₀ := hbc.1.1.2
    have hcZx : eval (Ψ (b, c)) cZ ≠ 0 := hbc.1.2
    have hxV : Ψ (b, c) ∈ V := hbc.2
    have hwK : ∑ i, c i • hf i b ∈ S3.G.Kker QM.T (tf b) (vf b) :=
      kker_sum _ _ _ _ c _ fun i => (hK i).1
    have hcp := chart_pt QM.T (tf b) (S3.G.y (tf b) (vf b)) (∑ i, c i • hf i b) (hf j b) hwK (hK j).1
    have hΨeq : Ψ (b, c) = ptZX (Complex.exp (tf b),
        zt QM.T (tf b) (S3.G.y (tf b) (vf b) + ∑ i, c i • hf i b)) := chartMap_eq _ _ _ _ _ _ _
    refine spec_point SD Fb (Ψ (b, c)) (fun Q hQ => hFb Q hQ _ hxV)
      (zt QM.T (tf b) (S3.G.y (tf b) (vf b))) (W j b) ?_ ?_ ?_
    · rw [hΨeq]; exact hcp.1
    · rw [hΨeq]; exact hcp.2
    · rw [hΨeq]
      refine hEig (tf b) (vf b) hO hPt _ hwK (hwδ b (hBVsub hb) c hcC.1) ?_ (by rw [← hΨeq]; exact hcZx)
      rw [nu_sum _ _ _ c _ fun i => (hK i).2]; exact hcC.2
  -- the Cramer condition for all `c`
  have hSG : ∀ b ∈ BV, ∀ j, ∀ c, SG P J (Ψ (b, c)) (W j b) := by
    intro b hb j
    obtain ⟨u, hu, hub⟩ := hb
    have hCbo : IsOpen {c | (b, c) ∈ W₀} := hW₀o.preimage (continuous_const.prodMk continuous_id)
    have hCbne : ({c | (b, c) ∈ W₀} : Set (Fin 3 → ℂ)).Nonempty := ⟨u.2, by rw [← hub]; exact hu⟩
    refine sg_all P J X W b (W j b) hCbo hCbne (fun c hc => sg_of_span P J _ ?_)
    have := hspan b ⟨u, hu, hub⟩ c hc j
    obtain ⟨κ, hκ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨κ, hκ.symm⟩
  refine ⟨p, BV, r', X, W, (of fun j k => P k (J j)).det, hBVo, hBVne, hr',
    hXc.mono fun b hb => (hBVsub hb).1, fun j => (hWc j).mono fun b hb => (hBVsub hb).1, ?_, ?_, hdetP, ?_⟩
  · intro b hb
    obtain ⟨-, ⟨g1, g2, g3, g4⟩, -⟩ := hBpt b (hBVsub hb).1
    exact ⟨(Complex.exp (tf b), zt QM.T (tf b) (S3.G.y (tf b) (vf b))), ⟨tf b, vf b, g1, g2, g3, g4, rfl⟩, rfl⟩
  · intro u hu O' hO'
    exact hΨo u ⟨(hBVsub hu.1).1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩ O' hO'
  · intro u hu hF j
    have hS := hSG u.1 hu.1 j u.2
    refine gpt_of_sg P J (fun k => ?_) _ hS ?_
    · rw [hG]; exact Submodule.subset_span ⟨k, rfl⟩
    · have := hF
      rw [RingHom.map_det] at this
      exact this

end TG

end S45

namespace QD

/-- **`QuarterChartGInput`** from the quarter forms of the two named inputs -/
theorem quarterChartG_of
    (hB : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T), S45.TG.QChartBase QM S3)
    (hE : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → S45.TG.QGraphEigenAll QM S3 ED Δ) :
    QuarterChartGInput :=
  fun QM S3 ED Δ hΔ => S45.TG.q_chartGData_of (hB QM S3) (hE QM S3 ED Δ hΔ) hΔ

end QD

end Circle
