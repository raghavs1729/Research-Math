import P.S45.ChartOne

/-!
# S45/GenPointCurves — chart curves over a dense set of base points (for B6)

`chartCurves_dense`: the construction of `chartCurves_of_branchG_phi` (`ChartOne.lean`; same proof, `c := 1`, the
radius cut by `η`, the limit clauses dropped), restated for EVERY generic base point `x` and every `η > 0`: a chart
curve over some `v ∈ E` with `‖v − projE' x‖ < η`. The statement of `chartCurves_of_branchG_phi` exposes one curve
per polynomial only; the density of the base points `v` is what the identity theorem needs.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

set_option maxHeartbeats 1000000 in
theorem chartCurves_dense {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : HolFDeriv) (hU : UnitaryRankBound)
    (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {k : ℕ} (f : Fin k → 𝕂) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f)
    (hΦG : OnGenSub G Φ) (hB : ChartCurveBranchG Φ MM.T G f b hb) :
    ∃ c₀ : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c₀ ≠ 0 ∧ ∀ x, ‖projE' x - G.v₀‖ < G.ρ →
      MvPolynomial.eval x c₀ ≠ 0 → ∀ η : ℝ, 0 < η →
      ∃ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ)
        (H : CurveHom f (chartCurve MM.T G v kc) ε), 0 < ε ∧
        v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ ‖v - projE' x‖ < η ∧
        (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) ε, Φ (s : ℂ) v) ∧
        (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker MM.T s v, shiftV MM.T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b j a, hb j a⟩)) := by
  classical
  have hn := nonempty3_of_MM MM
  have hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ := ⟨hn.h₁, hn.h₂, hn.h₃⟩
  obtain ⟨cN, hcN, HN⟩ := normalMaps_generic hHol hU hstrip MM Rsp G hG hsep
  obtain ⟨cC, hcC, HC⟩ := chartCont_generic MM Rsp G hG
  obtain ⟨c₁, hc₁, HB⟩ := hB
  obtain ⟨cΦ, hcΦ, HΦ⟩ := hΦG
  refine ⟨cN * cC * cΦ, mul_ne_zero (mul_ne_zero hcN hcC) hcΦ, fun x hxO hxc η hη => ?_⟩
  let c : MvPolynomial (Idx m₁ m₂ m₃) ℂ := 1
  have hc : c ≠ 0 := one_ne_zero
  rw [map_mul, map_mul] at hxc
  obtain ⟨δN, hδN, hPtN, ρf, hρd, hρ1, hpts⟩ := HN x (left_ne_zero_of_mul (left_ne_zero_of_mul hxc)) hxO
  obtain ⟨δC0, w, ⟨hδC0, hwd0, hwK0, hws0⟩, hPtC0⟩ := HC x (right_ne_zero_of_mul (left_ne_zero_of_mul hxc)) hxO
  obtain ⟨δΦ, hδΦ, hΦ⟩ := HΦ x (right_ne_zero_of_mul hxc) hxO
  set δC := min δC0 δΦ with hδCdef
  have hδC : 0 < δC := lt_min hδC0 hδΦ
  have hwd : ∀ l, DifferentiableOn ℂ (fun z => w z l) (Metric.ball 0 δC ×ˢ Metric.ball (projE' x) δC) :=
    fun l => (hwd0 l).mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (Metric.ball_subset_ball (min_le_left _ _)))
  have hwK : ∀ t v, (G.sub (projE' x) δC).Pt t v → ∀ l, w (t, v) l ∈ G.Kker MM.T t v :=
    fun t v h => hwK0 t v (sub_pt_mono (min_le_left _ _) h)
  have hws : ∀ v, ‖v - projE' x‖ < δC → ∀ l, lsums (w (0, v) l) = Pi.single l 1 :=
    fun v h => hws0 v (lt_of_lt_of_le h (min_le_left _ _))
  have hPtC : ∀ t v, (G.sub (projE' x) δC).Pt t v → G.Pt t v :=
    fun t v h => hPtC0 t v (sub_pt_mono (min_le_left _ _) h)
  have hΦδ : ∀ t v, (G.sub (projE' x) δC).Pt t v → Φ t v :=
    fun t v h => hΦ t v (sub_pt_mono (min_le_right _ _) h)
  set v₁ := projE' x
  have hv₁E : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  set δ := min (min δN δC) η
  have hδ : 0 < δ := lt_min (lt_min hδN hδC) hη
  -- the lifts at `t = 0`
  set W : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun l v => w ((0 : ℂ), v) l
  have hWd : ∀ l, DifferentiableOn ℂ (W l) (Metric.ball v₁ δC) := fun l => by
    have hm : Set.MapsTo (fun v : Idx m₁ m₂ m₃ → ℂ => ((0 : ℂ), v)) (Metric.ball v₁ δC)
        (Metric.ball 0 δC ×ˢ Metric.ball v₁ δC) := fun v hv => ⟨by simpa using hδC, hv⟩
    exact (hwd l).comp ((differentiableOn_const _).prodMk differentiableOn_id) hm
  have hWs : ∀ l, lsums (W l v₁) = Pi.single l 1 := fun l => hws v₁ (by simpa using hδC) l
  -- the end point
  set ctot := c * c₁ * uPoly m₁ m₂ m₃
  have hctot : ctot ≠ 0 := mul_ne_zero (mul_ne_zero hc hc₁) (uPoly_ne hn)
  obtain ⟨v, hvE, hvδ, a, hva⟩ := exists_endpoint hHol hn hv₁E hδC W hWd hWs hctot hδ
  set x₀ := v + ∑ l, a l • W l v
  rw [map_mul, map_mul] at hva
  have hx₀c : MvPolynomial.eval x₀ c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hva)
  have hx₀c₁ : MvPolynomial.eval x₀ c₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hva)
  have hx₀U : ∏ i, listSum i x₀ ≠ 0 := by rw [← eval_uPoly]; exact right_ne_zero_of_mul hva
  -- the curve
  set kc : ℝ → Idx m₁ m₂ m₃ → ℂ := fun s => ∑ l, a l • w ((s : ℂ), v) l
  have hvδN : ‖v - v₁‖ < δN := lt_of_lt_of_le hvδ (le_trans (min_le_left _ _) (min_le_left _ _))
  have hvδC : ‖v - v₁‖ < δC := lt_of_lt_of_le hvδ (le_trans (min_le_left _ _) (min_le_right _ _))
  have hmemW : ∀ s : ℝ, 0 ≤ s → s < δ → ((s : ℂ), v) ∈ Metric.ball (0 : ℂ) δC ×ˢ Metric.ball v₁ δC :=
    fun s hs0 hsδ => ⟨by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact lt_of_lt_of_le hsδ (le_trans (min_le_left _ _) (min_le_right _ _)), by rw [Metric.mem_ball, dist_eq_norm]; exact hvδC⟩
  have hkc : ContinuousOn kc (Set.Ico 0 δ) := by
    intro s hs
    have hcw : ∀ l, ContinuousWithinAt (fun s : ℝ => w ((s : ℂ), v) l) (Set.Ico 0 δ) s := fun l => by
      have h1 : ContinuousAt (fun z => w z l) ((s : ℂ), v) :=
        ((hwd l _ (hmemW s hs.1 hs.2)).differentiableAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds (hmemW s hs.1 hs.2))).continuousAt
      exact (ContinuousAt.comp (g := fun z => w z l) (f := fun s : ℝ => ((s : ℂ), v)) h1
        (Complex.continuous_ofReal.prodMk continuous_const).continuousAt).continuousWithinAt
    exact tendsto_finsetSum _ fun l _ => (hcw l).const_smul (a l)
  have hsubPt : ∀ s ∈ Set.Ioo (0 : ℝ) δ, (G.sub v₁ δ).Pt (s : ℂ) v := fun s hs =>
    ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.1,
      by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2, hvE, hvδ⟩
  have hcurve : ∀ s ∈ Set.Ioo (0 : ℝ) δ, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v := by
    intro s hs
    have hpC := sub_pt_mono (le_trans (min_le_left _ _) (min_le_right δN δC)) (hsubPt s hs)
    refine ⟨hPtC _ _ hpC, ?_⟩
    have hK := fun l => hwK _ _ hpC l
    show Matrix.mulVec (MM.T.Lt s (G.y s v)) (kc s) = 0
    simp only [kc, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show Matrix.mulVec (MM.T.Lt s (G.y s v)) (w ((s : ℂ), v) l) = 0 from hK l, smul_zero]
  have hkc0 : v + kc 0 = x₀ := by simp [kc, x₀, W]
  obtain ⟨ε, ⟨hε0, hεδ⟩, H, hspan⟩ := HB v kc δ hδ hkc hcurve
    (fun s hs => hΦδ _ _ (sub_pt_mono (le_trans (min_le_left _ _) (min_le_right δN δC)) (hsubPt s hs)))
    (by rw [hkc0]; exact hx₀c₁)
  exact ⟨v, kc, ε, H, hε0, hvE, lt_of_lt_of_le hvδ (min_le_right _ _),
    fun s hs => hcurve s ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩,
    fun s hs => hΦδ _ _ (sub_pt_mono (le_trans (min_le_left _ _) (min_le_right δN δC))
      (hsubPt s ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩)), hspan⟩

end S45

end Circle
