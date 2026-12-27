import P.S45.BranchLibQBase
import P.S45.BranchLibQTanChart

/-!
# B3.9(b): the generic package with a polynomial depending only on the trio

`secondForms_generic_T`, `generic_package_T`: as `secondForms_identity_generic` and `generic_package`, with the
polynomial `c` chosen before the chart (the proofs only use `generic_block` and `exists_bE_minor`, which depend on
`T` alone). Needed because the chart of the tangency proof (`FocalChart.star_Q`) is built at a generic base point.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

set_option maxHeartbeats 1000000 in
theorem secondForms_generic_T (hU : True) (hstrip : StripTheorem)
    (MM : TrioN m₁ m₂ m₃) (hb4 : bDs MM.T = bEs MM.T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart MM.T Rsp G → Sep G → ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub_Q (projE' x) δ).Pt t v → G.Pt t v) ∧
      ∀ (ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ), (G.sub_Q (projE' x) δ).Pt t v →
      (∀ p, ∀ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ l ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v,
        tau3 MM.T t p h l = ρ t v * FocalChart.det3 ((G.sub_Q (projE' x) δ).nu t v p)
          ((G.sub_Q (projE' x) δ).nu t v h) ((G.sub_Q (projE' x) δ).nu t v l)) →
      ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v) ∧
        (∀ j, (G.sub_Q (projE' x) δ).nu t v (vs j) = Pi.single j 1) ∧
        ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
          (∀ j, (G.sub_Q (projE' x) δ).Represents MM.T t v (ρ t v) (vs j) (A j)) →
          ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
            (G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) (A j p) (A k q) =
              -(G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) (A k p) (A j q) := by
  have hn := nonempty3_of_MM MM
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := generic_block MM.T hn
  obtain ⟨f, hf, hfA⟩ := exists_bE_minor hn MM.T hJ hcard hc₁ hc₁A
  refine ⟨c₁ * f, mul_ne_zero hc₁ hf, fun Rsp G hG hsep x hx hxρ => ?_⟩
  rw [MvPolynomial.eval_mul] at hx
  have hA₁ := hc₁A x (left_ne_zero_of_mul hx)
  obtain ⟨N, l, P, Q, coef, r, c, hP, hQ, hmin⟩ := hfA x (right_ne_zero_of_mul hx)
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), projE' x)
  have hz₀ : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hxρ⟩
  have hboxev : ∀ᶠ z in 𝓝 z₀, z ∈ box G := (isOpen_box G).mem_nhds hz₀
  have hpev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (pu G) z := hboxev.mono fun z hz => differentiableAt_pu hG hz
  have hrev : ∀ᶠ z in 𝓝 z₀, z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (MM.T.Lt z.1 (z.2 + z.1 • eOf (pu G z))).rank = twoK MM.T :=
    hboxev.mono fun z hz ht hv => pt_rank hG (pt_of_box G hz ht hv)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((local_nondeg hn hG hJ hcard hxρ hA₁).and
    (local_gram MM.T hn hJ hcard hA₁ l P Q coef r c hP hQ hmin hpev hrev))
  refine ⟨δ, hδ, fun t v hpt => ((hball (FocalChart.sub_dist_Q hpt)).1 (norm_pos_iff.1 hpt.1) hpt.2.2.1).1,
    fun ρ t v hpt hρ => ?_⟩
  have hz := hball (FocalChart.sub_dist_Q hpt)
  obtain ⟨hpt', -, hUK, hvol, -⟩ := hz.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
  have hnd : NondegPt MM.T G t v :=
    ⟨uz MM.T hn J (pu G) (t, v), fun l => (mem_Kker_iff _ _ _ _ _).2 (hUK l), by rw [tau3_eq_tri]; exact hvol⟩
  obtain ⟨Qg⟩ := exists_goodPt hn hG hsep hpt' hnd
  obtain ⟨D', g, g', ρ₁, ρ₁', hg, hg', hρ₁, hρ₁', hdet⟩ := hz.2 (norm_pos_iff.1 hpt.1) hpt.2.2.1
  have hbE := begood_of_gram hn hG hsep hpt' Qg D' l P Q (fun a => (hP a).2) (fun a => (hQ a).2) coef g g' ρ₁ ρ₁'
    hg hg' hρ₁ hρ₁' hdet
  have hρeq : ρ t v = Qg.ρ₀ := Qg.rho_eq hρ
  rw [← hρeq] at hbE
  exact secondForms_identity_good hU hstrip MM Rsp G hG hsep hb4 ρ t v hpt' hρ hnd hbE

/-- the generic package, with the polynomial chosen before the chart -/
theorem generic_package_T (hHol : HolFDeriv) (hU : True) (hstrip : StripTheorem)
    (MM : TrioN m₁ m₂ m₃) (hb4 : bDs MM.T = bEs MM.T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart MM.T Rsp G → Sep G → ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub_Q (projE' x) δ).Pt t v →
        G.Pt t v ∧ ∃ Q : GoodPt G MM.T t v, Hess2 G MM.T t v Q.ρ₀ ∧
          ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ G.Kker MM.T t v) ∧
            (∀ j, G.nu t v (vs j) = Pi.single j 1) ∧ Ident1 G MM.T t v Q.ρ₀ vs := by
  have hn := nonempty3_of_MM MM
  obtain ⟨c₂, hc₂, H⟩ := secondForms_generic_T hU hstrip MM hb4
  obtain ⟨J, c₁, hJ, hcard, hc₁, hcA⟩ := generic_block MM.T hn
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun Rsp G hG hsep x hx hxρ => ?_⟩
  rw [MvPolynomial.eval_mul] at hx
  obtain ⟨δ₂, hδ₂, -, hlift⟩ := H Rsp G hG hsep x (right_ne_zero_of_mul hx) hxρ
  obtain ⟨δ₁, hδ₁, hPt₁, ρf, hρd, -, hρpt⟩ :=
    normalMaps_sub hHol hU hstrip MM Rsp G hG hsep hn hJ hcard (projE' x) hxρ (hcA x (left_ne_zero_of_mul hx))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t v hpt => ?_⟩
  have hpt1 := sub_mono hpt (min_le_left δ₁ δ₂)
  have hpt2 := sub_mono hpt (min_le_right δ₁ δ₂)
  have hpt' := hPt₁ t v hpt1
  obtain ⟨hρ0, hi, hrel, -⟩ := hρpt t v hpt1
  obtain ⟨u0, hu0, hν0⟩ := hi (Pi.single 0 1)
  obtain ⟨u1, hu1, hν1⟩ := hi (Pi.single 1 1)
  obtain ⟨u2, hu2, hν2⟩ := hi (Pi.single 2 1)
  have hnd : NondegPt MM.T G t v := by
    refine ⟨![u0, u1, u2], fun l => by fin_cases l <;> assumption, ?_⟩
    have := hrel u0 u1 hu1 u2 hu2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [this]
    show ρf t v * FocalChart.det3 (G.nu t v u0) (G.nu t v u1) (G.nu t v u2) ≠ 0
    rw [show G.nu t v u0 = Pi.single 0 1 from hν0, show G.nu t v u1 = Pi.single 1 1 from hν1,
      show G.nu t v u2 = Pi.single 2 1 from hν2, det3_eq, det3_basis, mul_one]; exact hρ0
  obtain ⟨Q⟩ := exists_goodPt hn hG hsep hpt' hnd
  have hρeq : ρf t v = Q.ρ₀ := Q.rho_eq hrel
  have hρd' : DifferentiableAt ℂ (fun v' => ρf t v') v := by
    have hmem : (t, v) ∈ Metric.ball (0 : ℂ) (G.sub_Q (projE' x) δ₁).ε ×ˢ
        Metric.ball (G.sub_Q (projE' x) δ₁).v₀ (G.sub_Q (projE' x) δ₁).ρ :=
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hpt1.2.1, by rw [Metric.mem_ball, dist_eq_norm]; exact hpt1.2.2.2⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) (G.sub_Q (projE' x) δ₁).ε ×ˢ
        Metric.ball (G.sub_Q (projE' x) δ₁).v₀ (G.sub_Q (projE' x) δ₁).ρ) := Metric.isOpen_ball.prod Metric.isOpen_ball
    have h1 := (hρd (t, v) hmem).differentiableAt (hopen.mem_nhds hmem)
    exact h1.comp v ((differentiableAt_const t).prodMk differentiableAt_id)
  have hρloc : ∀ᶠ v' in 𝓝 v, v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      DetRel G MM.T t v' (ρf t v') := by
    filter_upwards [sub_pt_nhds hpt1] with v' hv' hE
    exact (hρpt t v' (hv' hE)).2.2.1
  have H2 := Q.hess2_planner hHol hn hG hsep hpt' hrel (fun v' => ρf t v') hρd' rfl hρloc
  rw [hρeq] at H2
  obtain ⟨vs, hvs, hνvs, h1⟩ := hlift (fun _ _ => Q.ρ₀) t v hpt2 Q.rel
  exact ⟨hpt', Q, H2, vs, hvs, hνvs, h1⟩

end S3Q
