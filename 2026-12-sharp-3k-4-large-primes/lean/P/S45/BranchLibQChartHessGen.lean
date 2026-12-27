import P.S45.BranchLibQBase
import P.S45.BranchLibQChartSecondId

/-!
# B3.7 `hessianIdentities`, corrected form: verbatim on sub-charts at generic base points

`hessianIdentities_generic`: there is a polynomial `c ≠ 0` such that for `c(x) ≠ 0` (and `projE' x` in the chart
ball) conclusion of `hessianIdentities` holds verbatim at every chart point of the sub-chart
`G.sub_Q (projE' x) δ`, for every `ρ`, `vs` satisfying hypotheses there. Extra inputs: claim (4) in the
form `bDs = bEs` (the source assumes `b_D ≤ b_E` in Lemma `w2-central`), and the library fact `HolFDeriv`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

theorem sub_mono {v₁ : Idx m₁ m₂ m₃ → ℂ} {δ δ' : ℝ} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}
    (h : (G.sub_Q v₁ δ).Pt t v) (hδ : δ ≤ δ') : (G.sub_Q v₁ δ').Pt t v :=
  ⟨h.1, lt_of_lt_of_le h.2.1 hδ, h.2.2.1, lt_of_lt_of_le h.2.2.2 hδ⟩

theorem sub_pt_nhds {v₁ : Idx m₁ m₂ m₃ → ℂ} {δ : ℝ} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (h : (G.sub_Q v₁ δ).Pt t v) :
    ∀ᶠ v' in 𝓝 v, v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → (G.sub_Q v₁ δ).Pt t v' := by
  have ho : IsOpen {v' : Idx m₁ m₂ m₃ → ℂ | ‖v' - v₁‖ < δ} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  filter_upwards [ho.mem_nhds h.2.2.2] with v' hv' hE
  exact ⟨h.1, h.2.1, hE, hv'⟩

theorem det3_basis : det3 (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) = 1 := by
  simp [det3, Pi.single_apply]

/-- at every point of a generic sub-chart: a good point, identity (2), and lifts with identity (1) -/
theorem generic_package (hHol : HolFDeriv) (hU : True) (hstrip : StripTheorem)
    (MM : TrioN m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G) (hsep : Sep G) (hb4 : bDs MM.T = bEs MM.T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub_Q (projE' x) δ).Pt t v →
        G.Pt t v ∧ ∃ Q : GoodPt G MM.T t v, Hess2 G MM.T t v Q.ρ₀ ∧
          ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ G.Kker MM.T t v) ∧
            (∀ j, G.nu t v (vs j) = Pi.single j 1) ∧ Ident1 G MM.T t v Q.ρ₀ vs := by
  have hn := nonempty3_of_MM MM
  obtain ⟨c₂, hc₂, H⟩ := secondForms_identity_generic hU hstrip MM Rsp G hG hsep hb4
  obtain ⟨J, c₁, hJ, hcard, hc₁, hcA⟩ := generic_block MM.T hn
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun x hx hxρ => ?_⟩
  rw [MvPolynomial.eval_mul] at hx
  obtain ⟨δ₂, hδ₂, -, hlift⟩ := H x (right_ne_zero_of_mul hx) hxρ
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

set_option maxHeartbeats 1600000 in
/-- **B3.7 `hessianIdentities`, corrected**: conclusion verbatim at every chart point of a sub-chart at
a generic base point (extra inputs: claim (4) as `bDs = bEs`, the library fact `HolFDeriv`) -/
theorem hessianIdentities_generic (hHol : HolFDeriv) (hU : True) (hstrip : StripTheorem)
    (MM : TrioN m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hb4 : bDs MM.T = bEs MM.T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub_Q (projE' x) δ).Pt t v → G.Pt t v) ∧
      ∀ (ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ), (G.sub_Q (projE' x) δ).Pt t v →
      (∀ p, ∀ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ l ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v,
        tau3 MM.T t p h l = ρ t v * FocalChart.det3 ((G.sub_Q (projE' x) δ).nu t v p)
          ((G.sub_Q (projE' x) δ).nu t v h) ((G.sub_Q (projE' x) δ).nu t v l)) →
      ∀ (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ), (∀ j, vs j ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v) →
      (∀ j, (G.sub_Q (projE' x) δ).nu t v (vs j) = Pi.single j 1) →
      (∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
        (∀ j, (G.sub_Q (projE' x) δ).Represents MM.T t v (ρ t v) (vs j) (A j)) →
        ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
          (G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) (A j p) (A k q) =
            -(G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) (A k p) (A j q)) →
      let Θ : (Idx m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ :=
        fun z p i => (G.sub_Q (projE' x) δ).Theta t v (ρ t v) i z p
      -- (2)
      (∀ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ l ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ Ah Al,
        (G.sub_Q (projE' x) δ).Represents MM.T t v (ρ t v) h Ah → (G.sub_Q (projE' x) δ).Represents MM.T t v (ρ t v) l Al →
        ∀ z ∈ (G.sub_Q (projE' x) δ).Ttan t v, ∀ p ∈ (G.sub_Q (projE' x) δ).Ttan t v,
          (G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) (Ah (Al z) - Al (Ah z)) p =
            FocalChart.det3 ((G.sub_Q (projE' x) δ).nu t v h) ((G.sub_Q (projE' x) δ).nu t v l) (Θ z p)) ∧
      -- (3)
      ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
        (∀ j, (G.sub_Q (projE' x) δ).Represents MM.T t v (ρ t v) (vs j) (A j)) →
        ∀ i j k : Fin 3, j = i + 1 → k = i + 2 →
          let Bi := A j ∘ₗ A k - A k ∘ₗ A j
          (∀ p, Θ (fun a => if listOf a = i then vs j a else 0) p i = 0) ∧
          (∀ p, Θ (fun a => if listOf a = i then vs k a else 0) p i = 0) ∧
          (∀ z p, (G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) ((A j ∘ₗ Bi - Bi ∘ₗ A j) z) p = 0) ∧
          (∀ z p, (G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) ((A k ∘ₗ Bi - Bi ∘ₗ A k) z) p = 0) ∧
          ∃ n : ℕ, ∀ z, (Bi ^ n) z ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v := by
  have hn := nonempty3_of_MM MM
  obtain ⟨c, hc, Hp⟩ := generic_package hHol hU hstrip MM Rsp G hG hsep hb4
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, Hδ⟩ := Hp x hx hxρ
  refine ⟨δ, hδ, fun t v hpt => (Hδ t v hpt).1, fun ρ t v hpt hρ vs hvs hνvs h1 => ?_⟩
  obtain ⟨hpt', Q, H2, -, -, -, -⟩ := Hδ t v hpt
  have hρeq : ρ t v = Q.ρ₀ := Q.rho_eq hρ
  -- the first identity at nearby points, for `NBKill`
  have NB : ∀ i, NBKill G MM.T t v i := fun i => by
    filter_upwards [sub_pt_nhds hpt] with v' hv' hE g hg hgi p
    obtain ⟨hpt'', Q', H2', vs', hvs', hνvs', h1'⟩ := Hδ t v' (hv' hE)
    have := Q'.theta_kill hn hG hsep hpt'' H2' hvs' hνvs' h1' i hg hgi p
    rw [FocalChart.Theta] at this
    exact (mul_eq_zero.1 this).resolve_left Q'.hρ0
  show Hess2 G MM.T t v (ρ t v) ∧ _
  rw [hρeq] at h1 ⊢
  refine ⟨H2, fun A hA i j k hj hk => ?_⟩
  have h1' : Ident1 G MM.T t v Q.ρ₀ vs := h1
  obtain ⟨F1, F2⟩ := Q.first_identity hn hG hsep hpt' H2 hvs hνvs h1' A hA i j k hj hk
  obtain ⟨hij, hik, -⟩ := GoodPt.tri_ne hj hk
  subst hj hk
  have S1 := Q.second_identity hHol hn hG hsep hpt' H2 hvs hνvs A hA i hij.symm (NB i)
  have S2 := Q.second_identity hHol hn hG hsep hpt' H2 hvs hνvs A hA i hik.symm (NB i)
  refine ⟨F1, F2, S1, S2, ?_⟩
  have hXK := fun k hk => Q.rep_K (hvs (i + 1)) (hA (i + 1)) (k := k) hk
  have hYK := fun k hk => Q.rep_K (hvs (i + 2)) (hA (i + 2)) (k := k) hk
  obtain ⟨n, hn'⟩ := commutator_nilpotent_mod (LinearMap.ker (MM.T.Lt t (G.y t v)).mulVecLin) (A (i + 1)) (A (i + 2))
    (fun k hk => hXK k hk) (fun k hk => hYK k hk) (fun z => (Q.rad _).1 (S1 z)) (fun z => (Q.rad _).1 (S2 z))
  exact ⟨n, fun z => hn' z⟩

end S3Q
