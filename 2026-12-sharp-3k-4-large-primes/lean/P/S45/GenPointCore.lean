import P.S45.GraphChartY1
import P.S45.GenPointCurves

/-!
# S45/GenPointCore — the chart half of B6 (CORE)

`core_vanish`: there is a finite family `u_j ∈ K_{s₀}` with `ν_i(u_j) = 0` such that a polynomial `F` in `z` and the
variables of list `i` which vanishes at `(z, Σ_j c_j u_j)` for ALL constant coefficients `c ∈ ℂ^r` vanishes at every
point of the graph of the chart. (At each point of a chart curve one constant combination specialises to the true
graph point `e^{sb} y(s, v)` — `core_point` + the span clause; then the one-variable identity theorem in `t` and
the density of the base points, `chartCurves_dense`.)
Source: w2-a7.tex `prop:w2-sep` (a) l.757–760 ("the graph points `y_i` with `n` fixed lie in `L_i ∩ ker n_i` …").
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the specialised conormal kills the graph point (inside `y1_point`'s proof) -/
theorem core_point {G : FocalChart m₁ m₂ m₃} {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ}
    {f : Fin k → Kbar m₁ m₂ m₃} (φ : specAlg f →ₐ[ℂ] ℂ) {t : ℂ} {v kv : Idx m₁ m₂ m₃ → ℂ}
    (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = Option.elim o (Complex.exp t) (shiftV T t (G.y t v + kv)))
    (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 T (ED.lam s₀))
    {ρc : ℂ} (hF : PtFacts G T t v ρc)
    (hspan : ∀ h ∈ G.Kker T t v, shiftV T t h ∈ Submodule.span ℂ (Set.range fun j => pvV φ (b j) (hb j)))
    (i : Fin 3) : nvecCL (nuV N φ hν) (shiftL T t (G.y t v)) i = 0 := by
  classical
  set σ := shiftL T t
  set Kc : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.ker (T.Lt t (G.y t v)).mulVecLin
  have hKc : ∀ h, h ∈ Kc ↔ h ∈ G.Kker T t v := fun h => Iff.rfl
  set μ' := nvecCL (nuV N φ hν)
  set μ := μ' ∘ₗ σ
  set νc := nuL G t v
  set Bsp := Submodule.span ℂ (Set.range fun j => pvV φ (b j) (hb j))
  have hyK : G.y t v ∈ Kc := (hKc _).2 hF.yH.1
  have hy0 : G.nu t v (G.y t v) = 0 := hF.yH.2
  -- the normal form on the span
  have hpn : ∀ h ∈ Bsp, ∀ l ∈ Bsp, ∀ q,
      tauPt T (Complex.exp t) h l q = pv φ N.ρ hρ * trip (μ' h) (μ' l) (μ' q) :=
    fun h hh l hl q => pt_normal_of_hom N φ hφ hρ hν hzi b hb hbK hh hl q
  have hσB : ∀ h ∈ Kc, σ h ∈ Bsp := fun h hh => hspan h ((hKc h).1 hh)
  have hμ : ∀ i q, (∀ a, listOf a = i → q a = 0) → μ q i = 0 := by
    intro i q hq
    show nvecC (nuV N φ hν) (σ q) i = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : listOf a = i
    · have : σ q a = 0 := by simp [σ, shiftL_apply, shiftV, hq a ha]
      rw [this, mul_zero]
    · have : nuV N φ hν i a = 0 := by
        show pv φ (N.ν i a) (hν i a) = 0
        rw [pv_congr φ (N.list i a ha) _ (zero_mem _), pv_zero]
      rw [this, zero_mul]
  have hid : ∀ h ∈ Kc, ∀ l ∈ Kc, ∀ q,
      pv φ N.ρ hρ * trip (μ h) (μ l) (μ q) = ρc * trip (νc h) (νc l) (νc q) := by
    intro h hh l hl q
    exact (hpn _ (hσB h hh) _ (hσB l hl) (σ q)).symm.trans
      (tau_chart hF.det ((hKc h).1 hh) ((hKc l).1 hl) q)
  obtain ⟨d, hd, hprop⟩ := nu_prop_c1 listOf μ νc Kc hF.hρ hμ (fun i q hq => nu_support i q hq)
    (fun j => by
      obtain ⟨h, hh, hνh⟩ := hF.onto (Pi.single j 1)
      exact ⟨h, (hKc h).2 hh, hνh⟩) hid
  have := hprop (G.y t v) i
  rw [show νc (G.y t v) i = 0 from congrFun hy0 i, mul_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (hd i)

/-- polynomial evaluation at holomorphic coordinates is holomorphic -/
theorem differentiableOn_eval_poly {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (g : E → σ → ℂ) (hg : ∀ o, DifferentiableOn ℂ (fun z => g z o) U) (F : MvPolynomial σ ℂ) :
    DifferentiableOn ℂ (fun z => MvPolynomial.eval (g z) F) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p o hp => simp only [map_mul, eval_X]; exact hp.mul (hg o)

/-- the graph value of a polynomial is holomorphic on the chart box -/
theorem differentiableOn_graphEval {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      evalZX (Complex.exp tv.1, shiftV T tv.1 (G.y tv.1 tv.2)) F)
      (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ) := by
  have hp : ∀ l, DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 l)
      (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ) := fun l => (differentiableOn_pi.1 hG.2.2.2.1) l
  unfold evalZX
  refine differentiableOn_eval_poly _ (fun o => ?_) F
  rcases o with _ | a
  · exact (Complex.differentiable_exp.comp differentiable_fst).differentiableOn
  · have e : (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
        Option.elim (some a) (Complex.exp tv.1) (shiftV T tv.1 (G.y tv.1 tv.2))) =
        fun tv => Complex.exp (tv.1 * (T.startOf a : ℂ)) *
          (tv.2 a + tv.1 * ∑ l, G.p tv.1 tv.2 l * eVec l a) := by
      funext tv
      simp [shiftV, FocalChart.y, Finset.sum_apply]
    rw [e]
    have h1 : DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => tv.2 a)
        (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ) :=
      ((differentiable_apply a).comp differentiable_snd).differentiableOn
    have h2 : DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ∑ l, G.p tv.1 tv.2 l * eVec l a)
        (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ) :=
      DifferentiableOn.fun_sum fun l _ => (hp l).mul_const _
    exact ((Complex.differentiable_exp.comp (differentiable_fst.mul_const _)).differentiableOn).mul
      (h1.add (differentiable_fst.differentiableOn.mul h2))

/-- one-variable identity theorem: zero on a real interval `(0, ε)` inside a disc -/
theorem eq_zero_of_real_interval {g : ℂ → ℂ} {R ε : ℝ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hε : 0 < ε) (hεR : ε ≤ R) (h0 : ∀ s ∈ Set.Ioo (0 : ℝ) ε, g (s : ℂ) = 0) :
    ∀ t ∈ Metric.ball (0 : ℂ) R, g t = 0 := by
  have han : AnalyticOnNhd ℂ g (Metric.ball 0 R) := hg.analyticOnNhd Metric.isOpen_ball
  have hz₀ : ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have hcl : ((ε / 2 : ℝ) : ℂ) ∈ closure ({z | g z = 0} \ {((ε / 2 : ℝ) : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro η hη
    refine ⟨((ε / 2 + min (η / 2) (ε / 4) : ℝ) : ℂ), ⟨h0 _ ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have := lt_min (half_pos hη) (by linarith : (0 : ℝ) < ε / 4); linarith
    · have := min_le_right (η / 2) (ε / 4); linarith
    · intro h
      have h2 : (ε / 2 + min (η / 2) (ε / 4) : ℝ) = ε / 2 := Complex.ofReal_injective h
      have := lt_min (half_pos hη) (by linarith : (0 : ℝ) < ε / 4); linarith
    · rw [dist_comm, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 := lt_min (half_pos hη) (by linarith : (0 : ℝ) < ε / 4)
      have h2 := min_le_left (η / 2) (ε / 4)
      rw [show ε / 2 + min (η / 2) (ε / 4) - ε / 2 = min (η / 2) (ε / 4) by ring, abs_of_pos h1]
      linarith
  intro t ht
  exact han.eqOn_zero_of_preconnected_of_mem_closure (convex_ball _ _).isPreconnected hz₀ hcl ht

/-- identity theorem and density, for an abstract holomorphic `Ψ` on the chart box -/
theorem vanish_of_dense_abs {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (Ψ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ)
    (hΨd : DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => Ψ tv.1 tv.2)
      (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ))
    {c₀ : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc₀ : c₀ ≠ 0)
    (hcur : ∀ x, ‖projE' x - G.v₀‖ < G.ρ → MvPolynomial.eval x c₀ ≠ 0 → ∀ η : ℝ, 0 < η →
      ∃ (v : Idx m₁ m₂ m₃ → ℂ) (ε : ℝ), 0 < ε ∧ ‖v - projE' x‖ < η ∧ ‖v - G.v₀‖ < G.ρ ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) ε, ‖(s : ℂ)‖ < G.ε) ∧ ∀ s ∈ Set.Ioo (0 : ℝ) ε, Ψ (s : ℂ) v = 0) :
    ∀ t v, G.Pt t v → Ψ t v = 0 := by
  have hvan : ∀ (v : Idx m₁ m₂ m₃ → ℂ) (ε : ℝ), 0 < ε → ‖v - G.v₀‖ < G.ρ →
      (∀ s ∈ Set.Ioo (0 : ℝ) ε, Ψ (s : ℂ) v = 0) → ∀ t ∈ Metric.ball (0 : ℂ) G.ε, Ψ t v = 0 := by
    intro v ε hε hv h0
    have hd : DifferentiableOn ℂ (fun t => Ψ t v) (Metric.ball 0 G.ε) :=
      hΨd.comp ((differentiable_id.prodMk (differentiable_const v)).differentiableOn)
        (fun t ht => ⟨ht, by rw [Metric.mem_ball, dist_eq_norm]; exact hv⟩)
    exact eq_zero_of_real_interval hd (lt_min hε hG.2.1) (min_le_right _ _)
      (fun s hs => h0 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
  intro t w hpt
  obtain ⟨ht0, htε, hwE, hwρ⟩ := hpt
  have htb : t ∈ Metric.ball (0 : ℂ) G.ε := by rw [Metric.mem_ball, dist_zero_right]; exact htε
  by_contra hne
  have hcw : ContinuousAt (fun w' => Ψ t w') w := by
    have hc : ContinuousOn (fun w' => Ψ t w') (Metric.ball G.v₀ G.ρ) :=
      hΨd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun w' hw' => ⟨htb, hw'⟩)
    exact hc.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_eq_norm]; exact hwρ))
  have hev := hcw.eventually_ne hne
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 hev
  have hpw : projE' w = w := projE'_of_mem hwE
  have hO : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ ∧ ‖projE' x - w‖ < η / 2} :=
    (isOpen_lt ((continuous_projE'.sub continuous_const).norm) continuous_const).inter
      (isOpen_lt ((continuous_projE'.sub continuous_const).norm) continuous_const)
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (dense_eval_ne_zero hc₀).inter_open_nonempty _ hO
    ⟨w, by rw [Set.mem_setOf_eq, hpw]; exact ⟨hwρ, by simpa using half_pos hη⟩⟩
  obtain ⟨v, ε, hε, hvη, hvρ, -, h0⟩ := hcur x hx1 hx3 (η / 2) (half_pos hη)
  have hdist : dist v w < η := by
    rw [dist_eq_norm]
    calc ‖v - w‖ = ‖(v - projE' x) + (projE' x - w)‖ := by congr 1; abel
      _ ≤ ‖v - projE' x‖ + ‖projE' x - w‖ := norm_add_le _ _
      _ < η := by linarith
  exact hηb hdist (hvan v ε hε hvρ h0 t htb)

/-- identity theorem and density: vanishing along chart curves over a dense set of base points gives vanishing
at every graph point -/
theorem graph_vanish_of_dense {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    {c₀ : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc₀ : c₀ ≠ 0)
    (hcur : ∀ x, ‖projE' x - G.v₀‖ < G.ρ → MvPolynomial.eval x c₀ ≠ 0 → ∀ η : ℝ, 0 < η →
      ∃ (v : Idx m₁ m₂ m₃ → ℂ) (ε : ℝ), 0 < ε ∧ ‖v - projE' x‖ < η ∧ ‖v - G.v₀‖ < G.ρ ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) ε, ‖(s : ℂ)‖ < G.ε) ∧
        ∀ s ∈ Set.Ioo (0 : ℝ) ε, evalZX (Complex.exp (s : ℂ), shiftV T (s : ℂ) (G.y (s : ℂ) v)) F = 0) :
    ∀ t v, G.Pt t v → evalZX (Complex.exp t, shiftV T t (G.y t v)) F = 0 :=
  vanish_of_dense_abs hG (fun t w => evalZX (Complex.exp t, shiftV T t (G.y t w)) F)
    (differentiableOn_graphEval (T := T) hG F) hc₀ hcur

theorem core_arith (βh Sy SB SN B0 : ℂ) (h : βh ≠ 0) :
    βh⁻¹ * (βh * (Sy + SB) - SN * B0) + (-(βh⁻¹ * βh) * SB + βh⁻¹ * B0 * SN) = Sy := by
  field_simp
  ring

set_option maxHeartbeats 40000000 in
/-- **CORE** (statement in the header) -/
theorem core_vanish (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3) :
    ∃ (r : ℕ) (u : Fin r → Idx m₁ m₂ m₃ → 𝕂), (∀ j, u j ∈ jointSpace 𝕂 MM.T (ED.lam s₀)) ∧
      (∀ j, nvec N.ν (u j) i = 0) ∧
      ∀ F : MvPolynomial (ZX m₁ m₂ m₃) ℂ, OnlyList i F →
        (∀ c : Fin r → ℂ, MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ =>
          Option.elim o (zF 𝕂 MM.T) (fun a => ∑ j, algebraMap ℂ 𝕂 (c j) * u j a)) F = 0) →
        ∀ t v, G.Pt t v → evalZX (Complex.exp t, shiftV MM.T t (G.y t v)) F = 0 := by
  classical
  have hHol := AlgBranch.holFDeriv
  obtain ⟨L, rt, b, r₀, Y, A, hbL, hbK, hbsp, hbm, hY, hksp, hkmin, hAL, hArep, hω, hdist⟩ := exists_ptData ED
  obtain ⟨j₀, hj₀⟩ := exists_nvec_ne N (b s₀) (hbsp s₀) i
  set β := nvec N.ν (b s₀ j₀) i with hβdef
  set ξ := nvec N.ν (xF 𝕂 MM.T) i with hξdef
  set u0 : Idx m₁ m₂ m₃ → 𝕂 := fun a => β * xF 𝕂 MM.T a - ξ * b s₀ j₀ a with hu0
  set us : Fin _ → Idx m₁ m₂ m₃ → 𝕂 := fun j a => β * b s₀ j a - nvec N.ν (b s₀ j) i * b s₀ j₀ a with hus
  have hxK : xF 𝕂 MM.T ∈ jointSpace 𝕂 MM.T (ED.lam s₀) := x_mem_K s₀
  have hnsub : ∀ (c d : 𝕂) (p q : Idx m₁ m₂ m₃ → 𝕂),
      nvec N.ν (fun a => c * p a - d * q a) i = c * nvec N.ν p i - d * nvec N.ν q i := by
    intro c d p q
    simp only [nvec, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨_, Fin.cons u0 us, fun j => ?_, fun j => ?_, fun F hFl hyp => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.cons_zero]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ β hxK) (Submodule.smul_mem _ ξ (hbK s₀ j₀))
    · rw [Fin.cons_succ]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ β (hbK s₀ j))
        (Submodule.smul_mem _ (nvec N.ν (b s₀ j) i) (hbK s₀ j₀))
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.cons_zero, hu0, hnsub]; ring
    · rw [Fin.cons_succ]; simp only [hus]; rw [hnsub]; ring
  -- the family
  set γi := β⁻¹ with hγidef
  set Lf := famAll N (b s₀) ++ (γi :: L)
  set f := listFam Lf
  have hmemL : ∀ x ∈ L, x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hγf : γi ∈ specAlg f := mem_specAlg_listFam (List.mem_append_right _ List.mem_cons_self)
  have hmemC : ∀ x ∈ chartFam N (b s₀), x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_left _ hx))
  have hlam : ∀ s a, lamC ED s a ∈ specAlg f := fun s a =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨(s, a), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)))
  have hzi : (zF (Kbar m₁ m₂ m₃) MM.T)⁻¹ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hρ : N.ρ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hν : ∀ i a, N.ν i a ∈ specAlg f := fun i a => hmemC _ (nu_mem_chartFam N (b s₀) i a)
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  have hxm : ∀ a, xF 𝕂 MM.T a ∈ specAlg f := fun a => xF_mem (T := MM.T) a
  have hβm : β ∈ specAlg f := nvec_mem hν (hb s₀ j₀) i
  have hξm : ξ ∈ specAlg f := nvec_mem hν hxm i
  have hnm : ∀ j, nvec N.ν (b s₀ j) i ∈ specAlg f := fun j => nvec_mem hν (hb s₀ j) i
  have hB := ptJointSpan_of G ED s₀ f hzi hlam rt b hb hbK hbsp
    (fun t => let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩) Y hY hksp
    (let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩) A (fun j i l => hmemL _ (hAL j i l)) hArep
    (let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩)
    (fun s s' hss => let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩) (S45.jointDecomp_proof MM ED)
  have hA := curveKerMax_of hHol MM S3d.Rsp G hG hR2
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v => PtFactsA MM.T G t v ∧ PtFactsB MM.T G t v
  have hΦG : OnGenSub G Φ := onGenSub_and (onGenSub_ptFactsA hHol hU hstrip MM S3d.Rsp G hG hsep)
    (onGenSub_ptFactsB hHol hU hstrip MM S3d.Rsp G hG hsep)
  have hCB := chartCurveBranchG_of (Φ := Φ) hHol (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) MM S3d G hG hsep
    ED sℓ hGP s₀ hs₀ (curveKerMaxG_mono hA fun t v (h : Φ t v) => h.1) f hzi hlam (b s₀) (hb s₀)
    (ptJointSpanG_mono hB fun t v (h : Φ t v) => h.2)
  obtain ⟨c₀, hc₀, hcur⟩ := chartCurves_dense hHol hU hstrip MM S3d.Rsp G hG hsep f (b s₀) (hb s₀) hΦG hCB
  set Ψ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun t w => evalZX (Complex.exp t, shiftV MM.T t (G.y t w)) F with hΨ
  -- Step S: at the points of the chart curves
  have hS : ∀ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ)
      (H : CurveHom f (chartCurve MM.T G v kc) ε),
      (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v) →
      (∀ s ∈ Set.Ioo (0 : ℝ) ε, Φ (s : ℂ) v) →
      (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker MM.T s v, shiftV MM.T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b s₀ j a, hb s₀ j a⟩)) →
      ∀ s ∈ Set.Ioo (0 : ℝ) ε, Ψ (s : ℂ) v = 0 := by
    intro v kc ε H h2 hΦc h5 s hs
    obtain ⟨-, ρc, hF⟩ := hΦc s hs
    set φ := H.hom s
    have hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ =
        Option.elim o (Complex.exp (s : ℂ)) (shiftV MM.T (s : ℂ) (G.y (s : ℂ) v + kc s)) := H.coord s hs
    have hμy := core_point N φ hφ hρ hν hzi (b s₀) (hb s₀) (fun j => hbK s₀ j) hF (h5 s hs) i
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h5 s hs (kc s) (h2 s hs).2)
    set νh := nuV N φ hν
    set Bh : Fin _ → Idx m₁ m₂ m₃ → ℂ := fun j => pvV φ (b s₀ j) (hb s₀ j)
    have hxh : pvV φ (xF 𝕂 MM.T) hxm = shiftV MM.T (s : ℂ) (G.y (s : ℂ) v + kc s) := by
      funext a; exact hφ (some a)
    have hβh : φ ⟨β, hβm⟩ = nvecC νh (Bh j₀) i := pv_nvec φ hν (hb s₀ j₀) i
    have hξh : φ ⟨ξ, hξm⟩ = nvecC νh (pvV φ (xF 𝕂 MM.T) hxm) i := pv_nvec φ hν hxm i
    have hnh : ∀ j, φ ⟨nvec N.ν (b s₀ j) i, hnm j⟩ = nvecC νh (Bh j) i := fun j => pv_nvec φ hν (hb s₀ j) i
    have hβ0 : φ ⟨β, hβm⟩ ≠ 0 := pv_ne_zero_of_inv φ β hβm hj₀ hγf
    have hadd : shiftV MM.T (s : ℂ) (G.y (s : ℂ) v + kc s) =
        shiftV MM.T (s : ℂ) (G.y (s : ℂ) v) + shiftV MM.T (s : ℂ) (kc s) := by
      funext a; simp [shiftV, mul_add]
    have hkcs : shiftV MM.T (s : ℂ) (kc s) = ∑ j, cc j • Bh j := hcc.symm
    -- (F2)
    have hF2 : φ ⟨ξ, hξm⟩ = ∑ j, cc j * nvecC νh (Bh j) i := by
      rw [hξh, hxh, hadd, hkcs]
      have e1 : nvecC νh (shiftV MM.T (s : ℂ) (G.y (s : ℂ) v) + ∑ j, cc j • Bh j) i =
          nvecCL νh (shiftL MM.T (s : ℂ) (G.y (s : ℂ) v)) i + ∑ j, cc j * nvecCL νh (Bh j) i := by
        show nvecCL νh (shiftV MM.T (s : ℂ) (G.y (s : ℂ) v) + ∑ j, cc j • Bh j) i = _
        rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        rfl
      rw [e1, hμy, zero_add]
      rfl
    -- the constant coefficients
    set c : Fin _ → ℂ := Fin.cons (φ ⟨β, hβm⟩)⁻¹ (fun j => -cc j * (φ ⟨β, hβm⟩)⁻¹) with hcdef
    set Yv : ZX m₁ m₂ m₃ → 𝕂 := fun o =>
      Option.elim o (zF 𝕂 MM.T) (fun a => ∑ j, algebraMap ℂ 𝕂 (c j) * (Fin.cons u0 us : Fin _ → _) j a) with hYv
    have hu0m : ∀ a, u0 a ∈ specAlg f := fun a =>
      sub_mem (mul_mem hβm (hxm a)) (mul_mem hξm (hb s₀ j₀ a))
    have husm : ∀ j a, us j a ∈ specAlg f := fun j a =>
      sub_mem (mul_mem hβm (hb s₀ j a)) (mul_mem (hnm j) (hb s₀ j₀ a))
    have hYe : ∀ a, Yv (some a) = algebraMap ℂ 𝕂 (c 0) * u0 a + ∑ j, algebraMap ℂ 𝕂 (c j.succ) * us j a := by
      intro a
      show ∑ j, algebraMap ℂ 𝕂 (c j) * (Fin.cons u0 us : Fin _ → _) j a = _
      rw [Fin.sum_univ_succ]; rfl
    have hYsm : ∀ a, algebraMap ℂ 𝕂 (c 0) * u0 a + ∑ j, algebraMap ℂ 𝕂 (c j.succ) * us j a ∈ specAlg f :=
      fun a => add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (hu0m a))
        (Subalgebra.sum_mem _ fun j _ => mul_mem (Subalgebra.algebraMap_mem _ _) (husm j a))
    have hYm : ∀ o, Yv o ∈ specAlg f := by
      intro o
      rcases o with _ | a
      · exact gco_mem f none
      · rw [hYe]; exact hYsm a
    obtain ⟨hr', hev⟩ := hom_aeval (specAlg f) φ Yv hYm F
    have hzero : φ ⟨_, hr'⟩ = 0 := by
      have : (⟨_, hr'⟩ : specAlg f) = 0 := Subtype.ext (hyp c)
      rw [this, map_zero]
    rw [hev] at hzero
    show evalZX (Complex.exp (s : ℂ), shiftV MM.T (s : ℂ) (G.y (s : ℂ) v)) F = 0
    rw [evalZX, ← hzero]
    refine (eval_congr_onlyList hFl (hφ none) fun a ha => ?_).symm
    -- the value of the combination
    have e0 : (⟨Yv (some a), hYm (some a)⟩ : specAlg f) =
        algebraMap ℂ (specAlg f) (c 0) * (⟨β, hβm⟩ * ⟨xF 𝕂 MM.T a, hxm a⟩ - ⟨ξ, hξm⟩ * ⟨b s₀ j₀ a, hb s₀ j₀ a⟩)
          + ∑ j, algebraMap ℂ (specAlg f) (c j.succ) *
            (⟨β, hβm⟩ * ⟨b s₀ j a, hb s₀ j a⟩ - ⟨nvec N.ν (b s₀ j) i, hnm j⟩ * ⟨b s₀ j₀ a, hb s₀ j₀ a⟩) := by
      refine Subtype.ext ?_
      show Yv (some a) = ((_ : specAlg f) : 𝕂)
      rw [hYe a]
      simp [hu0, hus]
    rw [e0]
    simp only [map_add, map_mul, map_sub, map_sum, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have hxa : φ ⟨xF 𝕂 MM.T a, hxm a⟩ =
        shiftV MM.T (s : ℂ) (G.y (s : ℂ) v) a + ∑ j, cc j * Bh j a := by
      have := congrFun hxh a
      rw [hadd, hkcs] at this
      rw [show φ ⟨xF 𝕂 MM.T a, hxm a⟩ = pvV φ (xF 𝕂 MM.T) hxm a from rfl, this]
      simp [Finset.sum_apply]
    have hBa : ∀ j, φ ⟨b s₀ j a, hb s₀ j a⟩ = Bh j a := fun j => rfl
    rw [hxa, hF2]
    simp only [hBa, hnh, hβh]
    rw [← hβh]
    set βh := φ ⟨β, hβm⟩
    have e1 : ∑ j, c j.succ * (βh * Bh j a - nvecC νh (Bh j) i * Bh j₀ a) =
        -(βh⁻¹ * βh) * ∑ j, cc j * Bh j a + βh⁻¹ * Bh j₀ a * ∑ j, cc j * nvecC νh (Bh j) i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hcdef, Fin.cons_succ]
      ring
    rw [e1]
    simp only [hcdef, Fin.cons_zero]
    have hfin := core_arith βh (shiftV MM.T (s : ℂ) (G.y (s : ℂ) v) a) (∑ j, cc j * Bh j a)
      (∑ j, cc j * nvecC νh (Bh j) i) (Bh j₀ a) hβ0
    show _ = shiftV MM.T (s : ℂ) (G.y (s : ℂ) v) a
    linear_combination hfin
  refine graph_vanish_of_dense hG F hc₀ fun x hx1 hx3 η hη => ?_
  obtain ⟨v, kc, ε, H, hε, hvE, hvη, h2, hΦc, h5⟩ := hcur x hx1 hx3 η hη
  exact ⟨v, ε, hε, hvη, (h2 (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1.2.2.2, fun s hs => (h2 s hs).1.2.1,
    hS v kc ε H h2 hΦc h5⟩

end S45

end Circle
