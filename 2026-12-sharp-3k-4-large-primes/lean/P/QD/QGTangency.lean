import P.S3.TanMain
import P.QD.QGChart

/-!
# QD/QGTangency — Q19 part: B3.9 (b) (`tangency`) at the quarter, for `QC2.QuarterTangency`

Consumer: the named input `QC2.QuarterTangency` (`P/QC/QC2Prod.lean`): for every
quarter model, section 3 data `SD` and list `l`, `S3.TangencyAt QM.T (SD.f l) l ∧ S3.MaxRankOn QM.T (SD.f l)`
(`w2-a6.tex` `lem:w2-tangency` (a), l.521–540; at `a = 1/4` by `w3-setup.tex` (I8), `w3-orbit.tex` l.5–8 and
`w3-norm.tex` l.21–55).

Main case: `S3.tangencyB39_proof` (`P/S3/TanMain.lean`; the files `TanAlg`,
`TanChart`, `TanPkg`, `TanCalc`, `TanHess`, `TanPoint`, `TanPoint2`, `TanFam`, `TanFam2`, `TanLocal`, `TanLocal2`,
`TanMain` copied unchanged except one rename in `TanCalc`, `TanPoint2`: `pderiv_eq_zero_of_onlyList` → `pderiv_eq_zero_of_onlyList_tc`, clash with `P/S3/ProjKernel`). Its proof uses the matched minimum only through `MM.T`, nonempty lists and the unitary
bound (`focalProduct_proof`, `secondForms_generic_T`, `generic_package_T`), so the same proofs run over a trio
(`S3.*_trio`, script substitution as in `QGChart`); at the quarter the unitary bound, `b_D = b_E` (Q16) and
claim (1)'s `2r = 2k + 2` (Q11, `QA.quarter_claim1_proof`) are proved.

* `QD.quarter_tangencyAt` — the `TangencyAt` half, from the library facts `S3.HolFDeriv`, `S3.GaussLinearFibre`
  (same named hypotheses as the main case; owner of the proofs: the algebraic branch).
* `QD.QuarterMaxRank` — the `MaxRankOn` half, named input (main case: being proved by the chart argument; restated at the
  quarter).
* `QD.quarterTangency_of` — `QuarterTangency`, verbatim body (`QD.QuarterTangencyQ`), from the two.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace S3

variable {m₁ m₂ m₃ : ℕ}

-- from P/S3/FocalProductProof.lean, `focalProduct_proof`, matched minimum replaced by a trio with the unitary bound
/-- **B3.3–B3.4**: the product structure of every focal chart -/
theorem focalProduct_proof_trio (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hb4 : bDs T ≤ bEs T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) : FocalProduct G := by
  have hn := hn3
  obtain ⟨hv₀, hε, hρ, hhol, hp0, hrk, -⟩ := hG
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := exists_generic_J T hn
  obtain ⟨f, hf, hfA⟩ := exists_bE_minor hn T hJ hcard hc₁ hc₁A
  -- a generic point of `E` in the chart
  obtain ⟨x, hx1, hx2, hxv⟩ : ∃ x, MvPolynomial.eval x c₁ ≠ 0 ∧ MvPolynomial.eval x f ≠ 0 ∧
      ‖projE' x - G.v₀‖ < G.ρ := by
    have hd := dense_eval_ne_zero (mul_ne_zero hc₁ hf)
    have hc : Continuous (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) := by
      have : (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) = fun x => projZ ℂ *ᵥ x := funext projE'_eq_projZ
      rw [this]; exact continuous_const.matrix_mulVec continuous_id
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} :=
      isOpen_lt (hc.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by simpa [projE'_of_mem hv₀] using hρ⟩
    rw [Set.mem_ofPred_eq, map_mul] at hx'
    exact ⟨x, left_ne_zero_of_mul hx', right_ne_zero_of_mul hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  obtain ⟨N, l, P, Q, coef, r, c, hP, hQ, hmin⟩ := hfA x hx2
  have hopen : IsOpen (Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hmem : ((0 : ℂ), v₁) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
    ⟨by simpa using hε, by simpa [dist_eq_norm] using hxv⟩
  have hbox : ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), z ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ := hopen.mem_nhds hmem
  have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ,
      DifferentiableAt ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) z := fun z hz =>
    (hhol z hz).differentiableAt (hopen.mem_nhds hz)
  have hloc := local_normal T hn (hUT) hb4 hJ hcard (hc₁A x hx1) l P Q coef r c hP hQ hmin
    (p := fun tv => G.p tv.1 tv.2) (hbox.mono hdiff) (hbox.mono fun z hz ht hE => by
      refine hrk z.1 z.2 (norm_pos_iff.2 ht) (by simpa using hz.1) hE (by simpa [dist_eq_norm] using hz.2))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hloc.and hbox)
  have hball' : ∀ t v, ‖t‖ < δ → ‖v - v₁‖ < δ → dist (t, v) ((0 : ℂ), v₁) < δ := fun t v ht hv => by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]; exact ⟨ht, hv⟩
  -- the product statement near `(0, v₁)`
  have hsmall : ∀ t v v' (j : Fin 3), t ≠ 0 → ‖t‖ < δ → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₁‖ < δ → ‖v' - v₁‖ < δ →
      (∀ a, listOf a = j → v a = v' a) → G.p t v j = G.p t v' j := by
    intro t v v' j ht htδ hv hv' hvδ hv'δ hvv
    set d := v' - v
    have hdE : d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := Submodule.sub_mem _ hv' hv
    -- along the segment
    set w : ℂ → Idx m₁ m₂ m₃ → ℂ := fun s => v + s • d
    set S : Set ℂ := {s | ‖w s - v₁‖ < δ}
    have hwc : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
    have hSo : IsOpen S := isOpen_lt (hwc.sub continuous_const).norm continuous_const
    have hSc : Convex ℝ S := by
      have hw' : ∀ s, w s = v + s • d := fun _ => rfl
      intro s hs s' hs' a b ha hb hab
      have e : w (a • s + b • s') - v₁ = a • (w s - v₁) + b • (w s' - v₁) := by
        have h1 : ((a : ℂ) + b) = 1 := by exact_mod_cast hab
        funext i
        simp only [hw', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        linear_combination -(v i - v₁ i) * h1
      show ‖w (a • s + b • s') - v₁‖ < δ
      rw [e]
      have h2 := (convex_ball (0 : Idx m₁ m₂ m₃ → ℂ) δ) (x := w s - v₁)
        (by rw [mem_ball_zero_iff]; exact hs) (y := w s' - v₁) (by rw [mem_ball_zero_iff]; exact hs') ha hb hab
      simpa using h2
    have hder : ∀ s ∈ S, HasDerivAt (fun s => G.p t (w s) j) 0 s := by
      intro s hs
      have hzz := hball (hball' t (w s) htδ hs)
      have hwE : w s ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
        Submodule.add_mem _ hv (Submodule.smul_mem _ _ hdE)
      have h0 := (hzz.1 ht hwE).deriv T hn ht j hdE fun a ha => by simp [d, hvv a ha]
      have h1 : HasFDerivAt (fun u => G.p t u) (fderiv ℂ (fun u => G.p t u) (w s)) (w s) :=
        (DifferentiableAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) (f := fun u => (t, u))
          (w s) (hdiff _ hzz.2) ((differentiableAt_const t).prodMk differentiableAt_id)).hasFDerivAt
      have hw : HasDerivAt w d s := by
        have h := ((hasDerivAt_id s).smul_const d).const_add v
        rw [one_smul] at h; exact h
      have h2 := hasDerivAt_pi.1 (h1.comp_hasDerivAt s hw) j
      rw [show fderiv ℂ (fun u => G.p t u) (w s) d j = 0 from h0] at h2
      exact h2
    have h0S : (0 : ℂ) ∈ S := by simpa [S, w] using hvδ
    have h1S : (1 : ℂ) ∈ S := by simpa [S, w, d] using hv'δ
    have hconst := hSo.is_const_of_deriv_eq_zero hSc.isPreconnected
      (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hder s hs).deriv) h0S h1S
    simpa [w, d] using hconst
  -- the identity theorem along `s ↦ (s t, v₁ + s (v − v₁))`
  intro t v v' j ht hv hv' hvr hv'r hvv
  set w : (Idx m₁ m₂ m₃ → ℂ) → ℂ → Idx m₁ m₂ m₃ → ℂ := fun u s => v₁ + s • (u - v₁)
  have hwc : ∀ u, Continuous (w u) := fun u => continuous_const.add (continuous_id.smul continuous_const)
  set S : Set ℂ := {s | ‖s * t‖ < G.ε ∧ ‖w v s - G.v₀‖ < G.ρ ∧ ‖w v' s - G.v₀‖ < G.ρ}
  have hSo : IsOpen S := (isOpen_lt (continuous_id.mul continuous_const).norm continuous_const).inter
    ((isOpen_lt ((hwc v).sub continuous_const).norm continuous_const).inter
      (isOpen_lt ((hwc v').sub continuous_const).norm continuous_const))
  have hSc : Convex ℝ S := by
    have hw' : ∀ u s, w u s = v₁ + s • (u - v₁) := fun _ _ => rfl
    have key : ∀ u, Convex ℝ {s | ‖w u s - G.v₀‖ < G.ρ} := by
      intro u s hs s' hs' a b ha hb hab
      have e : w u (a • s + b • s') - G.v₀ = a • (w u s - G.v₀) + b • (w u s' - G.v₀) := by
        have h1 : ((a : ℂ) + b) = 1 := by exact_mod_cast hab
        funext i
        simp only [hw', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        linear_combination -(v₁ i - G.v₀ i) * h1
      show ‖w u (a • s + b • s') - G.v₀‖ < G.ρ
      rw [e]
      have h2 := (convex_ball (0 : Idx m₁ m₂ m₃ → ℂ) G.ρ) (x := w u s - G.v₀)
        (by rw [mem_ball_zero_iff]; exact hs) (y := w u s' - G.v₀) (by rw [mem_ball_zero_iff]; exact hs') ha hb hab
      simpa using h2
    have key0 : Convex ℝ {s : ℂ | ‖s * t‖ < G.ε} := by
      intro s hs s' hs' a b ha hb hab
      show ‖(a • s + b • s') * t‖ < G.ε
      have e : (a • s + b • s') * t = a • (s * t) + b • (s' * t) := by
        simp only [Complex.real_smul]; ring
      rw [e]
      have h2 := (convex_ball (0 : ℂ) G.ε) (x := s * t) (by rw [mem_ball_zero_iff]; exact hs)
        (y := s' * t) (by rw [mem_ball_zero_iff]; exact hs') ha hb hab
      simpa using h2
    exact key0.inter ((key v).inter (key v'))
  set F : ℂ → ℂ := fun s => G.p (s * t) (w v s) j - G.p (s * t) (w v' s) j
  have hFd : DifferentiableOn ℂ F S := by
    have h1 : ∀ u s, ‖s * t‖ < G.ε → ‖w u s - G.v₀‖ < G.ρ →
        DifferentiableAt ℂ (fun s => G.p (s * t) (w u s) j) s := by
      intro u s hs hs'
      have h2 : DifferentiableAt ℂ (fun s : ℂ => (s * t, w u s)) s :=
        (differentiableAt_id.mul_const t).prodMk ((differentiableAt_id.smul_const _).const_add _)
      have h3 := DifferentiableAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
        (f := fun s : ℂ => (s * t, w u s)) s
        (hdiff (s * t, w u s) ⟨by simpa using hs, by simpa [dist_eq_norm] using hs'⟩) h2
      exact differentiableAt_pi.1 h3 j
    exact fun s hs => ((h1 v s hs.1 hs.2.1).sub (h1 v' s hs.1 hs.2.2)).differentiableWithinAt
  have h0S : (0 : ℂ) ∈ S := by
    refine ⟨by simpa using hε, ?_, ?_⟩ <;> simpa [w] using hxv
  have h1S : (1 : ℂ) ∈ S := by
    refine ⟨by simpa using ht, ?_, ?_⟩
    · simpa [w] using hvr
    · simpa [w] using hv'r
  by_cases ht0 : t = 0
  · subst ht0
    rw [hp0 v hvr, hp0 v' hv'r, F_congr Rsp j hvv]
  · have hFz : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = 0 := by
      have c1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s * t‖ < δ :=
        (continuous_id.mul continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
      have c2 : ∀ u, ∀ᶠ s in 𝓝 (0 : ℂ), ‖w u s - v₁‖ < δ := fun u =>
        ((hwc u).sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
          (by
            show ‖v₁ + (0 : ℂ) • (u - v₁) - v₁‖ < δ
            rw [zero_smul, add_zero, sub_self, norm_zero]; exact hδ)
      filter_upwards [(c1.and ((c2 v).and (c2 v'))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with s ⟨h1, h2, h3⟩ hs
      have hwE : ∀ u ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), w u s ∈ (zeroSum : Submodule ℂ _) :=
        fun u hu => Submodule.add_mem _ hv₁ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hu hv₁))
      exact sub_eq_zero.2 (hsmall (s * t) (w v s) (w v' s) j (mul_ne_zero hs ht0) h1 (hwE v hv) (hwE v' hv')
        h2 h3 fun a ha => by simp [w, hvv a ha])
    have hz := (hFd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_frequently_eq_zero hSc.isPreconnected h0S
      hFz.frequently
    have h := hz h1S
    simp only [F, w, one_mul, one_smul, add_sub_cancel, Pi.zero_apply] at h
    exact sub_eq_zero.1 h

-- from P/S3/TanPkg.lean, `secondForms_generic_T`, matched minimum replaced by a trio with the unitary bound
theorem secondForms_generic_T_trio
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (hb4 : bDs T = bEs T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart T Rsp G → Sep G → ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v) ∧
      ∀ (ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ), (G.sub (projE' x) δ).Pt t v →
      (∀ p, ∀ h ∈ (G.sub (projE' x) δ).Kker T t v, ∀ l ∈ (G.sub (projE' x) δ).Kker T t v,
        tau3 T t p h l = ρ t v * FocalChart.det3 ((G.sub (projE' x) δ).nu t v p)
          ((G.sub (projE' x) δ).nu t v h) ((G.sub (projE' x) δ).nu t v l)) →
      ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ (G.sub (projE' x) δ).Kker T t v) ∧
        (∀ j, (G.sub (projE' x) δ).nu t v (vs j) = Pi.single j 1) ∧
        ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
          (∀ j, (G.sub (projE' x) δ).Represents T t v (ρ t v) (vs j) (A j)) →
          ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
            (G.sub (projE' x) δ).ωth T t v (ρ t v) (A j p) (A k q) =
              -(G.sub (projE' x) δ).ωth T t v (ρ t v) (A k p) (A j q) := by
  have hn := hn3
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := generic_block T hn
  obtain ⟨f, hf, hfA⟩ := exists_bE_minor hn T hJ hcard hc₁ hc₁A
  refine ⟨c₁ * f, mul_ne_zero hc₁ hf, fun Rsp G hG hsep x hx hxρ => ?_⟩
  rw [MvPolynomial.eval_mul] at hx
  have hA₁ := hc₁A x (left_ne_zero_of_mul hx)
  obtain ⟨N, l, P, Q, coef, r, c, hP, hQ, hmin⟩ := hfA x (right_ne_zero_of_mul hx)
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), projE' x)
  have hz₀ : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hxρ⟩
  have hboxev : ∀ᶠ z in 𝓝 z₀, z ∈ box G := (isOpen_box G).mem_nhds hz₀
  have hpev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (pu G) z := hboxev.mono fun z hz => differentiableAt_pu hG hz
  have hrev : ∀ᶠ z in 𝓝 z₀, z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z.1 (z.2 + z.1 • eOf (pu G z))).rank = twoK T :=
    hboxev.mono fun z hz ht hv => pt_rank hG (pt_of_box G hz ht hv)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((local_nondeg hn hG hJ hcard hxρ hA₁).and
    (local_gram T hn hJ hcard hA₁ l P Q coef r c hP hQ hmin hpev hrev))
  refine ⟨δ, hδ, fun t v hpt => ((hball (FocalChart.sub_dist hpt)).1 (norm_pos_iff.1 hpt.1) hpt.2.2.1).1,
    fun ρ t v hpt hρ => ?_⟩
  have hz := hball (FocalChart.sub_dist hpt)
  obtain ⟨hpt', -, hUK, hvol, -⟩ := hz.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
  have hnd : NondegPt T G t v :=
    ⟨uz T hn J (pu G) (t, v), fun l => (mem_Kker_iff _ _ _ _ _).2 (hUK l), by rw [tau3_eq_tri]; exact hvol⟩
  obtain ⟨Qg⟩ := exists_goodPt hn hG hsep hpt' hnd
  obtain ⟨D', g, g', ρ₁, ρ₁', hg, hg', hρ₁, hρ₁', hdet⟩ := hz.2 (norm_pos_iff.1 hpt.1) hpt.2.2.1
  have hbE := begood_of_gram hn hG hsep hpt' Qg D' l P Q (fun a => (hP a).2) (fun a => (hQ a).2) coef g g' ρ₁ ρ₁'
    hg hg' hρ₁ hρ₁' hdet
  have hρeq : ρ t v = Qg.ρ₀ := Qg.rho_eq hρ
  rw [← hρeq] at hbE
  exact secondForms_identity_good_trio T hUT hn3 Rsp G hG hsep hb4 ρ t v hpt' hρ hnd hbE

-- from P/S3/TanPkg.lean, `generic_package_T`, matched minimum replaced by a trio with the unitary bound
/-- the generic package, with the polynomial chosen before the chart -/
theorem generic_package_T_trio (hHol : HolFDeriv)
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (hb4 : bDs T = bEs T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart T Rsp G → Sep G → ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v →
        G.Pt t v ∧ ∃ Q : GoodPt G T t v, Hess2 G T t v Q.ρ₀ ∧
          ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ G.Kker T t v) ∧
            (∀ j, G.nu t v (vs j) = Pi.single j 1) ∧ Ident1 G T t v Q.ρ₀ vs := by
  have hn := hn3
  obtain ⟨c₂, hc₂, H⟩ := secondForms_generic_T_trio T hUT hn3 hb4
  obtain ⟨J, c₁, hJ, hcard, hc₁, hcA⟩ := generic_block T hn
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun Rsp G hG hsep x hx hxρ => ?_⟩
  rw [MvPolynomial.eval_mul] at hx
  obtain ⟨δ₂, hδ₂, -, hlift⟩ := H Rsp G hG hsep x (right_ne_zero_of_mul hx) hxρ
  obtain ⟨δ₁, hδ₁, hPt₁, ρf, hρd, -, hρpt⟩ :=
    normalMaps_sub_trio hHol T hUT hn3 Rsp G hG hsep hn hJ hcard (projE' x) hxρ (hcA x (left_ne_zero_of_mul hx))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t v hpt => ?_⟩
  have hpt1 := sub_mono hpt (min_le_left δ₁ δ₂)
  have hpt2 := sub_mono hpt (min_le_right δ₁ δ₂)
  have hpt' := hPt₁ t v hpt1
  obtain ⟨hρ0, hi, hrel, -⟩ := hρpt t v hpt1
  obtain ⟨u0, hu0, hν0⟩ := hi (Pi.single 0 1)
  obtain ⟨u1, hu1, hν1⟩ := hi (Pi.single 1 1)
  obtain ⟨u2, hu2, hν2⟩ := hi (Pi.single 2 1)
  have hnd : NondegPt T G t v := by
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
    have hmem : (t, v) ∈ Metric.ball (0 : ℂ) (G.sub (projE' x) δ₁).ε ×ˢ
        Metric.ball (G.sub (projE' x) δ₁).v₀ (G.sub (projE' x) δ₁).ρ :=
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hpt1.2.1, by rw [Metric.mem_ball, dist_eq_norm]; exact hpt1.2.2.2⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) (G.sub (projE' x) δ₁).ε ×ˢ
        Metric.ball (G.sub (projE' x) δ₁).v₀ (G.sub (projE' x) δ₁).ρ) := Metric.isOpen_ball.prod Metric.isOpen_ball
    have h1 := (hρd (t, v) hmem).differentiableAt (hopen.mem_nhds hmem)
    exact h1.comp v ((differentiableAt_const t).prodMk differentiableAt_id)
  have hρloc : ∀ᶠ v' in 𝓝 v, v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      DetRel G T t v' (ρf t v') := by
    filter_upwards [sub_pt_nhds hpt1] with v' hv' hE
    exact (hρpt t v' (hv' hE)).2.2.1
  have H2 := Q.hess2_planner hHol hn hG hsep hpt' hrel (fun v' => ρf t v') hρd' rfl hρloc
  rw [hρeq] at H2
  obtain ⟨vs, hvs, hνvs, h1⟩ := hlift (fun _ _ => Q.ρ₀) t v hpt2 Q.rel
  exact ⟨hpt', Q, H2, vs, hvs, hνvs, h1⟩

-- from P/S3/TanMain.lean, `tangencyB39_proof`, matched minimum replaced by a trio with the unitary bound
/-- **B3.9(b), the assembler's field `tangency`** -/
theorem tangencyB39_proof_trio (hHol : HolFDeriv) (hGauss : GaussLinearFibre)
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (S3 : S3Data T) (hb4 : bDs T = bEs T)
    (hc1 : twoR T = twoK T + 2) :
    ∀ (l : Fin 3) (z : ℂ), z ≠ 0 → ∀ x : Idx m₁ m₂ m₃ → ℂ, evalZX (z, x) (S3.f l) = 0 →
      (contract (T.tauZ z) x).rank = twoR T → ∀ h : Idx m₁ m₂ m₃ → ℂ,
        contract (T.tauZ z) x *ᵥ h = 0 →
        ∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
          evalZX (z, x) (MvPolynomial.pderiv (some a) (S3.f l)) * h a = 0 := by
  intro l
  show TangencyAt T (S3.f l) l
  have hn := hn3
  set G := S3.G
  have hG := S3.hG
  have hprod : FocalProduct G := focalProduct_proof_trio T hUT hn3 S3.Rsp hb4.le G hG
  obtain ⟨c, hc, hpkT⟩ := generic_package_T_trio hHol T hUT hn3 hb4
  obtain ⟨hv₀, hε, hρ, -, -, -, δL, hδL, hloc⟩ := hG
  -- a generic base point close to `v₀`
  set ρ' := min (G.ρ / 2) (δL / 2)
  have hρ' : 0 < ρ' := lt_min (by linarith) (by linarith)
  obtain ⟨x, hx, hxv⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - G.v₀‖ < ρ' := by
    have hd := dense_eval_ne_zero hc
    have hcont : Continuous (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) := by
      have : (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) = fun x => projZ ℂ *ᵥ x := funext projE'_eq_projZ
      rw [this]; exact continuous_const.matrix_mulVec continuous_id
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < ρ'} :=
      isOpen_lt (hcont.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by
      show ‖projE' G.v₀ - G.v₀‖ < ρ'
      rw [projE'_of_mem hv₀, sub_self, norm_zero]; exact hρ'⟩
    exact ⟨x, hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  have hx1 : ‖v₁ - G.v₀‖ < G.ρ / 2 := lt_of_lt_of_le hxv (min_le_left _ _)
  have hx2 : ‖v₁ - G.v₀‖ < δL / 2 := lt_of_lt_of_le hxv (min_le_right _ _)
  have hlocR : ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - v₁‖ < δL / 2 → (T.Lt t y').rank ≤ twoK T →
      ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ ∧ y' = G.y t v := by
    intro t y' ht0 ht hy hr
    refine hloc t y' ht0 ht ?_ hr
    calc ‖y' - G.v₀‖ = ‖(y' - v₁) + (v₁ - G.v₀)‖ := by congr 1; abel
      _ ≤ ‖y' - v₁‖ + ‖v₁ - G.v₀‖ := norm_add_le _ _
      _ < δL := by linarith
  -- the modified chart
  set δs := min G.ε (min (G.ρ / 4) (δL / 2))
  have hδs : 0 < δs := lt_min hε (lt_min (by linarith) (by linarith))
  have hok : StarOK G v₁ δs := ⟨hv₁, hδs, min_le_left _ _, by
    have : δs ≤ G.ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith⟩
  have hδR : δs ≤ δL / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set H := G.star v₁ δs
  have hH : IsFocalChart T S3.Rsp H := isFocalChart_star hn S3.hG hprod hv₁ hlocR hok hδR
  have hsepH : Sep H := sep_star G v₁ δs
  obtain ⟨δ₀, hδ₀, hpk⟩ := hpkT S3.Rsp H hH hsepH x hx (by
    show ‖projE' x - v₁‖ < δs
    rw [sub_self, norm_zero]; exact hδs)
  -- the projected equation vanishes on the graph
  have hvanG : ∀ t v, (H.sub v₁ δ₀).Pt t v → Fev T t (S3.f l) (H.y t v) = 0 := by
    intro t v hsp
    have hPt := (hpk t v hsp).1
    have hptH : (Complex.exp t, fun a => Complex.exp (t * (T.startOf a : ℂ)) * H.y t v a) ∈
        H.graphPoints T := ⟨t, v, hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2, rfl⟩
    exact ((S3.hf l).1.2 (S3.f l) (S3.hf l).1.1).2 dvd_rfl _ (hok.graphPoints_sub hprod hptH)
  exact tangencyAt_local hHol hGauss hn hc1 hH hsepH hv₁ hδ₀ hpk l (S3.hf l).1.1 (S3.hf l).2.1 hvanG

end S3

namespace Circle.QD

variable {m₁ m₂ m₃ : ℕ}

/-- `QC2.QuarterTangency` (`P/QC/QC2Prod.lean`), body verbatim -/
def QuarterTangencyQ : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (l : Fin 3),
    _root_.S3.TangencyAt QM.T (SD.f l) l ∧ _root_.S3.MaxRankOn QM.T (SD.f l)

/-- **named input**: a point of maximal rank on `{f_l = 0}` at the quarter (`lem:w2-tangency` (a), second sentence) -/
def QuarterMaxRank : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (l : Fin 3), _root_.S3.MaxRankOn QM.T (SD.f l)

/-- **B3.9 (b) at the quarter** (`S3.tangencyB39_proof` with `MM.T ↦ QM.T`) -/
theorem quarter_tangencyAt (hHol : _root_.S3.HolFDeriv) (hGauss : _root_.S3.GaussLinearFibre)
    (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (l : Fin 3) : _root_.S3.TangencyAt QM.T (SD.f l) l :=
  _root_.S3.tangencyB39_proof_trio hHol hGauss QM.T (QA.quarterUnitaryRankBound QM) (quarter_nonempty3 QM) SD
    (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM)
    (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM).1 l

/-- **`QuarterTangency`** from the library facts and `QuarterMaxRank` -/
theorem quarterTangency_of (hHol : _root_.S3.HolFDeriv) (hGauss : _root_.S3.GaussLinearFibre)
    (hM : QuarterMaxRank) : QuarterTangencyQ :=
  fun QM SD l => ⟨quarter_tangencyAt hHol hGauss QM SD l, hM QM SD l⟩

end Circle.QD
