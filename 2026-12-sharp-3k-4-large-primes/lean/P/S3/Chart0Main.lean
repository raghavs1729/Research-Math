import P.S3.Chart0Gen

/-!
# S3/Chart0Main — `S3.G16.ChartNearZero` for every focal chart (corrected: with `IsFocalChart`)

Statement: `S3.G16.ChartNearZero T Rsp G` (Graph16Stmt.lean). Source:
w2-a6.tex l.988–992 ("Take holomorphic lifts of the unit vectors in `K_y` … `(v, b) ↦ x = y + w` is a local
coordinate change near `b = 0` … graph parameters `v' = v + O(s)` and `b = νw = sr + O(s²)`").

**Statement finding.** `ChartNearZero T Rsp G` has no hypothesis relating the chart `G` to `T` and `Rsp`; as
encoded it fails for general `G` (for the chart `p ≡ 0` every solution has `β(0)_l = t_l − Σ_{a∈l} b_a (πv)_a`,
independent of `Rsp`, so it fails for every `Rsp` with `F_l(πv) ≠ 0`). Proved here: `chartNearZero_of`:
`Nonempty3 m₁ m₂ m₃ → IsFocalChart T Rsp G → ChartNearZero T Rsp G` (no `ChartSep`, no `UnitaryRankBound`, no
claim (4) needed).

Proof: the unknowns `(ṽ, b̃)` with `v' = πv + s ṽ`, `w = s Σ b̃_l U_l(t', v')` (`U_l = uz`, the kernel frame through
`t' = 0`); the equation divided by `s` (`Psi`, Chart0Defs) is holomorphic (`differentiableOn_Psi`) and at `s = 0`
affine with injective derivative in the unknown (`Chart0Gen`, `Δ = det A_J(πv) ≠ 0` off `cPoly = 0`); the
holomorphic implicit function theorem (`implicit_holo`, from `holo_contDiffOn`) gives the solution; kernel
membership and chart points come from `local_nondeg`; `β = ν(Σ b̃ U)` is continuous since `p` is `C¹`.
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

theorem projL_smul (i : Fin 3) (c : ℂ) (z : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (c • z) = c • FocalChart.projL i z := by
  funext a
  simp only [FocalChart.projL, Pi.smul_apply, smul_eq_mul, map_smul]
  split_ifs <;> ring

theorem nu_smul (t : ℂ) (v z : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) : G.nu t v (c • z) = c • G.nu t v z := by
  funext i
  simp only [FocalChart.nu, Pi.smul_apply, smul_eq_mul, map_smul, projL_smul]
  ring

theorem continuous_projL (i : Fin 3) : Continuous (FocalChart.projL i : (Idx m₁ m₂ m₃ → ℂ) → _) := by
  refine continuous_pi fun a => ?_
  simp only [FocalChart.projL]
  by_cases h : listOf a = i
  · simp only [h, if_true]
    exact (continuous_apply a).sub (continuous_const.mul
      (LinearMap.continuous_of_finiteDimensional (listSum i : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)))
  · simp only [h, if_false]; exact continuous_const

theorem dG_eq (hG : IsFocalChart T Rsp G) {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) (i : Fin 3) :
    G.dG z.1 z.2 i = -((fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 i) z).comp
      (ContinuousLinearMap.inr ℂ ℂ (Idx m₁ m₂ m₃ → ℂ))) := by
  have hd : DifferentiableAt ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 i) z :=
    differentiableAt_pi.1 (differentiableAt_pu hG hz) i
  have h := hd.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  rw [FocalChart.dG]
  congr 1
  exact h.fderiv

theorem continuousOn_fderiv_p (hG : IsFocalChart T Rsp G) (i : Fin 3) :
    ContinuousOn (fun z => fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 i) z) (box G) :=
  (holo_contDiffOn (isOpen_box G) (fun z hz =>
    (differentiableAt_pi.1 (differentiableAt_pu hG hz) i).differentiableWithinAt)).continuousOn_fderiv_of_isOpen
    (isOpen_box G) le_rfl

theorem differentiableAt_Wc (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G)
    {qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃} (hqx : qx ∈ W G) :
    DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => Wc T hn J G qx.1 qx.2) qx := by
  obtain ⟨hs, hz⟩ := hqx
  have dz := differentiableAt_zOf hs
  simp only [Wc]
  refine DifferentiableAt.fun_sum fun l _ => ?_
  have dc : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => qx.2.2 l) qx :=
    differentiableAt_pi.1 (differentiable_snd.comp differentiable_snd qx) l
  have du : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => uz T hn J (pu G) (zOf qx.1 qx.2) l) qx :=
    DifferentiableAt.comp (g := fun z => uz T hn J (pu G) z l)
      (f := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => zOf qx.1 qx.2) qx (differentiableAt_uz hn J hG hz l) dz
  exact dc.smul du

/-- **`ChartNearZero`, corrected: for every focal chart** -/
theorem chartNearZero_of (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) : G16.ChartNearZero T Rsp G := by
  classical
  obtain ⟨J, c₁, hJ, hcard, hc₁, hcA⟩ := generic_block T hn
  refine ⟨cPoly T hn J, cPoly_ne_zero T hn hJ hc₁ hcA, fun vt hc hρ => ?_⟩
  set q₀ := G16.baseQ vt with hq₀
  set v₁ := piQ q₀ with hv₁def
  have hv₁ : G16.wOf vt = v₁ := wOf_baseQ vt
  have hA₁ : (blkA J (Nm T hn 0 v₁ 0)).det ≠ 0 := by rw [← hv₁, ← eval_cPoly T hn hJ]; exact hc
  have hv₁ρ : ‖v₁ - G.v₀‖ < G.ρ := by rw [← hv₁]; exact hρ
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := (0, v₁) with hz₀
  set Δ := ((Mt T hn z₀ (pu G z₀)).submatrix (jv J) (jv J)).det with hΔdef
  have hΔ : Δ ≠ 0 := by rw [hΔdef, hz₀, Mt_zero_sub T hn hJ]; exact hA₁
  have hus : ∀ l, us (U0 (T := T) (G := G) hn J vt l) = Δ • Pi.single l 1 := fun l =>
    us_uz T hn hJ (pu G) z₀ l
  set U := U0 (T := T) (G := G) hn J vt with hU
  set R : Idx m₁ m₂ m₃ → ℂ := Aq T q₀ - eOf (pu G z₀) with hR
  set b₀ : Fin 3 → ℂ := Δ⁻¹ • us R with hb₀
  set w₀ : Idx m₁ m₂ m₃ → ℂ := R - ∑ l, b₀ l • U l with hw₀
  set x₀ : XS m₁ m₂ m₃ := (w₀, b₀) with hx₀
  have hlsU : ∀ m l, listSum m (U l) = Δ * (Pi.single l 1 : Fin 3 → ℂ) m := fun m l => by
    have := congrFun (hus l) m; simpa [us] using this
  have hlsW : ∀ m (b : Fin 3 → ℂ), listSum m (∑ l, b l • U l) = b m * Δ := fun m b => by
    simp only [map_sum, map_smul, smul_eq_mul, hlsU, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hz : Psi T hn J G (q₀, x₀) = 0 := by
    rw [Psi_base]
    refine Prod.ext ?_ ?_
    · show Aq T q₀ - w₀ - eOf (pu G z₀) - ∑ l, b₀ l • U l = 0
      rw [hw₀, hR]; abel
    · funext m
      show listSum m w₀ = 0
      rw [hw₀, map_sub, hlsW, hb₀]
      simp only [Pi.smul_apply, smul_eq_mul, us]
      field_simp
      ring
  have hbox0 : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hv₁ρ⟩
  have h₀ : (q₀, x₀) ∈ W G := ⟨by simp [sOf_baseQ, hq₀], by rw [zOf_base]; exact hbox0⟩
  have hdiff := differentiableOn_Psi hn J hG
  have hdat : DifferentiableAt ℂ (Psi T hn J G) (q₀, x₀) :=
    (hdiff _ h₀).differentiableAt ((isOpen_W G).mem_nhds h₀)
  have hinj : ∀ dx, fderiv ℂ (Psi T hn J G) (q₀, x₀) (0, dx) = 0 → dx = 0 := fun dx h =>
    injective_base hn J vt hΔ hus dx (by rw [← fderiv_Psi_base hn J vt x₀ hdat dx]; exact h)
  obtain ⟨N, hN, u, hdu, hu0, hsol⟩ := implicit_holo (isOpen_W G) hdiff h₀ hz hinj
  have hcu : ContinuousAt u q₀ := (hdu.differentiableAt hN).continuousAt
  have hpair : ContinuousAt (fun q => (q, u q)) q₀ := continuousAt_id.prodMk hcu
  have hpair0 : (q₀, u q₀) = (q₀, x₀) := by rw [hu0]
  have hζ : Tendsto (fun q => zOf q (u q)) (𝓝 q₀) (𝓝 z₀) := by
    have h1 := (differentiableAt_zOf (qx := (q₀, x₀)) (by simp [sOf_baseQ, hq₀])).continuousAt
    have h2 : Tendsto (fun q => (q, u q)) (𝓝 q₀) (𝓝 (q₀, x₀)) := by
      have := hpair.tendsto; rwa [hpair0] at this
    have h3 := h1.tendsto.comp h2
    have e : zOf (q₀, x₀).1 (q₀, x₀).2 = z₀ := zOf_base vt x₀
    rw [e] at h3
    exact h3
  have hW : ∀ᶠ q in 𝓝 q₀, (q, u q) ∈ W G := by
    have := hpair.tendsto; rw [hpair0] at this
    exact this ((isOpen_W G).mem_nhds h₀)
  have hND := hζ.eventually (local_nondeg hn hG hJ hcard hv₁ρ hA₁)
  obtain ⟨S, hS, hSp⟩ := (hW.and hND).exists_mem
  -- the solution
  set vc : QS m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun q => (zOf q (u q)).2 with hvc
  set wc : QS m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun q => sOf q • Wc T hn J G q (u q) with hwc
  set βc : QS m₁ m₂ m₃ → Fin 3 → ℂ := fun q => G.nu (lg (sOf q)) (vc q) (Wc T hn J G q (u q)) with hβc
  have hdu' : ∀ q ∈ N ∩ S, DifferentiableWithinAt ℂ (fun q => (q, u q)) (N ∩ S) q := fun q hq =>
    differentiableWithinAt_id.prodMk ((hdu q hq.1).mono inter_subset_left)
  refine ⟨N ∩ S, inter_mem hN hS, vc, wc, βc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- vc holomorphic
    intro q hq
    have hWq := (hSp q hq.2).1
    have hg : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => (zOf qx.1 qx.2).2) (q, u q) :=
      (differentiableAt_zOf hWq.1).snd
    exact DifferentiableAt.comp_differentiableWithinAt (g := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => (zOf qx.1 qx.2).2)
      (f := fun q => (q, u q)) q hg (hdu' q hq)
  · -- wc holomorphic
    intro q hq
    have hWq := (hSp q hq.2).1
    have hg : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => sOf qx.1 • Wc T hn J G qx.1 qx.2)
        (q, u q) := (differentiable_sOf _).smul (differentiableAt_Wc hn J hG hWq)
    exact DifferentiableAt.comp_differentiableWithinAt
      (g := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => sOf qx.1 • Wc T hn J G qx.1 qx.2)
      (f := fun q => (q, u q)) q hg (hdu' q hq)
  · -- βc continuous
    refine continuousOn_pi.2 fun i => ?_
    intro q hq
    have hWq := (hSp q hq.2).1
    have hcW : ContinuousWithinAt (fun q => Wc T hn J G q (u q)) (N ∩ S) q :=
      (DifferentiableAt.comp_differentiableWithinAt
        (g := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => Wc T hn J G qx.1 qx.2)
        (f := fun q => (q, u q)) q (differentiableAt_Wc hn J hG hWq) (hdu' q hq)).continuousWithinAt
    have hcz : ContinuousWithinAt (fun q => zOf q (u q)) (N ∩ S) q :=
      (DifferentiableAt.comp_differentiableWithinAt
        (g := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => zOf qx.1 qx.2)
        (f := fun q => (q, u q)) q (differentiableAt_zOf hWq.1) (hdu' q hq)).continuousWithinAt
    have hmaps : MapsTo (fun q => zOf q (u q)) (N ∩ S) (box G) := fun q' hq' => (hSp q' hq'.2).1.2
    have hcF : ContinuousWithinAt (fun q => fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 i)
        (zOf q (u q))) (N ∩ S) q :=
      ContinuousWithinAt.comp (g := fun z => fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 i) z)
        (f := fun q => zOf q (u q)) (continuousOn_fderiv_p hG i _ hWq.2) hcz hmaps
    have e : ∀ q' ∈ N ∩ S, βc q' i = listSum i (Wc T hn J G q' (u q')) + lg (sOf q') *
        (-((fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 i) (zOf q' (u q'))).comp
          (ContinuousLinearMap.inr ℂ ℂ (Idx m₁ m₂ m₃ → ℂ)))) (FocalChart.projL i (Wc T hn J G q' (u q'))) := by
      intro q' hq'
      simp only [hβc, FocalChart.nu]
      rw [show G.dG (lg (sOf q')) (vc q') i = G.dG (zOf q' (u q')).1 (zOf q' (u q')).2 i from rfl,
        dG_eq hG (hSp q' hq'.2).1.2 i]
    refine ContinuousWithinAt.congr ?_ e (e q hq)
    have hs : ContinuousWithinAt (fun q : QS m₁ m₂ m₃ => lg (sOf q)) (N ∩ S) q :=
      ContinuousAt.comp_continuousWithinAt (g := lg) (f := fun q : QS m₁ m₂ m₃ => sOf q)
        (differentiableAt_lg' hWq.1).continuousAt (continuous_apply none).continuousWithinAt
    exact ((LinearMap.continuous_of_finiteDimensional
      (listSum i : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)).continuousAt.comp_continuousWithinAt hcW).add
      (hs.mul (((hcF.clm_comp continuousWithinAt_const).neg).clm_apply
        ((continuous_projL i).continuousAt.comp_continuousWithinAt hcW)))
  · -- vc at the base point
    show (zOf q₀ (u q₀)).2 = G16.wOf vt
    rw [zOf_base, hv₁]
  · -- wc at the base point
    show sOf q₀ • _ = 0
    rw [hq₀, sOf_baseQ, zero_smul]
  · -- βc at the base point
    funext i
    show G.nu (lg (sOf q₀)) (vc q₀) (Wc T hn J G q₀ (u q₀)) i = _
    rw [hu0]
    simp only [FocalChart.nu, hq₀, sOf_baseQ, lg_zero, zero_mul, add_zero]
    have hWc0 : Wc T hn J G (G16.baseQ vt) x₀ = ∑ l, b₀ l • U l := by
      simp only [Wc, zOf_base, hU, U0, hx₀]
    rw [hWc0, hlsW, hb₀]
    simp only [Pi.smul_apply, smul_eq_mul, us, hR, map_sub, listSum_Aq_base T hn vt, S3.listSum_eOf hn,
      Pi.add_apply]
    have hp0 : pu G z₀ i = -Rsp.F i v₁ := hG.2.2.2.2.1 v₁ hv₁ρ i
    rw [hp0, ← hv₁]
    field_simp
    have hA := listSum_Aq_base T hn vt i
    rw [← hq₀] at hA
    rw [hA]
    ring
  · -- the main conditions
    intro q hq hs0
    obtain ⟨hWq, hP⟩ := hSp q hq.2
    have hs : ‖sOf q‖ < 1 / 2 := hWq.1
    have hsol' := hsol q hq.1
    have h1 := congrArg Prod.fst hsol'
    have h2 := congrArg Prod.snd hsol'
    simp only [Psi, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hls : ∀ l, listSum l (u q).1 = 0 := fun l => congrFun h2 l
    have ht : lg (sOf q) ≠ 0 := lg_ne_zero (by linarith) hs0
    have hvE : vc q ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
      Submodule.add_mem _ (piQ_mem q) (Submodule.smul_mem _ _ ((Submodule.mem_iInf _).2 fun l => hls l))
    obtain ⟨hPt, -, hker, -⟩ := hP ht hvE
    refine ⟨hPt, ?_, ?_, ?_⟩
    · -- kernel
      show T.Lt (lg (sOf q)) (G.y (lg (sOf q)) (vc q)) *ᵥ (sOf q • Wc T hn J G q (u q)) = 0
      have hk : ∀ l, T.Lt (lg (sOf q)) (G.y (lg (sOf q)) (vc q)) *ᵥ uz T hn J (pu G) (zOf q (u q)) l = 0 :=
        fun l => (mem_Kker_iff G T _ _ _).2 (hker l)
      simp only [Wc, Matrix.mulVec_smul, Matrix.mulVec_sum, hk, smul_zero, Finset.sum_const_zero]
    · -- the polar point
      intro a
      show G16.polarPt q (some a) = G16.Zt T (lg (sOf q)) (G.y (lg (sOf q)) (vc q) + wc q) a
      have h1a := congrFun h1 a
      simp only [Aq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1a
      have hsh := s_hS (s := sOf q) hs0
      have hsg := s_gS (bOf T a) (s := sOf q) hs0
      have key : G.y (lg (sOf q)) (vc q) a + wc q a =
          ex (bOf T a) (sOf q) * (piQ q a + sOf q * eOf (tOf q) a) := by
        have hy : G.y (lg (sOf q)) (vc q) a = piQ q a + sOf q * (u q).1 a +
            lg (sOf q) * eOf (pu G (zOf q (u q))) a := by
          simp only [FocalChart.y, hvc, zOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rfl
        rw [hy]
        simp only [hwc, Pi.smul_apply, smul_eq_mul]
        linear_combination (-sOf q) * h1a + piQ q a * hsg - eOf (pu G (zOf q (u q))) a * hsh
      rw [polarPt_some, G16.Zt, Pi.add_apply, key, ex, ← mul_assoc, ← Complex.exp_add]
      rw [show lg (sOf q) * ((T.startOf a : ℝ) : ℂ) + -lg (sOf q) * bOf T a = 0 by simp only [bOf]; ring,
        Complex.exp_zero, one_mul]
    · intro i
      exact congrFun (nu_smul _ _ _ _) i

end S3.CZ
