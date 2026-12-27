import P.S3.Chart0MainR

/-!
# S3/Chart0RightS — the right inverse keeps the list sums of the `v`-part (`RightInvAtS`)

`RightInvAtS` (P/S45/Pt3GraphR.lean, copied verbatim under this namespace) adds to
`RightInvAt` that `q'(v')` has the same list sums of its `v`-part as `q`. The recomputed coordinates `Qr` have
`v`-part `vOf q + (π X − πv)`, and both `π X` and `πv` have zero list sums (`listSum_vOf_Qr`). Hence
**`chartNearZeroRS_of`**: `ChartNearZeroRS T Rsp G` (`ChartNearZeroR` with `RightInvAtS`) from `Nonempty3` and
`IsFocalChart`.
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ}

/-- `RightInvAtS`, verbatim -/
def RightInvAtS (N : Set (SV m₁ m₂ m₃ → ℂ)) (vc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ q ∈ N, q none ≠ 0 → ∃ ε > 0, ∃ q' : (Idx m₁ m₂ m₃ → ℂ) → SV m₁ m₂ m₃ → ℂ,
    DifferentiableOn ℂ q' (Metric.ball (vc q) ε) ∧ q' (vc q) = q ∧
    ∀ v' ∈ Metric.ball (vc q) ε, (∀ l, listSum l v' = 0) → q' v' ∈ N ∧ q' v' none = q none ∧ vc (q' v') = v' ∧
      ∀ l, listSum l (fun b => q' v' (some (Sum.inl b))) = listSum l (fun b => q (some (Sum.inl b)))

/-- `ChartNearZeroR` with `RightInvAtS` in place of `RightInvAt` -/
def ChartNearZeroRS (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖G16.wOf vt - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (G16.baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ,
        ∃ βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧ ContinuousOn βc N ∧
        vc (G16.baseQ vt) = G16.wOf vt ∧ wc (G16.baseQ vt) = 0 ∧
        βc (G16.baseQ vt) = G16.pOf T vt + (fun l => Rsp.F l (G16.wOf vt)) ∧
        RightInvAtS N vc ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, G16.polarPt q (some a) =
            G16.Zt T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          ∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i = q none * βc q i

theorem ChartNearZeroRS.toChartNearZeroR {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (h : ChartNearZeroRS T Rsp G) : G16.ChartNearZeroR T Rsp G := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun vt hvt hρ => ?_⟩
  obtain ⟨N, hN, vc, wc, βc, h1, h2, h3, h4, h5, h6, hR, h7⟩ := h vt hvt hρ
  refine ⟨N, hN, vc, wc, βc, h1, h2, h3, h4, h5, h6, fun q hq hs => ?_, h7⟩
  obtain ⟨ε, hε, q', a1, a2, a3⟩ := hR q hq hs
  exact ⟨ε, hε, q', a1, a2, fun v' hv' hz => ⟨(a3 v' hv' hz).1, (a3 v' hv' hz).2.1, (a3 v' hv' hz).2.2.1⟩⟩

variable {T : Trio m₁ m₂ m₃} {hn : Nonempty3 m₁ m₂ m₃} {J : Finset (Idx m₁ m₂ m₃)} {G : FocalChart m₁ m₂ m₃}

theorem listSum_vOf_Qr (q : QS m₁ m₂ m₃) (b : Fin 3 → ℂ) (v' : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) :
    listSum l (fun x => Qr T hn J G q b v' (some (Sum.inl x))) = listSum l (fun x => q (some (Sum.inl x))) := by
  have e : (fun x => Qr T hn J G q b v' (some (Sum.inl x))) =
      vOf q + (projP (Xr T hn J G (sOf q) b v') - piQ q) := rfl
  have h1 : listSum l (projP (Xr T hn J G (sOf q) b v')) = 0 := congrFun (us_projP hn _) l
  have h2 : listSum l (piQ q) = 0 := congrFun (us_piQ hn q) l
  rw [e, map_add, map_sub, h1, h2, sub_zero, add_zero]
  rfl

variable {Rsp : SeparatedResponse m₁ m₂ m₃}

/-- **the right inverse at fixed `s`, keeping the list sums of the `v`-part**, from the uniqueness of the implicit function -/
theorem rightInvS_of (hG : IsFocalChart T Rsp G) {Sφ : Set (QS m₁ m₂ m₃ × XS m₁ m₂ m₃)} {O : Set (QS m₁ m₂ m₃)}
    {u : QS m₁ m₂ m₃ → XS m₁ m₂ m₃} (hO : IsOpen O) (hSφ : IsOpen Sφ)
    (hOW : ∀ q ∈ O, (q, u q) ∈ W G) (hOS : ∀ q ∈ O, (q, u q) ∈ Sφ)
    (huniq : ∀ p ∈ O, ∀ x, (p, x) ∈ Sφ → Psi T hn J G (p, x) = 0 → x = u p)
    (hpolar : ∀ q ∈ O, q none ≠ 0 → ∀ a, G16.polarPt q (some a) =
      Xr T hn J G (sOf q) (u q).2 (zOf q (u q)).2 a) :
    RightInvAtS O (fun q => (zOf q (u q)).2) := by
  intro q hq hs0
  have hs : sOf q ≠ 0 := hs0
  set b := (u q).2 with hb
  set vq := (zOf q (u q)).2 with hvq
  have hWq := hOW q hq
  have hbox : (lg (sOf q), vq) ∈ box G := hWq.2
  set B : Set (Idx m₁ m₂ m₃ → ℂ) := (fun v => (lg (sOf q), v)) ⁻¹' box G with hB
  have hBo : IsOpen B := (isOpen_box G).preimage (continuous_const.prodMk continuous_id)
  have hQself : Qr T hn J G q b vq = q := Qr_self hs b vq (hpolar q hq hs0)
  have hxself : xr T hn J G q b vq = u q := by
    refine Prod.ext ?_ rfl
    show (sOf q)⁻¹ • (vq - piQ (Qr T hn J G q b vq)) = (u q).1
    rw [hQself, hvq]
    simp only [zOf, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hcQ : ContinuousAt (Qr T hn J G q b) vq := (differentiableAt_Qr hG q b hbox).continuousAt
  have hcx : ContinuousAt (fun v => (Qr T hn J G q b v, xr T hn J G q b v)) vq :=
    hcQ.prodMk (differentiableAt_xr hG q b hbox).continuousAt
  have e1 : ∀ᶠ v in 𝓝 vq, Qr T hn J G q b v ∈ O := by
    have := hcQ.tendsto; rw [hQself] at this; exact this (hO.mem_nhds hq)
  have e2 : ∀ᶠ v in 𝓝 vq, (Qr T hn J G q b v, xr T hn J G q b v) ∈ Sφ := by
    have := hcx.tendsto; rw [hQself, hxself] at this; exact this (hSφ.mem_nhds (hOS q hq))
  have e3 : ∀ᶠ v in 𝓝 vq, v ∈ B := hBo.mem_nhds hbox
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  refine ⟨ε, hε, Qr T hn J G q b, fun v hv => (differentiableAt_Qr hG q b (hball v hv).2.2).differentiableWithinAt,
    hQself, fun v hv hls => ⟨(hball v hv).1, rfl, ?_, fun l => listSum_vOf_Qr q b v l⟩⟩
  have hus : us v = 0 := funext hls
  have hu := huniq _ (hball v hv).1 _ (hball v hv).2.1 (Psi_Qr hs b hus)
  show (zOf (Qr T hn J G q b v) (u (Qr T hn J G q b v))).2 = v
  rw [← hu, zOf_Qr hs]

end S3.CZ

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- **`ChartNearZeroRS` (with the right inverse at fixed `s`), corrected: for every focal chart** -/
theorem chartNearZeroRS_of (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) : ChartNearZeroRS T Rsp G := by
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
  obtain ⟨N, hN, u, hdu, hu0, hsol, Sφ, hSφo, hSφmem, huniq⟩ := implicit_holo_uniq (isOpen_W G) hdiff h₀ hz hinj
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
  obtain ⟨O, hOsub, hOo, hq₀O⟩ := mem_nhds_iff.1 (inter_mem hN hS)
  -- the solution
  set vc : QS m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun q => (zOf q (u q)).2 with hvc
  set wc : QS m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun q => sOf q • Wc T hn J G q (u q) with hwc
  set βc : QS m₁ m₂ m₃ → Fin 3 → ℂ := fun q => G.nu (lg (sOf q)) (vc q) (Wc T hn J G q (u q)) with hβc
  have hdu' : ∀ q ∈ O, DifferentiableWithinAt ℂ (fun q => (q, u q)) (O) q := fun q hq =>
    differentiableWithinAt_id.prodMk ((hdu q (hOsub hq).1).mono fun x hx => (hOsub hx).1)
  have hmain : ∀ q ∈ O, q none ≠ 0 →
      G.Pt (Complex.log (1 + q none)) (vc q) ∧ wc q ∈ G.Kker T (Complex.log (1 + q none)) (vc q) ∧
      (∀ a, G16.polarPt q (some a) =
        G16.Zt T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
      ∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i = q none * βc q i := by
    intro q hq hs0
    obtain ⟨hWq, hP⟩ := hSp q (hOsub hq).2
    have hs : ‖sOf q‖ < 1 / 2 := hWq.1
    have hsol' := hsol q (hOsub hq).1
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

  refine ⟨O, hOo.mem_nhds hq₀O, vc, wc, βc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- vc holomorphic
    intro q hq
    have hWq := (hSp q (hOsub hq).2).1
    have hg : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => (zOf qx.1 qx.2).2) (q, u q) :=
      (differentiableAt_zOf hWq.1).snd
    exact DifferentiableAt.comp_differentiableWithinAt (g := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => (zOf qx.1 qx.2).2)
      (f := fun q => (q, u q)) q hg (hdu' q hq)
  · -- wc holomorphic
    intro q hq
    have hWq := (hSp q (hOsub hq).2).1
    have hg : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => sOf qx.1 • Wc T hn J G qx.1 qx.2)
        (q, u q) := (differentiable_sOf _).smul (differentiableAt_Wc hn J hG hWq)
    exact DifferentiableAt.comp_differentiableWithinAt
      (g := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => sOf qx.1 • Wc T hn J G qx.1 qx.2)
      (f := fun q => (q, u q)) q hg (hdu' q hq)
  · -- βc continuous
    refine continuousOn_pi.2 fun i => ?_
    intro q hq
    have hWq := (hSp q (hOsub hq).2).1
    have hcW : ContinuousWithinAt (fun q => Wc T hn J G q (u q)) (O) q :=
      (DifferentiableAt.comp_differentiableWithinAt
        (g := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => Wc T hn J G qx.1 qx.2)
        (f := fun q => (q, u q)) q (differentiableAt_Wc hn J hG hWq) (hdu' q hq)).continuousWithinAt
    have hcz : ContinuousWithinAt (fun q => zOf q (u q)) (O) q :=
      (DifferentiableAt.comp_differentiableWithinAt
        (g := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => zOf qx.1 qx.2)
        (f := fun q => (q, u q)) q (differentiableAt_zOf hWq.1) (hdu' q hq)).continuousWithinAt
    have hmaps : MapsTo (fun q => zOf q (u q)) (O) (box G) := fun q' hq' => (hSp q' (hOsub hq').2).1.2
    have hcF : ContinuousWithinAt (fun q => fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 i)
        (zOf q (u q))) (O) q :=
      ContinuousWithinAt.comp (g := fun z => fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 i) z)
        (f := fun q => zOf q (u q)) (continuousOn_fderiv_p hG i _ hWq.2) hcz hmaps
    have e : ∀ q' ∈ O, βc q' i = listSum i (Wc T hn J G q' (u q')) + lg (sOf q') *
        (-((fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 i) (zOf q' (u q'))).comp
          (ContinuousLinearMap.inr ℂ ℂ (Idx m₁ m₂ m₃ → ℂ)))) (FocalChart.projL i (Wc T hn J G q' (u q'))) := by
      intro q' hq'
      simp only [hβc, FocalChart.nu]
      rw [show G.dG (lg (sOf q')) (vc q') i = G.dG (zOf q' (u q')).1 (zOf q' (u q')).2 i from rfl,
        dG_eq hG (hSp q' (hOsub hq').2).1.2 i]
    refine ContinuousWithinAt.congr ?_ e (e q hq)
    have hs : ContinuousWithinAt (fun q : QS m₁ m₂ m₃ => lg (sOf q)) (O) q :=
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
  · -- the right inverse
    refine rightInvS_of hG hOo hSφo (fun q hq => (hSp q (hOsub hq).2).1) (fun q hq => hSφmem q (hOsub hq).1)
      (fun p hp => huniq p (hOsub hp).1) (fun q hq hs0 a => ?_)
    rw [(hmain q hq hs0).2.2.1 a]
    rfl
  · exact hmain

end S3.CZ
