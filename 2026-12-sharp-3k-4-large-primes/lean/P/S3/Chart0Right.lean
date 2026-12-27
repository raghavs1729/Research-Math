import P.S3.Chart0Main

/-!
# S3/Chart0Right — the right inverse of the graph parameter at fixed `s` (for `ChartNearZeroR`)

For `q` with `s ≠ 0` and `b = b̃(q)` fixed: `X(v') = Z_t(y(t, v') + s Σ_l b_l U_l(t, v'))` (`Xr`), and `q'(v')`
(`Qr`) = (the same `s`, `v`-part `vOf q + π X(v') − πv`, `t`-part `us(X(v'))/s`). Then the polar point of `q'(v')`
is `X(v')` (`polarPt_Qr`), `((v' − π v')/s, b)` solves the equation at `q'(v')` (`Psi_Qr`), `q'(vc q) = q`
(`Qr_self`), and uniqueness in the implicit function theorem gives `vc(q'(v')) = v'` (`rightInv_of`).
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ}

/-! ## the projection `π x = x − e(us x)` -/

def projP (x : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ := x - eOf (us x)

theorem eOf_add (p r : Fin 3 → ℂ) : (eOf (p + r) : Idx m₁ m₂ m₃ → ℂ) = eOf p + eOf r := by
  simp only [eOf, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem eOf_smul (c : ℂ) (p : Fin 3 → ℂ) : (eOf (c • p) : Idx m₁ m₂ m₃ → ℂ) = c • eOf p := by
  simp only [eOf, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem eOf_zero : (eOf (0 : Fin 3 → ℂ) : Idx m₁ m₂ m₃ → ℂ) = 0 := by simp [eOf]

theorem us_add (x y : Idx m₁ m₂ m₃ → ℂ) : us (x + y) = us x + us y := by funext l; simp [us, map_add]

theorem us_sub (x y : Idx m₁ m₂ m₃ → ℂ) : us (x - y) = us x - us y := by funext l; simp [us, map_sub]

theorem us_smul (c : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) : us (c • x) = c • us x := by funext l; simp [us, map_smul]

theorem us_eOf (hn : Nonempty3 m₁ m₂ m₃) (p : Fin 3 → ℂ) : us (eOf p : Idx m₁ m₂ m₃ → ℂ) = p := by
  funext l; exact S3.listSum_eOf hn p l

theorem us_projP (hn : Nonempty3 m₁ m₂ m₃) (x : Idx m₁ m₂ m₃ → ℂ) : us (projP x) = 0 := by
  rw [projP, us_sub, us_eOf hn, sub_self]

theorem projP_eq_self {x : Idx m₁ m₂ m₃ → ℂ} (h : us x = 0) : projP x = x := by
  rw [projP, h, eOf_zero, sub_zero]

theorem projP_add (hn : Nonempty3 m₁ m₂ m₃) (x y : Idx m₁ m₂ m₃ → ℂ) : projP (x + y) = projP x + projP y := by
  simp only [projP, us_add, eOf_add]; abel

theorem projP_sub (hn : Nonempty3 m₁ m₂ m₃) (x y : Idx m₁ m₂ m₃ → ℂ) : projP (x - y) = projP x - projP y := by
  simp only [projP, us_sub]
  rw [show eOf (us x - us y) = (eOf (us x) - eOf (us y) : Idx m₁ m₂ m₃ → ℂ) by
    rw [sub_eq_add_neg, eOf_add, show -us y = (-1 : ℂ) • us y by simp, eOf_smul]; simp [sub_eq_add_neg]]
  abel

theorem projP_eOf (hn : Nonempty3 m₁ m₂ m₃) (p : Fin 3 → ℂ) : projP (eOf p : Idx m₁ m₂ m₃ → ℂ) = 0 := by
  rw [projP, us_eOf hn, sub_self]

theorem piQ_eq (q : QS m₁ m₂ m₃) : piQ q = projP (vOf q) := by
  funext a
  simp only [piQ, projP, Pi.sub_apply, eOf_apply, us]

theorem us_piQ (hn : Nonempty3 m₁ m₂ m₃) (q : QS m₁ m₂ m₃) : us (piQ q) = 0 := by
  rw [piQ_eq, us_projP hn]

theorem projP_piQ (hn : Nonempty3 m₁ m₂ m₃) (q : QS m₁ m₂ m₃) : projP (piQ q) = piQ q :=
  projP_eq_self (us_piQ hn q)

/-! ## the recomputed polar coordinates -/

variable (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)

/-- `X(v') = Z_t (y(t, v') + s Σ b_l U_l(t, v'))` -/
def Xr (s : ℂ) (b : Fin 3 → ℂ) (v' : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => Complex.exp (lg s * bOf T a) *
    (G.y (lg s) v' a + s * (∑ l, b l • uz T hn J (pu G) (lg s, v') l) a)

/-- the recomputed polar coordinates `q'(v')` -/
def Qr (q : QS m₁ m₂ m₃) (b : Fin 3 → ℂ) (v' : Idx m₁ m₂ m₃ → ℂ) : QS m₁ m₂ m₃ := fun o =>
  Option.elim o (sOf q) (Sum.elim (fun a => vOf q a + (projP (Xr T hn J G (sOf q) b v') a - piQ q a))
    (fun l => listSum l (Xr T hn J G (sOf q) b v') / sOf q))

/-- the unknown at `q'(v')` -/
def xr (q : QS m₁ m₂ m₃) (b : Fin 3 → ℂ) (v' : Idx m₁ m₂ m₃ → ℂ) : XS m₁ m₂ m₃ :=
  ((sOf q)⁻¹ • (v' - piQ (Qr T hn J G q b v')), b)

variable {T hn J G}

theorem sOf_Qr (q : QS m₁ m₂ m₃) (b : Fin 3 → ℂ) (v' : Idx m₁ m₂ m₃ → ℂ) :
    sOf (Qr T hn J G q b v') = sOf q := rfl

theorem piQ_Qr (q : QS m₁ m₂ m₃) (b : Fin 3 → ℂ) (v' : Idx m₁ m₂ m₃ → ℂ) :
    piQ (Qr T hn J G q b v') = projP (Xr T hn J G (sOf q) b v') := by
  have e : vOf (Qr T hn J G q b v') = vOf q + (projP (Xr T hn J G (sOf q) b v') - piQ q) := rfl
  rw [piQ_eq, e, projP_add hn, projP_sub hn, ← piQ_eq, projP_piQ hn,
    projP_eq_self (us_projP hn _)]
  abel

theorem polarPt_Qr {q : QS m₁ m₂ m₃} (hs : sOf q ≠ 0) (b : Fin 3 → ℂ) (v' : Idx m₁ m₂ m₃ → ℂ)
    (a : Idx m₁ m₂ m₃) : G16.polarPt (Qr T hn J G q b v') (some a) = Xr T hn J G (sOf q) b v' a := by
  rw [polarPt_some, piQ_Qr, sOf_Qr, eOf_apply]
  simp only [projP, Pi.sub_apply, eOf_apply, us]
  have : tOf (Qr T hn J G q b v') (listOf a) = listSum (listOf a) (Xr T hn J G (sOf q) b v') / sOf q := rfl
  rw [this]
  field_simp
  ring

theorem zOf_Qr {q : QS m₁ m₂ m₃} (hs : sOf q ≠ 0) (b : Fin 3 → ℂ) (v' : Idx m₁ m₂ m₃ → ℂ) :
    zOf (Qr T hn J G q b v') (xr T hn J G q b v') = (lg (sOf q), v') := by
  simp only [zOf, sOf_Qr, xr, smul_smul, mul_inv_cancel₀ hs, one_smul, add_sub_cancel]

theorem Psi_Qr {q : QS m₁ m₂ m₃} (hs : sOf q ≠ 0) (b : Fin 3 → ℂ) {v' : Idx m₁ m₂ m₃ → ℂ}
    (hv' : us v' = 0) : Psi T hn J G (Qr T hn J G q b v', xr T hn J G q b v') = 0 := by
  refine Prod.ext ?_ ?_
  · funext a
    simp only [Psi, Wc, zOf_Qr hs, sOf_Qr, Prod.fst_zero, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hP := polarPt_Qr (T := T) (hn := hn) (J := J) (G := G) hs b v' a
    rw [polarPt_some, sOf_Qr] at hP
    have hsh := s_hS hs
    have hsg := s_gS (bOf T a) hs
    have hexp : Complex.exp (lg (sOf q) * bOf T a) * ex (bOf T a) (sOf q) = 1 := by
      rw [ex, ← Complex.exp_add, show lg (sOf q) * bOf T a + -lg (sOf q) * bOf T a = 0 by ring,
        Complex.exp_zero]
    simp only [Xr, FocalChart.y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hP
    simp only [Aq, sOf_Qr, xr, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have key : sOf q * (piQ (Qr T hn J G q b v') a * gS (bOf T a) (sOf q) +
        eOf (tOf (Qr T hn J G q b v')) a * ex (bOf T a) (sOf q) -
        (sOf q)⁻¹ * (v' a - piQ (Qr T hn J G q b v') a) -
        hS (sOf q) * eOf (pu G (lg (sOf q), v')) a - ∑ l, b l * uz T hn J (pu G) (lg (sOf q), v') l a) = 0 := by
      have e1 : sOf q * ((sOf q)⁻¹ * (v' a - piQ (Qr T hn J G q b v') a)) =
          v' a - piQ (Qr T hn J G q b v') a := by field_simp
      have e2 : (∑ l, G.p (lg (sOf q)) v' l • (eVec l : Idx m₁ m₂ m₃ → ℂ)) a = eOf (pu G (lg (sOf q), v')) a := rfl
      rw [Finset.sum_apply] at e2
      simp only [Pi.smul_apply, smul_eq_mul] at e2
      rw [e2] at hP
      linear_combination piQ (Qr T hn J G q b v') a * hsg - e1 - eOf (pu G (lg (sOf q), v')) a * hsh +
        ex (bOf T a) (sOf q) * hP +
        (v' a + lg (sOf q) * eOf (pu G (lg (sOf q), v')) a +
          sOf q * ∑ l, b l * uz T hn J (pu G) (lg (sOf q), v') l a) * hexp
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h hs
    · rw [← h]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · funext l
    simp only [Psi, xr, Prod.snd_zero, Pi.zero_apply, map_smul, map_sub, smul_eq_mul]
    have h1 : listSum l v' = 0 := congrFun hv' l
    have h2 : listSum l (piQ (Qr T hn J G q b v')) = 0 := congrFun (us_piQ hn _) l
    rw [h1, h2, sub_zero, mul_zero]

/-- at `v' = vc q` the recomputed coordinates are `q` -/
theorem Qr_self {q : QS m₁ m₂ m₃} (hs : sOf q ≠ 0) (b : Fin 3 → ℂ) (v : Idx m₁ m₂ m₃ → ℂ)
    (hpol : ∀ a, G16.polarPt q (some a) = Xr T hn J G (sOf q) b v a) : Qr T hn J G q b v = q := by
  have hX : Xr T hn J G (sOf q) b v = piQ q + sOf q • eOf (tOf q) := by
    funext a; rw [← hpol a, polarPt_some]; rfl
  have hπ : projP (Xr T hn J G (sOf q) b v) = piQ q := by
    rw [hX, projP_add hn, projP_piQ hn, show sOf q • (eOf (tOf q) : Idx m₁ m₂ m₃ → ℂ) = eOf (sOf q • tOf q) from
      (eOf_smul _ _).symm, projP_eOf hn, add_zero]
  have hu : us (Xr T hn J G (sOf q) b v) = sOf q • tOf q := by
    rw [hX, us_add, us_piQ hn, zero_add, us_smul, us_eOf hn]
  funext o
  rcases o with _ | a | l
  · rfl
  · show vOf q a + (projP (Xr T hn J G (sOf q) b v) a - piQ q a) = q (some (Sum.inl a))
    rw [hπ, sub_self, add_zero]; rfl
  · show listSum l (Xr T hn J G (sOf q) b v) / sOf q = q (some (Sum.inr l))
    have := congrFun hu l
    simp only [us, Pi.smul_apply, smul_eq_mul] at this
    rw [this]; field_simp; rfl

/-! ## differentiability in `v'` -/

variable {Rsp : SeparatedResponse m₁ m₂ m₃}

theorem differentiableAt_Xr (hG : IsFocalChart T Rsp G) (s : ℂ) (b : Fin 3 → ℂ) {v' : Idx m₁ m₂ m₃ → ℂ}
    (hv' : (lg s, v') ∈ box G) : DifferentiableAt ℂ (Xr T hn J G s b) v' := by
  have hz : DifferentiableAt ℂ (fun v : Idx m₁ m₂ m₃ → ℂ => (lg s, v)) v' :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hp : DifferentiableAt ℂ (fun v : Idx m₁ m₂ m₃ → ℂ => pu G (lg s, v)) v' :=
    DifferentiableAt.comp (g := pu G) (f := fun v : Idx m₁ m₂ m₃ → ℂ => (lg s, v)) v'
      (differentiableAt_pu hG hv') hz
  have hu : ∀ l, DifferentiableAt ℂ (fun v : Idx m₁ m₂ m₃ → ℂ => uz T hn J (pu G) (lg s, v) l) v' := fun l =>
    DifferentiableAt.comp (g := fun z => uz T hn J (pu G) z l) (f := fun v : Idx m₁ m₂ m₃ → ℂ => (lg s, v)) v'
      (differentiableAt_uz hn J hG hv' l) hz
  rw [differentiableAt_pi]
  intro a
  simp only [Xr, FocalChart.y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have d1 : DifferentiableAt ℂ (fun v : Idx m₁ m₂ m₃ → ℂ => v a) v' := differentiableAt_pi.1 differentiableAt_id a
  have d2 : DifferentiableAt ℂ (fun v : Idx m₁ m₂ m₃ → ℂ =>
      ∑ l, G.p (lg s) v l * (eVec l : Idx m₁ m₂ m₃ → ℂ) a) v' :=
    DifferentiableAt.fun_sum fun l _ => (differentiableAt_pi.1 hp l).mul_const _
  have d3 : DifferentiableAt ℂ (fun v : Idx m₁ m₂ m₃ → ℂ =>
      ∑ l, b l * uz T hn J (pu G) (lg s, v) l a) v' :=
    DifferentiableAt.fun_sum fun l _ => (differentiableAt_const _).mul (differentiableAt_pi.1 (hu l) a)
  exact (differentiableAt_const _).mul ((d1.add ((differentiableAt_const _).mul d2)).add
    ((differentiableAt_const _).mul d3))

theorem differentiableAt_Qr (hG : IsFocalChart T Rsp G) (q : QS m₁ m₂ m₃) (b : Fin 3 → ℂ)
    {v' : Idx m₁ m₂ m₃ → ℂ} (hv' : (lg (sOf q), v') ∈ box G) :
    DifferentiableAt ℂ (Qr T hn J G q b) v' := by
  have hX := differentiableAt_Xr (hn := hn) (J := J) hG (sOf q) b hv'
  have hls : ∀ l, DifferentiableAt ℂ (fun v => listSum l (Xr T hn J G (sOf q) b v)) v' := fun l =>
    (LinearMap.toContinuousLinearMap (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)).differentiableAt.comp v' hX
  rw [differentiableAt_pi]
  intro o
  rcases o with _ | a | l
  · exact differentiableAt_const _
  · show DifferentiableAt ℂ (fun v => vOf q a + (projP (Xr T hn J G (sOf q) b v) a - piQ q a)) v'
    simp only [projP, Pi.sub_apply, eOf_apply, us]
    exact (differentiableAt_const _).add ((((differentiableAt_pi.1 hX a).sub
      ((hls _).mul_const _))).sub (differentiableAt_const _))
  · show DifferentiableAt ℂ (fun v => listSum l (Xr T hn J G (sOf q) b v) / sOf q) v'
    simpa [div_eq_mul_inv] using (hls l).mul_const (sOf q)⁻¹

theorem differentiableAt_xr (hG : IsFocalChart T Rsp G) (q : QS m₁ m₂ m₃) (b : Fin 3 → ℂ)
    {v' : Idx m₁ m₂ m₃ → ℂ} (hv' : (lg (sOf q), v') ∈ box G) :
    DifferentiableAt ℂ (xr T hn J G q b) v' := by
  refine DifferentiableAt.prodMk ?_ (differentiableAt_const _)
  exact (differentiableAt_id.sub ((differentiable_piQ.differentiableAt).comp v'
    (differentiableAt_Qr (hn := hn) (J := J) hG q b hv'))).const_smul ((sOf q)⁻¹ : ℂ)

/-! ## the right inverse -/

/-- **the right inverse at fixed `s`**, from the uniqueness of the implicit function -/
theorem rightInv_of (hG : IsFocalChart T Rsp G) {Sφ : Set (QS m₁ m₂ m₃ × XS m₁ m₂ m₃)} {O : Set (QS m₁ m₂ m₃)}
    {u : QS m₁ m₂ m₃ → XS m₁ m₂ m₃} (hO : IsOpen O) (hSφ : IsOpen Sφ)
    (hOW : ∀ q ∈ O, (q, u q) ∈ W G) (hOS : ∀ q ∈ O, (q, u q) ∈ Sφ)
    (huniq : ∀ p ∈ O, ∀ x, (p, x) ∈ Sφ → Psi T hn J G (p, x) = 0 → x = u p)
    (hpolar : ∀ q ∈ O, q none ≠ 0 → ∀ a, G16.polarPt q (some a) =
      Xr T hn J G (sOf q) (u q).2 (zOf q (u q)).2 a) :
    G16.RightInvAt O (fun q => (zOf q (u q)).2) := by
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
    hQself, fun v hv hls => ⟨(hball v hv).1, rfl, ?_⟩⟩
  have hus : us v = 0 := funext hls
  have hu := huniq _ (hball v hv).1 _ (hball v hv).2.1 (Psi_Qr hs b hus)
  show (zOf (Qr T hn J G q b v) (u (Qr T hn J G q b v))).2 = v
  rw [← hu, zOf_Qr hs]

end S3.CZ
