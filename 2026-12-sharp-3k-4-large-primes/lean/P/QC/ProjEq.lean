import P.S3.ProjEqProof

/-!
# QC/ProjEq — projected equations (B3.8) for a trio (Q20)

The section 3 block (`P/S3/ProjNonzero`, `ProjRank`, `ProjEqProof`) proves B3.8
for a `MatchedMinimum`. Its proofs use of the matched minimum only the trio, `Nonempty3` and the unitary
rank bound in the form `2r ≤ 2k + 2` (`hU MM`). The four theorems are copied here with
`(hU : UnitaryRankBound) (MM : MatchedMinimum …)` replaced by `(T : Trio …) (hn : Nonempty3 …)
(hbound : twoR T ≤ twoK T + 2)`, `MM.T` by `T`, `hU MM` by `hbound`, and the suffix `_t`; nothing else
changed.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- **the normal structure near a generic base point of a focal chart** -/
theorem exists_graphNormal_t (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hbound : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hb4 : bDs T ≤ bEs T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) :
    ∃ (J : Finset (Idx m₁ m₂ m₃)) (v₁ : Idx m₁ m₂ m₃ → ℂ) (δ : ℝ), 0 < δ ∧
      v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ ‖v₁ - G.v₀‖ < G.ρ ∧
      ∀ t v, t ≠ 0 → ‖t‖ < δ → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₁‖ < δ →
        GraphNormal T hn J (fun tv => G.p tv.1 tv.2) (t, v) := by
  obtain ⟨hv₀, hε, hρ, hhol, hp0, hrk, -⟩ := hG
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := exists_generic_J T hn
  obtain ⟨f, hf, hfA⟩ := exists_bE_minor hn T hJ hcard hc₁ hc₁A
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
  have hopen : IsOpen (Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hmem : ((0 : ℂ), v₁) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
    ⟨by simpa using hε, by simpa [dist_eq_norm] using hxv⟩
  have hbox : ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), z ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
    hopen.mem_nhds hmem
  have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ,
      DifferentiableAt ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) z := fun z hz =>
    (hhol z hz).differentiableAt (hopen.mem_nhds hz)
  have hloc := local_normal T hn hbound hb4 hJ hcard (hc₁A x hx1) l P Q coef r c hP hQ hmin
    (p := fun tv => G.p tv.1 tv.2) (hbox.mono hdiff) (hbox.mono fun z hz ht hE => by
      refine hrk z.1 z.2 (norm_pos_iff.2 ht) (by simpa using hz.1) hE (by simpa [dist_eq_norm] using hz.2))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hloc
  refine ⟨J, v₁, δ, hδ, hv₁, hxv, fun t v ht htδ hv hvδ => hball ?_ ht hv⟩
  rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]; exact ⟨htδ, hvδ⟩

/-- **a nonzero polynomial in `z, x_l` vanishes on the graph points** -/
theorem exists_projPoly_t (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hbound : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hb4 : bDs T ≤ bEs T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (l : Fin 3) :
    ∃ q : MvPolynomial (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ℂ, q ≠ 0 ∧
      rename Subtype.val q ∈ vanishingIdeal ℂ (gPts T G) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨J, v₁, δ, hδ0, hv₁, hv₁r, hGN⟩ := exists_graphNormal_t T hn hbound Rsp hb4 G hG
  obtain ⟨hv₀, hε, hρ, hhol, hp0, hrk, -⟩ := hG
  set I : Ideal (MvPolynomial (ZX m₁ m₂ m₃) ℂ) := vanishingIdeal ℂ (gPts T G)
  have hind : ∀ q : MvPolynomial (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ℂ, rename Subtype.val q ∈ I → q = 0 :=
    fun q hq => by_contra fun h => hcon q h hq
  have hgU := gPts_eq T hn G
  have hdU := differentiableOn_gMap T hn G hhol
  have hI : I.IsPrime := by
    show (vanishingIdeal ℂ (gPts T G)).IsPrime
    rw [hgU]
    exact vanishingIdeal_isPrime' (isOpen_gU hn G) (isPreconnected_gU hn G) (gU_nonempty hn G hv₀ hε hρ) hdU
  have hmemI : ∀ g, g ∈ I → ∀ q ∈ gU hn G, eval (gMap T hn G q) g = 0 := by
    intro g hg q hq
    have := (mem_vanishingIdeal_iff.1 hg) _ (show gMap T hn G q ∈ gPts T G by rw [hgU]; exact ⟨q, hq, rfl⟩)
    exact this
  -- the point attached to parameters
  have hpt : ∀ q : ℂ × (NRi hn → ℂ), gMap T hn G q =
      fun o => Option.elim o (Complex.exp q.1) (shV T q.1 (G.y q.1 (gE hn ℂ *ᵥ q.2))) := fun q => rfl
  -- rank at the graph points
  have hrkq : ∀ q ∈ gU hn G, ((omegaP T).map (eval (gMap T hn G q))).rank = twoK T := by
    intro q hq
    rw [hpt, map_eval_omegaP T (Complex.exp_ne_zero _), rank_smul_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _))]
    have h1 := hrk q.1 (gE hn ℂ *ᵥ q.2) hq.1 hq.2.1 (gE_mulVec_mem hn _) hq.2.2
    rw [← h1, Lt_eq_conj, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_shift T _),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_shift T _)]
    rfl
  have hrkF : ((omegaP T).map (psi I)).rank = twoK T := by
    have hne : (gPts T G).Nonempty := by
      rw [hgU]; obtain ⟨q, hq⟩ := gU_nonempty hn G hv₀ hε hρ; exact ⟨_, q, hq, rfl⟩
    refine vanishing_rank (omegaP T) hne fun x hx => ?_
    rw [hgU] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact hrkq q hq
  obtain ⟨r, c, hrc⟩ := Circle.GenRank.exists_submatrix_det_ne_zero ((omegaP T).map (psi I))
  have hδ : ((omegaP T).submatrix r c).det ∉ I := by
    rw [← psi_eq_zero_iff, ← det_map_psi]; exact hrc
  set γ : sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l → ℂ :=
    fun o => Option.elim o.1 0 (fun a => if a = rep hn l then 1 else 0)
  obtain ⟨b, a, hb, ha, hMK, hN⟩ := tangent_identity I (omegaP T) (omegaP_transpose T) r c hδ
    (by rw [Fintype.card_fin]) (sL l) hind γ
  -- a good parameter
  set P := b * ((omegaP T).submatrix r c).det
  have hP : P ∉ I := fun h => (hI.mem_or_mem h).elim hb hδ
  obtain ⟨q, hqU, hq1, hq2, hqP⟩ : ∃ q ∈ gU hn G, ‖q.1‖ < δ ∧ ‖gE hn ℂ *ᵥ q.2 - v₁‖ < δ ∧
      eval (gMap T hn G q) P ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hP
    set t₀ : ℝ := min δ G.ε / 2
    have hmin : 0 < min δ G.ε := lt_min hδ0 hε
    have ht₀ : 0 < t₀ := by positivity
    set q₀ : ℂ × (NRi hn → ℂ) := ((t₀ : ℂ), fun b => v₁ b.1)
    have hq₀v : gE hn ℂ *ᵥ q₀.2 = v₁ := gE_mulVec_restrict hn hv₁
    have hnt : ‖(q₀.1 : ℂ)‖ = t₀ := by simp [q₀, abs_of_pos ht₀]
    set W := {q : ℂ × (NRi hn → ℂ) | q ∈ gU hn G ∧ ‖q.1‖ < δ ∧ ‖gE hn ℂ *ᵥ q.2 - v₁‖ < δ}
    have hWo : IsOpen W := by
      have hc : Continuous fun q : ℂ × (NRi hn → ℂ) => gE hn ℂ *ᵥ q.2 :=
        continuous_const.matrix_mulVec continuous_snd
      exact (isOpen_gU hn G).inter ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt (hc.sub continuous_const).norm continuous_const))
    have hq₀ : q₀ ∈ W := by
      refine ⟨⟨by rw [hnt]; exact ht₀, by rw [hnt]; linarith [min_le_right δ G.ε, show t₀ = min δ G.ε / 2 from rfl], by rw [hq₀v]; exact hv₁r⟩,
        by rw [hnt]; linarith [min_le_left δ G.ε, show t₀ = min δ G.ε / 2 from rfl], by rw [hq₀v, sub_self, norm_zero]; exact hδ0⟩
    have hh : DifferentiableOn ℂ (fun q => eval (gMap T hn G q) P) (gU hn G) :=
      ((contDiff_eval 1 P).differentiable one_ne_zero).comp_differentiableOn hdU
    have hz := eqOn_zero' (isOpen_gU hn G) (isPreconnected_gU hn G) hh hq₀.1
      (Filter.eventually_of_mem (hWo.mem_nhds hq₀) fun q hq => hno q hq.1 hq.2.1 hq.2.2)
    rw [mem_vanishingIdeal_iff, hgU]
    rintro _ ⟨q, hq, rfl⟩
    exact hz q hq
  -- the data at the chosen point
  obtain ⟨t, w⟩ := q
  dsimp only at hq1 hq2 hqP
  set v := gE hn ℂ *ᵥ w
  have hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := gE_mulVec_mem hn w
  have ht : t ≠ 0 := norm_pos_iff.1 hqU.1
  have N := hGN t v ht hq1 hv hq2
  set y := G.y t v
  set zz := Complex.exp t
  have hzz : zz ≠ 0 := Complex.exp_ne_zero t
  set xs := shV T t y
  set pt : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o zz xs
  have hpt' : gMap T hn G (t, w) = pt := rfl
  rw [hpt'] at hqP
  set ev := eval pt
  have hev0 : ∀ g ∈ I, ev g = 0 := fun g hg => by
    have := hmemI g hg (t, w) hqU; rwa [hpt'] at this
  rw [map_mul] at hqP
  have hb0 : ev b ≠ 0 := left_ne_zero_of_mul hqP
  set Mp := (omegaP T).map ev
  have hMp : Mp = zz ^ Dexp T • contract (T.tauZ zz) xs := map_eval_omegaP T hzz xs
  have hδp : (Mp.submatrix r c).det ≠ 0 := by
    rw [show Mp.submatrix r c = ((omegaP T).submatrix r c).map ev from rfl, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact right_ne_zero_of_mul hqP
  set Kp := Claim4.blkK Mp r c
  have hKp : (Claim4.blkK (omegaP T) r c).map ev = Kp := Claim4.blkK_map ev _ r c
  -- the evaluated tangent identity
  set α : Idx m₁ m₂ m₃ → ℂ := fun u => ev (a (some u))
  have hNp : (∑ o, a o • (omegaP T).map (pderiv o)).map ev = zz ^ Dexp T • contract (T.tauZ zz) α := by
    have hanone : ev (a none) = 0 := by
      have h := hev0 _ (ha ⟨none, trivial⟩)
      rw [map_sub, map_mul] at h
      simpa [γ] using h
    ext i j
    rw [Matrix.map_apply, Matrix.sum_apply, map_sum, Fintype.sum_option, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, hanone, zero_mul, zero_add,
      pderiv_omegaP]
    show ∑ u, ev (a (some u)) * ev (tauP T u i j) = zz ^ Dexp T * ∑ u, α u * T.tauZ zz u i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := eval_tauP T hzz xs u i j
    rw [show ev (tauP T u i j) = zz ^ Dexp T * T.tauZ zz u i j from this]
    ring
  have hgram : Kpᵀ * (zz ^ Dexp T • contract (T.tauZ zz) α) * Kp = 0 := by
    rw [← hNp, ← hKp, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
    ext i j
    exact hev0 _ (hN i j)
  have hkill : ∀ h h' : Idx m₁ m₂ m₃ → ℂ, contract (T.tauZ zz) xs *ᵥ h = 0 →
      contract (T.tauZ zz) xs *ᵥ h' = 0 → tri (T.tauZ zz) α h h' = 0 := by
    intro h h' hh hh'
    have hk : ∀ h : Idx m₁ m₂ m₃ → ℂ, contract (T.tauZ zz) xs *ᵥ h = 0 → Kp *ᵥ h = (Mp.submatrix r c).det • h := by
      intro h hh
      refine Claim4.blkK_mulVec_of_ker ?_
      rw [hMp, smul_mulVec, hh, smul_zero]
    have h1 : (Kp *ᵥ h) ⬝ᵥ ((zz ^ Dexp T • contract (T.tauZ zz) α) *ᵥ (Kp *ᵥ h')) = 0 := by
      have e : (Kp *ᵥ h) ⬝ᵥ ((zz ^ Dexp T • contract (T.tauZ zz) α) *ᵥ (Kp *ᵥ h')) =
          h ⬝ᵥ ((Kpᵀ * (zz ^ Dexp T • contract (T.tauZ zz) α) * Kp) *ᵥ h') := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_mulVec h, Matrix.vecMul_transpose]
      rw [e, hgram]; simp
    rw [hk h hh, hk h' hh', smul_dotProduct, mulVec_smul, dotProduct_smul, smul_mulVec, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
    rw [tri_apply]
    have hd0 := hδp
    have hz0 := zpow_ne_zero (Dexp T) hzz
    simp only [mul_eq_zero, hd0, hz0, false_or] at h1
    exact h1
  -- transport to `L_t`
  set dv : Idx m₁ m₂ m₃ → ℂ := fun u => (shift T t u)⁻¹ * α u
  have hdv : shV T t dv = α := by
    funext u
    show shift T t u * ((shift T t u)⁻¹ * α u) = α u
    rw [← mul_assoc, mul_inv_cancel₀ (show shift T t u ≠ 0 from Complex.exp_ne_zero _), one_mul]
  have hA := alt3_tauExp T t
  have hker : ∀ k : Idx m₁ m₂ m₃ → ℂ, tri (T.tauExp t) y k = 0 → contract (T.tauZ zz) xs *ᵥ shV T t k = 0 := by
    intro k hk
    funext i
    obtain ⟨i', hi'⟩ := shV_surj T t (Pi.single i 1)
    have h1 : tri (T.tauExp t) y i' k = 0 := by rw [hA.h23, hk]; simp
    rw [tri_tauExp_eq, hi', tri_apply, single_one_dotProduct] at h1
    exact h1
  have hnrm : nrm (tri (T.tauExp t)) (uz T hn J (fun tv => G.p tv.1 tv.2) (t, v)) dv = 0 := by
    have hk : ∀ k k' : Idx m₁ m₂ m₃ → ℂ, tri (T.tauExp t) y k = 0 → tri (T.tauExp t) y k' = 0 →
        tri (T.tauExp t) dv k k' = 0 := fun k k' hk hk' => by
      rw [tri_tauExp_eq, hdv]; exact hkill _ _ (hker k hk) (hker k' hk')
    have hu := N.data.ker
    funext j
    fin_cases j
    · exact hk _ _ (hu 1) (hu 2)
    · exact hk _ _ (hu 2) (hu 0)
    · exact hk _ _ (hu 0) (hu 1)
  have hus := N.us_of_nrm T hn ht hnrm
  -- the list sums of `dv`
  have hα : ∀ u, listOf u = l → α u = (if u = rep hn l then 1 else 0) * ev b := by
    intro u hu
    have h := hev0 _ (ha ⟨some u, hu⟩)
    rw [map_sub, map_mul, eval_C, sub_eq_zero] at h
    exact h
  have hsum : us dv l = (shift T t (rep hn l))⁻¹ * ev b := by
    show ∑ u ∈ Finset.univ.filter (fun u => listOf u = l), (shift T t u)⁻¹ * α u = _
    rw [Finset.sum_eq_single (rep hn l)]
    · rw [hα _ (listOf_rep hn l), if_pos rfl, one_mul]
    · intro u hu hne
      rw [hα u (Finset.mem_filter.1 hu).2, if_neg hne, zero_mul, mul_zero]
    · intro h; exact (h (by simp [listOf_rep])).elim
  have hpiz : ∀ u, listOf u = l → piE dv u = 0 := by
    intro u hu
    rw [piE_apply, Pi.sub_apply]
    have he : (eOf (fun l => listSum l dv) : Idx m₁ m₂ m₃ → ℂ) u = if u = rep hn l then us dv l else 0 := by
      simp only [eOf, Finset.sum_apply, Pi.smul_apply, eVec_eq_single hn, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases h : u = rep hn l
      · rw [if_pos h, Finset.sum_eq_single l]
        · rw [if_pos h]; rfl
        · intro j _ hj; rw [if_neg (fun h' => hj (rep_injective hn (h'.symm.trans h)))]
        · simp
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun j _ => if_neg fun h' => h ?_
        have hj : j = l := by rw [← listOf_rep hn j, ← h', hu]
        rw [h', hj]
    rw [he]
    by_cases h : u = rep hn l
    · rw [if_pos h, hsum, h]
      show (shift T t (rep hn l))⁻¹ * α (rep hn l) - _ = 0
      rw [hα _ (listOf_rep hn l), if_pos rfl, one_mul, sub_self]
    · rw [if_neg h, sub_zero]
      simp only [dv, hα u hu, if_neg h, zero_mul, mul_zero]
  have hder := N.deriv T hn ht l (piE_mem hn dv) hpiz
  have h1 := congrFun hus l
  have hder' : fderiv ℂ (fun w => G.p ((t, v).1, w).1 ((t, v).1, w).2) (t, v).2 (piE dv) l = 0 := hder
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [hder', hsum] at h1
  have h2 : (shift T t (rep hn l))⁻¹ * ev b ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _)) hb0
  exact h2 ((mul_eq_zero.1 h1).resolve_left (inv_ne_zero ht))

/-- **one irreducible equation for the projected graph** -/
theorem exists_projEq_irred_t (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hbound : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hb4 : bDs T ≤ bEs T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (l : Fin 3) :
    ∃ f : MvPolynomial (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ℂ, Irreducible f ∧
      vanishingIdeal ℂ (phiL T hn G l '' gU hn G) = Ideal.span {f} := by
  classical
  obtain ⟨q, hq0, hqI⟩ := exists_projPoly_t T hn hbound Rsp hb4 G hG l
  obtain ⟨hv₀, hε, hρ, hhol, -, -, -⟩ := hG
  obtain ⟨x₀, hx₀⟩ := gU_nonempty hn G hv₀ hε hρ
  have hgU := gPts_eq T hn G
  have hvan : ∀ x ∈ gU hn G, eval (phiL T hn G l x) q = 0 := by
    intro x hx
    rw [eval_phiL]
    have := (mem_vanishingIdeal_iff.1 hqI) _ (show gMap T hn G x ∈ gPts T G by rw [hgU]; exact ⟨x, hx, rfl⟩)
    exact this
  have hdφ := differentiableOn_phiL T hn G hhol l
  refine exists_irreducible_vanishingIdeal' (isOpen_gU hn G) (isPreconnected_gU hn G) hdφ hx₀ ?_ hq0 hvan
  apply le_antisymm _ (rank_phiL_ge T hn G hhol l hx₀)
  -- the differential is not surjective
  by_contra hlt
  push Not at hlt
  set L := fderiv ℂ (phiL T hn G l) x₀
  have hle : finrank ℂ (LinearMap.range L.toLinearMap) ≤
      Fintype.card (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := by
    have := Submodule.finrank_le (LinearMap.range L.toLinearMap)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have htop : LinearMap.range L.toLinearMap = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]; omega
  apply hq0
  refine CirclePlan.Curve.eq_zero_of_eventually_eval_eq_zero q
    ((hdφ.differentiableAt ((isOpen_gU hn G).mem_nhds hx₀)).hasFDerivAt) (LinearMap.range_eq_top.1 htop) ?_
  filter_upwards [(isOpen_gU hn G).mem_nhds hx₀] with x hx
  exact hvan x hx

/-- **B3.8** -/
theorem projectedEquations_of_t (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hbound : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hb4 : bDs T ≤ bEs T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) :
    ∃ f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∀ l,
      IsProjEq (G.graphPoints T) l (f l) ∧ Irreducible (f l) ∧ LaurentPrimitive (f l) ∧
        HomogX (f l) := by
  classical
  choose f₀ hf₀ hI using fun l => exists_projEq_irred_t T hn hbound Rsp hb4 G hG l
  refine ⟨fun l => rename Subtype.val (f₀ l), fun l => ?_⟩
  obtain ⟨hv₀, hε, hρ, hhol, -, hrk, δL, hδL, hloc⟩ := hG
  set F := rename Subtype.val (f₀ l)
  -- IsProjEq
  have hproj : IsProjEq (G.graphPoints T) l F := by
    refine ⟨onlyList_rename l _, fun g hg => ?_⟩
    obtain ⟨g', rfl⟩ := exists_rename_of_onlyList l hg
    rw [vanish_iff T hn G l, hI l, Ideal.mem_span_singleton, dvd_rename_iff]
  have hFv : ∀ pt ∈ G.graphPoints T, evalZX pt F = 0 := (hproj.2 F hproj.1).2 dvd_rfl
  -- irreducible
  have hirr : Irreducible F := by
    have hp : Prime (f₀ l) := (hf₀ l).prime
    exact ((prime_rename_iff (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l)).2 hp).irreducible
  refine ⟨hproj, hirr, ⟨?_, ?_⟩, ?_⟩
  · -- `z ∤ F`
    intro hdvd
    obtain ⟨c, hc, hF⟩ := eq_mul_C_of_dvd hirr hdvd (not_isUnit_of_eval (x := fun _ => 0) (y := fun _ => 1)
      (by simp))
    have hε2 : (0 : ℝ) < G.ε / 2 := by positivity
    have h := hFv _ (graphPoint_real T G hv₀ hρ hε2 (by linarith))
    rw [hF, evalZX, map_mul, eval_X, eval_C] at h
    exact mul_ne_zero (Complex.exp_ne_zero _) hc h
  · -- `z − c ∤ F`
    intro c hc hdvd
    obtain ⟨c', hc', hF⟩ := eq_mul_C_of_dvd hirr hdvd (not_isUnit_of_eval (x := fun _ => c)
      (y := fun _ => c + 1) (by simp))
    have hval : ∀ t : ℝ, 0 < t → t < G.ε → Complex.exp t = c := by
      intro t ht htε
      have h := hFv _ (graphPoint_real T G hv₀ hρ ht htε)
      rw [hF, evalZX, map_mul, map_sub, eval_X, eval_C, eval_C] at h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hc')
    have h1 := hval (G.ε / 2) (by positivity) (by linarith)
    have h2 := hval (G.ε / 4) (by positivity) (by linarith)
    rw [← h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj] at h1
    have := Real.exp_injective h1
    linarith
  · -- homogeneity
    refine CirclePlan.Curve.homogX_of_dvd_scale hirr.ne_zero ?_
    set w : ZX m₁ m₂ m₃ → ℕ := fun o => Option.elim o 0 fun _ => 1
    have hsupp : OnlyList l (CirclePlan.Curve.scale w 2 F) := by
      intro c hc a ha
      rw [CirclePlan.Curve.support_scale w two_ne_zero] at hc
      exact hproj.1 c hc a ha
    refine (hproj.2 _ hsupp).1 ?_
    -- the scaled polynomial vanishes on the graph
    have hgU := gPts_eq T hn G
    have hdU := differentiableOn_gMap T hn G hhol
    set yM : ℂ × (NRi hn → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun q => G.y q.1 (gE hn ℂ *ᵥ q.2)
    have hyM : ∀ q, yM q = fun a => (shift T q.1 a)⁻¹ * gMap T hn G q (some a) := fun q => by
      funext a
      show _ = (shift T q.1 a)⁻¹ * (shift T q.1 a * yM q a)
      rw [← mul_assoc, inv_mul_cancel₀ (show shift T q.1 a ≠ 0 from Complex.exp_ne_zero _), one_mul]
    have hyc : ContinuousOn yM (gU hn G) := by
      rw [show yM = fun q a => (shift T q.1 a)⁻¹ * gMap T hn G q (some a) from funext hyM]
      refine continuousOn_pi.2 fun a => ContinuousOn.mul ?_ ?_
      · exact (Continuous.continuousOn (by
          have : Continuous fun q : ℂ × (NRi hn → ℂ) => shift T q.1 a :=
            Complex.continuous_exp.comp (continuous_fst.mul continuous_const)
          exact this)).inv₀ fun q _ => Complex.exp_ne_zero _
      · exact continuousOn_pi.1 hdU.continuousOn (some a)
    set W := gU hn G ∩ yM ⁻¹' {y | ‖y - G.v₀‖ < δL}
    have hWo : IsOpen W := hyc.isOpen_inter_preimage (isOpen_gU hn G)
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    -- a point of `W`
    have hp0 : ContinuousAt (fun t : ℂ => G.y t G.v₀) 0 := by
      have hmem : ((0 : ℂ), G.v₀) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
        ⟨by simpa using hε, by simpa using hρ⟩
      have hpc : ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) ((0 : ℂ), G.v₀) :=
        (hhol _ hmem).continuousWithinAt.continuousAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)
      have hc2 : ContinuousAt (fun t : ℂ => G.p t G.v₀) 0 :=
        ContinuousAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
          (f := fun t : ℂ => (t, G.v₀)) hpc (continuousAt_id.prodMk continuousAt_const)
      show ContinuousAt (fun t : ℂ => G.v₀ + t • ∑ l, G.p t G.v₀ l • (eVec l : Idx m₁ m₂ m₃ → ℂ)) 0
      exact continuousAt_const.add (continuousAt_id.smul (tendsto_finsetSum _ fun l _ =>
        ((continuous_apply l).continuousAt.comp hc2).smul continuousAt_const))
    have hy0 : G.y 0 G.v₀ = G.v₀ := by simp [FocalChart.y]
    obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.1 hp0 δL hδL
    set t₀ : ℝ := min η G.ε / 2
    have hmin : 0 < min η G.ε := lt_min hη hε
    have ht₀ : 0 < t₀ := by positivity
    have ht₀ε : t₀ < G.ε := by linarith [min_le_right η G.ε, show t₀ = min η G.ε / 2 from rfl]
    have ht₀η : t₀ < η := by linarith [min_le_left η G.ε, show t₀ = min η G.ε / 2 from rfl]
    set q₀ : ℂ × (NRi hn → ℂ) := ((t₀ : ℂ), fun b => G.v₀ b.1)
    have hq₀v : gE hn ℂ *ᵥ q₀.2 = G.v₀ := gE_mulVec_restrict hn hv₀
    have hq₀ : q₀ ∈ W := by
      have hnt : ‖(q₀.1 : ℂ)‖ = t₀ := by simp [q₀, abs_of_pos ht₀]
      refine ⟨⟨by rw [hnt]; exact ht₀, by rw [hnt]; exact ht₀ε, by rw [hq₀v, sub_self, norm_zero]; exact hρ⟩, ?_⟩
      show ‖G.y q₀.1 (gE hn ℂ *ᵥ q₀.2) - G.v₀‖ < δL
      rw [hq₀v]
      have := hηb (x := q₀.1) (by rw [dist_zero_right, hnt]; exact ht₀η)
      rwa [hy0, dist_eq_norm] at this
    -- vanishing on `W`
    have hW : ∀ q ∈ W, eval (gMap T hn G q) (CirclePlan.Curve.scale w 2 F) = 0 := by
      rintro q ⟨hqU, hqW⟩
      set y := yM q
      set t := q.1
      have ht : t ≠ 0 := norm_pos_iff.1 hqU.1
      have hrq : (T.Lt t y).rank = twoK T := hrk t _ hqU.1 hqU.2.1 (gE_mulVec_mem hn _) hqU.2.2
      -- `λ y` is a graph point for `λ` near `1`
      have hev : ∀ᶠ μ in 𝓝 (1 : ℂ), eval (fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * μ)) F = 0 := by
        have hc : ContinuousAt (fun μ : ℂ => μ • y) 1 := continuousAt_id.smul continuousAt_const
        have h1 : ∀ᶠ μ in 𝓝 (1 : ℂ), ‖μ • y - G.v₀‖ < δL := by
          have : ‖(1 : ℂ) • y - G.v₀‖ < δL := by rw [one_smul]; exact hqW
          exact (hc.sub continuousAt_const).norm.eventually_lt continuousAt_const this
        filter_upwards [h1, eventually_ne_nhds (one_ne_zero (α := ℂ))] with μ hμ hμ0
        have hrank : (T.Lt t (μ • y)).rank ≤ twoK T := by
          rw [Trio.Lt, contract_smul_vec, rank_smul_ne_zero hμ0]; exact hrq.le
        obtain ⟨v'', hv'', hv''r, hy''⟩ := hloc t (μ • y) hqU.1 hqU.2.1 hμ hrank
        have h := hFv _ ⟨t, v'', hqU.1, hqU.2.1, hv'', hv''r, rfl⟩
        rw [evalZX_eq, ← hy''] at h
        have e : (fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * μ)) =
            fun o => Option.elim o (Complex.exp t)
              (fun a => Complex.exp (t * (T.startOf a : ℂ)) * (μ • y) a) := by
          funext o; rcases o with _ | a
          · rfl
          · show shV T t y a * μ = Complex.exp (t * (T.startOf a : ℂ)) * (μ • y) a
            simp only [shV, Pi.smul_apply, smul_eq_mul, shift]; ring
        rw [e]; exact h
      -- the polynomial in `λ`
      set Pq : Polynomial ℂ := aeval (fun o => Option.elim o (Polynomial.C (Complex.exp t))
        (fun a => Polynomial.C (shV T t y a) * Polynomial.X)) F
      have hPq : ∀ μ, Pq.eval μ = eval (fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * μ)) F := by
        intro μ
        have e : (fun o : ZX m₁ m₂ m₃ => Polynomial.aeval μ (Option.elim o (Polynomial.C (Complex.exp t))
            (fun a => Polynomial.C (shV T t y a) * Polynomial.X))) =
            fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * μ) := by
          funext o; rcases o with _ | a <;> simp
        rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, e]
        rfl
      have hP0 : Pq = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot Pq ?_
        refine infinite_of_mem_nhds (1 : ℂ) ?_
        filter_upwards [hev] with μ hμ
        show Pq.IsRoot μ
        rw [Polynomial.IsRoot, hPq]; exact hμ
      have h2 := hPq 2
      rw [hP0, Polynomial.eval_zero] at h2
      have e : (fun i => (2 : ℂ) ^ w i * gMap T hn G q i) =
          fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * 2) := by
        funext o; rcases o with _ | a
        · show (2 : ℂ) ^ 0 * Complex.exp t = Complex.exp t
          rw [pow_zero, one_mul]
        · show (2 : ℂ) ^ 1 * gMap T hn G q (some a) = shV T t y a * 2
          rw [pow_one, mul_comm]; rfl
      rw [CirclePlan.Curve.eval_scale, h2, e]
    have hh : DifferentiableOn ℂ (fun q => eval (gMap T hn G q) (CirclePlan.Curve.scale w 2 F)) (gU hn G) :=
      ((contDiff_eval 1 _).differentiable one_ne_zero).comp_differentiableOn hdU
    have hz := eqOn_zero' (isOpen_gU hn G) (isPreconnected_gU hn G) hh hq₀.1
      (Filter.eventually_of_mem (hWo.mem_nhds hq₀) hW)
    intro pt hpt
    have hp : (fun o => Option.elim o pt.1 pt.2) ∈ gPts T G := ⟨pt, hpt, rfl⟩
    rw [hgU] at hp
    obtain ⟨q, hq, he⟩ := hp
    rw [evalZX_eq, ← he]
    exact hz q hq


end S3
