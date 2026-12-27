import P.S3.Graph16Lim

/-!
# S3/Graph16Form2 — B3.16, chart form (`GraphChartCR`), from `ChartNearZeroR` and the chart inputs

Auxiliary facts: the polynomial `cZ` (`cZ_facts`), `r_l ≢ 0` (`rnumP_ne`), the values of the coefficients `ψ_k`
at `q` (`spec_psi`), the regrouped orbit identity (`orbit_regroup`), shrinking a chart neighbourhood keeping the right
inverse (`rightInv_inter`).
-/

open Matrix MvPolynomial Circle Filter Topology

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "RZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem pt_eta (p : ZX m₁ m₂ m₃ → ℂ) : p = fun o => Option.elim o (p none) fun a => p (some a) := by
  funext o; cases o <;> rfl

/-- **the polynomial `det (ω_P)_J`**: nonzero, and its value at `p` is a nonzero multiple of `det ω(p)_J` -/
theorem detP_facts (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    (hdet : ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0) :
    ((omegaP T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 ∧
      ∀ p : ZX m₁ m₂ m₃ → ℂ, p none ≠ 0 →
        eval p ((omegaP T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 →
          ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 := by
  constructor
  · intro h0
    have h1 := congrArg (algebraMap RZ K) h0
    rw [map_zero, RingHom.map_det] at h1
    have : (algebraMap RZ K).mapMatrix ((omegaP T).submatrix (Subtype.val : J → _) Subtype.val) =
        ((genPt (none : ZX m₁ m₂ m₃) : K) ^ S3.Dexp T) • (omegaGen T).submatrix (Subtype.val : J → _) Subtype.val := by
      rw [RingHom.mapMatrix_apply, ← Matrix.submatrix_map, map_omegaP]; rfl
    rw [this, det_smul] at h1
    refine (mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ ?_)) hdet) h1
    rw [genPt, Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero _
  · intro p hz h
    intro h0
    apply h
    rw [RingHom.map_det]
    have : (eval p).mapMatrix ((omegaP T).submatrix (Subtype.val : J → _) Subtype.val) =
        (p none ^ S3.Dexp T) • (omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val := by
      rw [RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
      conv_lhs => rw [pt_eta p]
      rw [S3.map_eval_omegaP T hz]; rfl
    rw [this, det_smul, h0, mul_zero]

/-- **`r_l ≢ 0`** -/
theorem rnumP_ne (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse T Rsp) (l : Fin 3) : rnumP T Rsp l ≠ 0 := by
  have hD := denP_ne T hn Rsp hR
  have hD0 : D0 Rsp ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hD l
  obtain ⟨vt₀, hvt₀⟩ := exists_ne_zero' hD0
  set w₀ := wOf vt₀
  have hw₀ : ∀ l, listSum l w₀ = 0 := listSum_wOf vt₀
  set t₀ : Fin 3 → ℂ := fun l => (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    ((T.startOf a : ℝ) : ℂ) * w₀ a) - Rsp.F l w₀ + 1
  set pt₀ : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ := Sum.elim w₀ t₀
  have hpt₀ : wOf pt₀ = w₀ := wOf_of_mem hw₀ t₀
  have hr₀ : pOf T pt₀ l + Rsp.F l (wOf pt₀) = 1 := by
    have e : pOf T pt₀ l = t₀ l - ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        ((T.startOf a : ℝ) : ℂ) * w₀ a := by
      simp only [pOf, pP, map_sub, map_sum, map_mul, eval_X, eval_C]
      rw [← hpt₀]; rfl
    rw [e, hpt₀]; simp only [t₀]; ring
  have hD0pt : eval pt₀ (D0 Rsp) = eval vt₀ (D0 Rsp) := by
    simp only [D0, map_prod, eval_denP, hpt₀]; rfl
  have hden : ∀ l, eval (wOf pt₀) (Rsp.den l) ≠ 0 := by
    intro l' h0
    apply hvt₀
    simp only [D0, map_prod, eval_denP]
    rw [hpt₀] at h0
    exact Finset.prod_eq_zero (Finset.mem_univ l') h0
  intro h0
  have := eval_rnum T Rsp pt₀ hden l
  rw [h0, map_zero, hr₀, mul_one, hD0pt] at this
  exact hvt₀ this.symm

/-- **the value of `ψ_k` at `q`** -/
theorem spec_psi {T : Trio m₁ m₂ m₃} {J : Finset (Idx m₁ m₂ m₃)} {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃}
    {q : SV m₁ m₂ m₃ → ℂ} (hq : 1 + q none ≠ 0) {ys : Idx m₁ m₂ m₃ → ℂ} (hys : ∀ a, SpecAt eSV q (Y' a) (ys a))
    (hJp : ((omegaPt T (polarPt q)).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0)
    (Φ : MvPolynomial (Option {a // a ∉ J}) K) (N D : (Option {a // a ∉ J} →₀ ℕ) → RZ)
    (hND : ∀ m, Φ.coeff m = algebraMap RZ K (N m) / algebraMap RZ K (D m))
    (hDp : ∀ m ∈ Φ.support, eval (polarPt q) (D m) ≠ 0) (k : ℕ) :
    SpecAt eSV q (psiK T J Y' Φ k)
      (∑ m ∈ Φ.support.filter (fun m => m none = k), eval (polarPt q) (N m) / eval (polarPt q) (D m) *
        ∏ b : {a // a ∉ J}, (q none * (ys b.1 /
          ((omegaPt T (polarPt q)).submatrix (Subtype.val : J → _) Subtype.val).det)) ^ (m (some b))) := by
  refine SpecAt.sum _ fun m hm => ?_
  have hm' := (Finset.mem_filter.1 hm).1
  rw [hND m]
  refine (spec_ι _ _ q (hDp m hm')).mul (SpecAt.prod _ fun b _ => SpecAt.pow ?_ _)
  refine (SpecAt.gen (e := (eSV : SV m₁ m₂ m₃ → Kst m₁ m₂ m₃)) (p := q) none).mul ?_
  simp only [coordA, div_eq_mul_inv]
  exact (hys b.1).mul ((spec_detι T hq J).inv (compat_SV q) hJp)

/-- regrouping a sum over monomials by the exponent of `X₀` -/
theorem sum_regroup {ι : Type*} (S : Finset (Option ι →₀ ℕ)) (f : (Option ι →₀ ℕ) → ℂ) (X : ℂ) :
    ∑ m ∈ S, f m * X ^ (m none) =
      ∑ k ∈ S.image (fun m => m none), (∑ m ∈ S.filter (fun m => m none = k), f m) * X ^ k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m none) (t := S.image (fun m => m none))
    (fun m hm => Finset.mem_image_of_mem _ hm)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2]

/-- **shrinking a chart neighbourhood keeps the right inverse** -/
theorem rightInv_inter {N U : Set (SV m₁ m₂ m₃ → ℂ)} {vc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (h : RightInvAt N vc) (hU : IsOpen U) : RightInvAt (N ∩ U) vc := by
  intro q hq hs
  obtain ⟨ε, hε, q', hd, hq0, hq'⟩ := h q hq.1 hs
  have hcont : ContinuousAt q' (vc q) := (hd.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hε))).continuousAt
  have hpre : q' ⁻¹' U ∈ 𝓝 (vc q) := hcont.preimage_mem_nhds (by rw [hq0]; exact hU.mem_nhds hq.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨min ε δ, lt_min hε hδ, q', hd.mono (Metric.ball_subset_ball (min_le_left _ _)), hq0,
    fun v' hv' hE => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hq' v' (Metric.ball_subset_ball (min_le_left _ _) hv') hE
  exact ⟨⟨h1, hball (Metric.ball_subset_ball (min_le_right _ _) hv')⟩, h2, h3⟩

set_option maxHeartbeats 2000000 in
/-- **the chart clauses at one point** (pointwise algebra; the analytic input is `hF'`) -/
theorem branch_clause {T : Trio m₁ m₂ m₃} (ED : EigenData T) {G : FocalChart m₁ m₂ m₃}
    (hCI : CentralInput G T) (htwo : twoR T = twoK T + 2)
    {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hW : (fun a => φ (Y' a)) ∈ Wsp T) {sℓ : Fin ED.n}
    {J : Finset (Idx m₁ m₂ m₃)} (hJc : J.card = (omegaGen T).rank)
    (Φ : MvPolynomial (Option {a // a ∉ J}) K)
    (hΦ : Φ.map (algebraMap K Kb) = orbitPoly ED (orbitCompl ED sℓ) (schurB T J))
    (N D : (Option {a // a ∉ J} →₀ ℕ) → RZ)
    (hND : ∀ m, Φ.coeff m = algebraMap RZ K (N m) / algebraMap RZ K (D m))
    {q : SV m₁ m₂ m₃ → ℂ} (hs : q none ≠ 0) (hq1 : 1 + q none ≠ 0) {v w : Idx m₁ m₂ m₃ → ℂ}
    (hpt : G.Pt (Complex.log (1 + q none)) v)
    (hrk : (T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) v)).rank = twoK T)
    (hwK : w ∈ G.Kker T (Complex.log (1 + q none)) v)
    (hpx : ∀ a, polarPt q (some a) =
      Zt T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) v + w) a)
    {β : Fin 3 → ℂ} (hnu : ∀ i, G.nu (Complex.log (1 + q none)) v w i = q none * β i) (hβ : ∀ i, β i ≠ 0)
    (hJp : ((omegaPt T (polarPt q)).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0)
    (hDp : ∀ m ∈ Φ.support, eval (polarPt q) (D m) ≠ 0)
    {ys : Idx m₁ m₂ m₃ → ℂ} (hys : ∀ a, SpecAt eSV q (Y' a) (ys a)) (Fk : ℕ → ℂ)
    (hFk : ∀ k ∈ Φ.support.image (fun m => m none), SpecAt eSV q (psiK T J Y' Φ k) (Fk k))
    (hF' : ∑ k ∈ Φ.support.image (fun m => m none),
      Fk k * (G.nu (Complex.log (1 + q none)) v (ZtInv T (Complex.log (1 + q none)) ys) 0 / β 0) ^ k ≠ 0) :
    (∀ h, T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) v + w) *ᵥ h = 0 ↔
      ∃ h₀ ∈ G.H0 T (Complex.log (1 + q none)) v, ∃ c : ℂ, h = h₀ + c • w) ∧
    ∀ Lam, BranchVal ED (polarPt q) Lam →
      ∃ s₀ ∈ O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 T (Complex.log (1 + q none)) v, ∀ c : ℂ,
        ∑ a, Lam s₀ a * Zt T (Complex.log (1 + q none)) (h₀ + c • w) a = c := by
  classical
  set t := Complex.log (1 + q none)
  have hpz : polarPt q none = Complex.exp t := by rw [polarPt_none, Complex.exp_log hq1]
  have hw0 : G.nu t v w 0 ≠ 0 := by rw [hnu]; exact mul_ne_zero hs (hβ 0)
  obtain ⟨-, hker, hkerω, hdeg⟩ := pt_chart hCI hpt hrk htwo hwK hw0 hpz hpx hJc hJp
  refine ⟨hker, fun Lam hL => ?_⟩
  have hc := compat_of_branch ED hL
  have hz : polarPt q none ≠ 0 := by rw [polarPt_none]; exact hq1
  set ℓ := ellL G T t v w 0
  have hstar : ∃ hs', omegaPt T (polarPt q) *ᵥ hs' = 0 ∧
      ∀ s ∉ O15.orbitSet ED sℓ, ℓ hs' ≠ ∑ a, hs' a * Lam s a := by
    refine ⟨ys, ys_ker T hW hq1 hys, fun s hsS => ?_⟩
    have hid := orbit_at_q ED hJc hW hq1 hys hL hJp (orbitCompl ED sℓ) Φ hΦ N D hND hDp (q none * ℓ ys)
    have hX : q none * ℓ ys = G.nu t v (ZtInv T t ys) 0 / β 0 := by
      show q none * (G.nu t v (ZtInv T t ys) 0 / G.nu t v w 0) = _
      rw [hnu]; field_simp
    have hR : ∑ m ∈ Φ.support, eval (polarPt q) (N m) / eval (polarPt q) (D m) * (q none * ℓ ys) ^ (m none) *
        ∏ b : {a // a ∉ J}, (q none * (ys b.1 /
          ((omegaPt T (polarPt q)).submatrix (Subtype.val : J → _) Subtype.val).det)) ^ (m (some b)) =
        ∑ k ∈ Φ.support.image (fun m => m none), Fk k * (q none * ℓ ys) ^ k := by
      rw [show (∑ m ∈ Φ.support, eval (polarPt q) (N m) / eval (polarPt q) (D m) * (q none * ℓ ys) ^ (m none) *
          ∏ b : {a // a ∉ J}, (q none * (ys b.1 /
            ((omegaPt T (polarPt q)).submatrix (Subtype.val : J → _) Subtype.val).det)) ^ (m (some b))) =
          ∑ m ∈ Φ.support, (eval (polarPt q) (N m) / eval (polarPt q) (D m) *
          ∏ b : {a // a ∉ J}, (q none * (ys b.1 /
            ((omegaPt T (polarPt q)).submatrix (Subtype.val : J → _) Subtype.val).det)) ^ (m (some b))) *
            (q none * ℓ ys) ^ (m none) from Finset.sum_congr rfl fun m _ => by ring, sum_regroup]
      refine Finset.sum_congr rfl fun k hk => ?_
      congr 1
      exact (spec_psi hq1 hys hJp Φ N D hND hDp k).unique (compat_SV q) (hFk k hk)
    rw [hR, hX] at hid
    have hne := hid ▸ hF'
    have hsR : s ∈ orbitCompl ED sℓ := mem_orbitCompl.2 hsS
    have hfac := (Finset.prod_ne_zero_iff.1 hne) s hsR
    rw [← hX] at hfac
    intro heq
    apply hfac
    rw [heq]; ring
  obtain ⟨s₀, hs₀, hall⟩ := pt_root hc hz hJc hJp ℓ hdeg (O15.orbitSet ED sℓ) hstar
  refine ⟨s₀, hs₀, fun h₀ hh₀ c => ?_⟩
  have hh : omegaPt T (polarPt q) *ᵥ Zt T t (h₀ + c • w) = 0 := (hkerω _).2 ⟨h₀, hh₀, c, rfl⟩
  have := hall _ hh
  rw [ell_apply hw0 hh₀ c] at this
  exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans this

/-- **the limit `s ℓ(Y'(q)) → 1`** (in the form `ν_0(Z_t⁻¹ ys)/β_0 → 1`) -/
theorem limit_X (hHol : S3.HolFDeriv) {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hGc : IsFocalChart T Rsp G) {vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ}
    (hρ : ‖wOf vt - G.v₀‖ < G.ρ) {vc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (hvc : ContinuousAt vc (baseQ vt)) (hvc0 : vc (baseQ vt) = wOf vt)
    {βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ} (hβ : ContinuousAt βc (baseQ vt))
    {ys : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (hys : ∀ a, ContinuousAt (fun q => ys q a) (baseQ vt))
    {r : ℂ} (hr : listSum 0 (ys (baseQ vt)) = r) (hβ0 : βc (baseQ vt) 0 = r) (hr0 : r ≠ 0) :
    Tendsto (fun q => G.nu (Complex.log (1 + q none)) (vc q)
      (ZtInv T (Complex.log (1 + q none)) (ys q)) 0 / βc q 0) (𝓝 (baseQ vt)) (𝓝 1) := by
  set b := baseQ vt
  have hb0 : b none = 0 := rfl
  have ht : Tendsto (fun q : SV m₁ m₂ m₃ → ℂ => Complex.log (1 + q none)) (𝓝 b) (𝓝 0) := by
    have h1 : Tendsto (fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) (𝓝 b) (𝓝 1) := by
      have hc : Continuous fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none := continuous_const.add (continuous_apply none)
      have := hc.tendsto b
      simpa [hb0] using this
    have h2 := (continuousAt_clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp h1
    rw [Complex.log_one] at h2
    exact h2
  have hysT : Tendsto ys (𝓝 b) (𝓝 (ys b)) := tendsto_pi_nhds.2 fun a => (hys a).tendsto
  have hZ : Tendsto (fun q => ZtInv T (Complex.log (1 + q none)) (ys q)) (𝓝 b) (𝓝 (ys b)) := by
    refine tendsto_pi_nhds.2 fun a => ?_
    have h1 : Tendsto (fun q : SV m₁ m₂ m₃ → ℂ => Complex.exp (-(Complex.log (1 + q none) * (T.startOf a : ℂ))))
        (𝓝 b) (𝓝 1) := by
      have hc : Continuous fun x : ℂ => Complex.exp (-(x * (T.startOf a : ℂ))) := by fun_prop
      have := (hc.tendsto 0).comp ht
      simpa [Function.comp_def] using this
    have := h1.mul ((hys a).tendsto)
    simpa [ZtInv] using this
  have htrip : Tendsto (fun q => (Complex.log (1 + q none), vc q, ZtInv T (Complex.log (1 + q none)) (ys q)))
      (𝓝 b) (𝓝 ((0 : ℂ), wOf vt, ys b)) := by
    refine ht.prodMk_nhds (Tendsto.prodMk_nhds ?_ hZ)
    rw [← hvc0]; exact hvc.tendsto
  have hnum := (nu_tendsto hHol hGc hρ (ys b) 0).comp htrip
  have hden : Tendsto (fun q => βc q 0) (𝓝 b) (𝓝 r) := by
    rw [← hβ0]; exact ((continuous_apply 0).tendsto _).comp hβ.tendsto
  have := hnum.div hden hr0
  rw [hr, div_self hr0] at this
  exact this

end S3.G16
