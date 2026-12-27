import P.S3.TanMain
import P.S3.TangencyField

/-!
# Charts3Max — B3.9m `MaxRankOn` (TangencyField.lean) for the projected equations

w2-a6.tex Lemma `w2-tangency`(a), second sentence ("The set of such `x` is nonempty"): a point `(z, x)`, `z ≠ 0`, of
`f_i = 0` at which `ι_x τ_z` has maximal rank `2r`.

Proof (as in the source): at a good point `(t₀, v₀)` of constant Hessian rank (`gauss_base`), take `w ∈ K` with
`ν w = e_{i+1}` (so `ν_i w = 0`, `ν w ≠ 0`). The pencil (`GoodPt.line_data`) gives a vector `w' = Pd.w ∈ K`, with
`ν w'` a nonzero multiple of `ν w` (from the pencil clause applied to `w` itself), such that `L_t(y + s w')` has rank
`2r` for small `s ≠ 0`. The linear-fibre step (`gfn_kernel`, `fibre_move`, `y_list_eq`) moves `y` inside the graph so
that its list-`i` coordinates become those of `y + s w'`; `f_i` vanishes on the graph and involves only list `i`, so
it vanishes at `y + s w'`.

`maxRankOn_local`: the local statement (the setting of `tangencyAt_local`); `maxRankOn_proof`: for every §3 datum
and list, with the hypotheses of `tangencyB39_proof` except claim (1).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

set_option maxHeartbeats 1600000 in
/-- **a point of maximal rank on `f = 0`**, locally -/
theorem maxRankOn_local (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hn : Nonempty3 m₁ m₂ m₃)
    (hbound : twoR T ≤ twoK T + 2) (hH : IsFocalChart T Rsp H) (hsep : Sep H) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpk : ∀ t v, (H.sub v₁ δ₀).Pt t v → H.Pt t v ∧ ∃ Q : GoodPt H T t v, Hess2 H T t v Q.ρ₀ ∧
      ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ H.Kker T t v) ∧
        (∀ j, H.nu t v (vs j) = Pi.single j 1) ∧ Ident1 H T t v Q.ρ₀ vs)
    (i : Fin 3) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList i f)
    (hvanG : ∀ t v, (H.sub v₁ δ₀).Pt t v → Fev T t f (H.y t v) = 0) : MaxRankOn T f := by
  classical
  obtain ⟨t₀, v₀, hpt0, δG, hδG, hGF⟩ := gauss_base hHol hGauss hn hH i hv₁ hδ₀ (fun t v h => (hpk t v h).1)
  obtain ⟨hPt0, Q₀, H2₀, vs₀, hvs₀, hνvs₀, h1₀⟩ := hpk t₀ v₀ hpt0
  have hbox0 := pt_mem_box H hPt0
  rw [mem_box_iff] at hbox0
  have hrk0 : (T.Lt t₀ (H.y t₀ v₀)).rank = twoK T :=
    hH.2.2.2.2.2.1 t₀ v₀ hPt0.1 hPt0.2.1 hPt0.2.2.1 hPt0.2.2.2
  -- the vector `w`
  set w := vs₀ (i + 1)
  have hwK : w ∈ H.Kker T t₀ v₀ := hvs₀ _
  have hνw : H.nu t₀ v₀ w = Pi.single (i + 1) 1 := hνvs₀ _
  have hii : i + 1 ≠ i := by fin_cases i <;> decide
  have hνw0 : H.nu t₀ v₀ w ≠ 0 := by
    rw [hνw]; intro h; have := congrFun h (i + 1); simp at this
  obtain ⟨Pd, hIn, hev, -⟩ := Q₀.line_data hbound hrk0 hwK hνw0
  set w' := Pd.w
  have hw'K : w' ∈ H.Kker T t₀ v₀ := (mem_Kker_iff H T t₀ v₀ _).2 Pd.hw
  -- `ν w'` is a multiple of `ν w`
  have hInw : Pd.InPencil w := hIn w hwK 1 (by rw [one_smul, sub_self, ← nuL_apply, map_zero])
  have hνw' : H.nu t₀ v₀ w' i = 0 := by
    have hN : nrm (tri (T.tauExp t₀)) Q₀.u (w - Pd.κ w • w') = 0 := by
      rw [map_sub, map_smul, hInw.2, Pd.nrm_w, smul_smul]
      simp [PencilData.η]
    have h0 := (Q₀.hD _).1 hN
    rw [← nuL_apply, map_sub, map_smul, nuL_apply, nuL_apply, sub_eq_zero] at h0
    have hκ : Pd.κ w ≠ 0 := by
      intro h; rw [h, zero_smul] at h0; exact hνw0 h0
    have h1 := congrFun h0 i
    rw [hνw, Pi.smul_apply, smul_eq_mul] at h1
    rw [Pi.single_eq_of_ne hii.symm] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hκ
  -- radii
  set δ' := min δG (min (H.ρ - ‖v₀ - H.v₀‖) (δ₀ - ‖v₀ - v₁‖)) with hδ'
  have hv01 : ‖v₀ - v₁‖ < δ₀ := hpt0.2.2.2
  have hδ'0 : 0 < δ' := lt_min hδG (lt_min (by linarith [hbox0.2]) (by linarith))
  have hδ'G : δ' ≤ δG := min_le_left _ _
  have hδ'ρ : δ' ≤ H.ρ - ‖v₀ - H.v₀‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'ν : δ' ≤ δ₀ - ‖v₀ - v₁‖ := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℂ), ‖FocalChart.projL i (s • w')‖ < δ' := by
    have hc : Continuous fun s : ℂ => projLL i (s • w') := (projLL i).continuous.comp (continuous_id.smul continuous_const)
    have h0 : projLL i ((0 : ℂ) • w') = 0 := by rw [zero_smul, map_zero]
    have := hc.continuousAt (x := 0)
    rw [ContinuousAt, h0] at this
    filter_upwards [this (Metric.ball_mem_nhds _ hδ'0)] with s hs
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, projLL_apply] at hs
    exact hs
  obtain ⟨s, ⟨-, -, hrank⟩, hs⟩ := (hev.and (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  -- the fibre step
  set lam := FocalChart.projL i (s • w')
  have hwsK : s • w' ∈ H.Kker T t₀ v₀ := GoodPt.Kker_smul _ hw'K
  have hwsi : H.nu t₀ v₀ (s • w') i = 0 := by
    rw [← nuL_apply, map_smul, Pi.smul_apply, nuL_apply, hνw', smul_zero]
  have hker := gfn_kernel hn hH hsep hHol hPt0 Q₀ H2₀ hvs₀ hνvs₀ h1₀ i hwsK hwsi
  have hGF' : ∀ μ : Idx m₁ m₂ m₃ → ℂ, (∀ β, fderiv ℂ (fun q => fderiv ℂ (gfn H hn i t₀) q β) v₀ μ = 0) →
      ‖μ‖ < δ' → ∀ β, fderiv ℂ (gfn H hn i t₀) (v₀ + μ) β = fderiv ℂ (gfn H hn i t₀) v₀ β :=
    fun μ hμ hμn => hGF t₀ v₀ (by simpa using hδG) (by simpa using hδG) μ hμ (lt_of_lt_of_le hμn hδ'G)
  have hslice : ∀ μ : Idx m₁ m₂ m₃ → ℂ, ‖μ‖ < δ' → v₀ + μ ∈ slice H t₀ := fun μ hμ => by
    show (t₀, v₀ + μ) ∈ box H
    rw [mem_box_iff]
    refine ⟨hbox0.1, ?_⟩
    calc ‖v₀ + μ - H.v₀‖ = ‖(v₀ - H.v₀) + μ‖ := by congr 1; abel
      _ ≤ ‖v₀ - H.v₀‖ + ‖μ‖ := norm_add_le _ _
      _ < H.ρ := by linarith
  obtain ⟨hp, -⟩ := fibre_move hn hH hHol hPt0 i hGF' hslice (projL_mem_E hn i _) hker hs
  have hvE : v₀ + lam ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
    Submodule.add_mem _ hPt0.2.2.1 (projL_mem_E hn i _)
  have hF : Fev T t₀ f (H.y t₀ (v₀ + lam)) = 0 := by
    refine hvanG t₀ (v₀ + lam) ⟨hpt0.1, hpt0.2.1, hvE, ?_⟩
    calc ‖v₀ + lam - v₁‖ = ‖(v₀ - v₁) + lam‖ := by congr 1; abel
      _ ≤ ‖v₀ - v₁‖ + ‖lam‖ := norm_add_le _ _
      _ < δ₀ := by linarith
  -- the point
  refine ⟨Complex.exp t₀, fun a => shf T t₀ a * (H.y t₀ v₀ + s • w') a, Complex.exp_ne_zero _, ?_, ?_⟩
  · rw [← hF]
    refine evalZX_congr_list hf _ fun a ha => ?_
    show shf T t₀ a * _ = Complex.exp (t₀ * (T.startOf a : ℂ)) * _
    rw [y_list_eq hwsi hp a ha]
  · rw [← rank_Lt_eq]; exact hrank

set_option maxHeartbeats 1600000 in
/-- **B3.9m `MaxRankOn`** for the projected equations of every §3 datum -/
theorem maxRankOn_proof (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (l : Fin 3) : MaxRankOn MM.T (S3.f l) := by
  have hn := nonempty3_of_MM MM
  set G := S3.G
  have hG := S3.hG
  have hprod : FocalProduct G := focalProduct_proof hU MM S3.Rsp hb4.le G hG
  obtain ⟨c, hc, hpkT⟩ := generic_package_T hHol hU hstrip MM hb4
  obtain ⟨hv₀, hε, hρ, -, -, -, δL, hδL, hloc⟩ := hG
  set ρ' := min (G.ρ / 2) (δL / 2)
  have hρ' : 0 < ρ' := lt_min (by linarith) (by linarith)
  obtain ⟨x, hx, hxv⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - G.v₀‖ < ρ' := by
    have hd := dense_eval_ne_zero hc
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < ρ'} :=
      isOpen_lt (continuous_projE'.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by
      show ‖projE' G.v₀ - G.v₀‖ < ρ'
      rw [projE'_of_mem hv₀, sub_self, norm_zero]; exact hρ'⟩
    exact ⟨x, hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  have hx1 : ‖v₁ - G.v₀‖ < G.ρ / 2 := lt_of_lt_of_le hxv (min_le_left _ _)
  have hx2 : ‖v₁ - G.v₀‖ < δL / 2 := lt_of_lt_of_le hxv (min_le_right _ _)
  have hlocR : ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - v₁‖ < δL / 2 → (MM.T.Lt t y').rank ≤ twoK MM.T →
      ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ ∧ y' = G.y t v := by
    intro t y' ht0 ht hy hr
    refine hloc t y' ht0 ht ?_ hr
    calc ‖y' - G.v₀‖ = ‖(y' - v₁) + (v₁ - G.v₀)‖ := by congr 1; abel
      _ ≤ ‖y' - v₁‖ + ‖v₁ - G.v₀‖ := norm_add_le _ _
      _ < δL := by linarith
  set δs := min G.ε (min (G.ρ / 4) (δL / 2))
  have hδs : 0 < δs := lt_min hε (lt_min (by linarith) (by linarith))
  have hok : StarOK G v₁ δs := ⟨hv₁, hδs, min_le_left _ _, by
    have : δs ≤ G.ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith⟩
  have hδR : δs ≤ δL / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set H := G.star v₁ δs
  have hH : IsFocalChart MM.T S3.Rsp H := isFocalChart_star hn S3.hG hprod hv₁ hlocR hok hδR
  have hsepH : Sep H := sep_star G v₁ δs
  obtain ⟨δ₀, hδ₀, hpk⟩ := hpkT S3.Rsp H hH hsepH x hx (by
    show ‖projE' x - v₁‖ < δs
    rw [sub_self, norm_zero]; exact hδs)
  have hvanG : ∀ t v, (H.sub v₁ δ₀).Pt t v → Fev MM.T t (S3.f l) (H.y t v) = 0 := by
    intro t v hsp
    have hPt := (hpk t v hsp).1
    have hptH : (Complex.exp t, fun a => Complex.exp (t * (MM.T.startOf a : ℂ)) * H.y t v a) ∈
        H.graphPoints MM.T := ⟨t, v, hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2, rfl⟩
    exact ((S3.hf l).1.2 (S3.f l) (S3.hf l).1.1).2 dvd_rfl _ (hok.graphPoints_sub hprod hptH)
  exact maxRankOn_local hHol hGauss hn (hU MM) hH hsepH hv₁ hδ₀ hpk l (S3.hf l).1.1 hvanG

end S3
