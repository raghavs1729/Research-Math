import P.S3.BQTrioRoot

/-!
# S3/BQTrioVanish — `gauss_vanish_spread`, `ptVanish_spread` over a trio

The proofs (`P/S3/Mult17GVanishC.lean`) use the matched minimum only through `MM.T`,
`nonempty3_of_MM` and the tangency generic package `generic_package_T`; here over a trio with the quarter grid's
`S3.generic_package_trio` (unitary bound `twoR T ≤ twoK T + 2`, three nonempty lists, `bD = bE`). Bodies copied.
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.VC

open S3.GPt

variable {m₁ m₂ m₃ : ℕ}

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- **`PtVanish` on the whole chart**: `f_l(e^t, Z_t(y + h)) = 0` for `h ∈ K ∩ ker ν_l` (where `ν_l ≢ 0` on `K`) -/
theorem gauss_vanish_spreadT (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hUT : twoR T ≤ twoK T + 2)
    (hn3 : Nonempty3 m₁ m₂ m₃) (hb4 : bDs T = bEs T)
    {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G) (hsep : Sep G)
    (l : Fin 3) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    (hvanG : ∀ t v, G.Pt t v → Fev T t f (G.y t v) = 0) :
    ∀ t v, G.Pt t v → ∀ h ∈ G.Kker T t v, G.nu t v h l = 0 →
      (∃ w₂ ∈ G.Kker T t v, G.nu t v w₂ l ≠ 0) → Fev T t f (G.y t v + h) = 0 := by
  classical
  have hn := hn3
  obtain ⟨c, hc, hpkT⟩ := _root_.S3.generic_package_trio hHol T hUT hn3 Rsp G hG hsep hb4
  have hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hG.1
  obtain ⟨x, hx, hxρ⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - G.v₀‖ < G.ρ := by
    have hd := dense_eval_ne_zero hc
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} :=
      isOpen_lt ((differentiable_projE'.continuous).sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by
      show ‖projE' G.v₀ - G.v₀‖ < G.ρ
      rw [projE'_of_mem hv₀, sub_self, norm_zero]; exact hG.2.2.1⟩
    exact ⟨x, hx', hx⟩
  obtain ⟨δ₀, hδ₀, hpk⟩ := hpkT x hx hxρ
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  obtain ⟨t₀, v₀, hpt0, δ, hδ, hvan⟩ := S3.gauss_vanish_local hHol hGauss hn hG hsep hv₁ hδ₀ hpk l hf
    (fun t v h => hvanG t v (hpk t v h).1)
  set A : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := {b | ∀ w₁ ∈ G.Kker T b.1 (projE' b.2),
    ∀ w₂ ∈ G.Kker T b.1 (projE' b.2), MvPolynomial.eval (chartPt T G (piE b) (combo G (piE b) l w₁ w₂)) f = 0}
  have hmain : Om G ⊆ A := by
    refine subset_of_spread (isPreconnected_Om G) ?_ ?_
    · intro b hb
      obtain ⟨J, r, hr, hsub, hfr⟩ := local_frame hn hG hb
      refine ⟨Metric.ball b r, Metric.ball_mem_nhds b hr, ?_⟩
      rintro ⟨y, hy, hyA⟩
      have hev : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)) in 𝓝 (y, (0, 0)),
          PsiF T hn J G f l x = 0 := by
        have h1 := (isOpen_interior.eventually_mem hyA).and (Metric.isOpen_ball.eventually_mem hy)
        have h2 := (continuous_fst.continuousAt (x := ((y, (0, 0)) :
          (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ))))).eventually h1
        filter_upwards [h2] with x hx
        exact interior_subset hx.1 _ ((hfr x.1 hx.2).1 x.2.1) _ ((hfr x.1 hx.2).1 x.2.2)
      exact fun b' hb' => ball_spread hHol hn hG f l hsub hfr (x₀ := (y, (0, 0))) hy hev b' hb'
    · have hPt0 := (hpk t₀ v₀ hpt0).1
      obtain ⟨hb₀, hpv₀⟩ := Om_of_pt hPt0
      obtain ⟨J, r', hr', hsub, hfr⟩ := local_frame hn hG hb₀
      have hb₀' : (t₀, v₀) ∈ Metric.ball (t₀, v₀) r' := Metric.mem_ball_self hr'
      have hpi₀ : piE (t₀, v₀) = (t₀, v₀) := by show (t₀, projE' v₀) = (t₀, v₀); rw [hpv₀]
      obtain ⟨ht0pos, ht0δ, hv0E, hv0δ⟩ := hpt0
      have ht0pos' : 0 < ‖t₀‖ := ht0pos
      have ht0δ' : ‖t₀‖ < δ₀ := ht0δ
      have hv0δ' : ‖v₀ - v₁‖ < δ₀ := hv0δ
      set ρs := min (min (‖t₀‖ / 2) ((δ₀ - ‖t₀‖) / 2)) (min ((δ₀ - ‖v₀ - v₁‖) / 2) δ)
      have hρs : 0 < ρs := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) hδ)
      refine ⟨(t₀, v₀), hb₀, mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds _ hr') ?_)⟩
      refine fun b' hb' => ball_spread hHol hn hG f l hsub hfr (x₀ := ((t₀, v₀), (0, 0))) hb₀' ?_ b' hb'
      have hpd : DifferentiableAt ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) ×
          ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)) => piE x.1) ((t₀, v₀), (0, 0)) :=
        (differentiable_piE _).comp _ differentiableAt_fst
      have e1 : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)) in
          𝓝 ((t₀, v₀), (0, 0)), x.1 ∈ Metric.ball (t₀, v₀) r' :=
        (continuous_fst.continuousAt (x := (((t₀, v₀), (0, 0)) :
          (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ))))).eventually
            (Metric.ball_mem_nhds _ hr')
      have e2 : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)) in
          𝓝 ((t₀, v₀), (0, 0)), piE x.1 ∈ Metric.ball (t₀, v₀) ρs := by
        have h5 : ∀ᶠ y in 𝓝 (piE (t₀, v₀)), y ∈ Metric.ball (t₀, v₀) ρs := by
          rw [hpi₀]; exact Metric.ball_mem_nhds _ hρs
        exact hpd.continuousAt.eventually h5
      filter_upwards [e1, e2] with x h1 h2
      rw [Metric.mem_ball, dist_eq_norm] at h2
      have hdt : ‖(piE x.1).1 - t₀‖ < ρs := lt_of_le_of_lt (norm_fst_le (piE x.1 - (t₀, v₀))) h2
      have hdv : ‖(piE x.1).2 - v₀‖ < ρs := lt_of_le_of_lt (norm_snd_le (piE x.1 - (t₀, v₀))) h2
      have hρ1 : ρs ≤ ‖t₀‖ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hρ2 : ρs ≤ (δ₀ - ‖t₀‖) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hρ3 : ρs ≤ (δ₀ - ‖v₀ - v₁‖) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hρ4 : ρs ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
      set t := (piE x.1).1
      set v := (piE x.1).2
      have htn : ‖t₀‖ ≤ ‖t‖ + ‖t - t₀‖ := by
        calc ‖t₀‖ = ‖t - (t - t₀)‖ := by congr 1; abel
          _ ≤ ‖t‖ + ‖t - t₀‖ := norm_sub_le _ _
      have htn' : ‖t‖ ≤ ‖t₀‖ + ‖t - t₀‖ := by
        calc ‖t‖ = ‖t₀ + (t - t₀)‖ := by congr 1; abel
          _ ≤ ‖t₀‖ + ‖t - t₀‖ := norm_add_le _ _
      have hvn : ‖v - v₁‖ ≤ ‖v - v₀‖ + ‖v₀ - v₁‖ := by
        calc ‖v - v₁‖ = ‖(v - v₀) + (v₀ - v₁)‖ := by congr 1; abel
          _ ≤ ‖v - v₀‖ + ‖v₀ - v₁‖ := norm_add_le _ _
      have hvE : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem _
      have hsubp : (G.sub v₁ δ₀).Pt t v :=
        ⟨by linarith, by show ‖t‖ < δ₀; linarith, hvE, by show ‖v - v₁‖ < δ₀; linarith⟩
      obtain ⟨-, Q, -⟩ := hpk t v hsubp
      have hK1 := (hfr x.1 h1).1 x.2.1
      have hK2 := (hfr x.1 h1).1 x.2.2
      have hq : G.y t v + combo G (piE x.1) l (kapF T hn J G (x.1, x.2.1)) (kapF T hn J G (x.1, x.2.2)) ∈
          G.Kker T t v := by
        refine GoodPt.Kker_add Q.y_mem_K (GoodPt.Kker_sub (GoodPt.Kker_smul _ hK1) (GoodPt.Kker_smul _ hK2))
      have hqν : G.nu t v (G.y t v + combo G (piE x.1) l (kapF T hn J G (x.1, x.2.1))
          (kapF T hn J G (x.1, x.2.2))) l = 0 := by
        rw [← nuL_apply, map_add, Pi.add_apply, nuL_apply, nuL_apply, Q.νy]
        have := nu_combo G (piE x.1) l (kapF T hn J G (x.1, x.2.1)) (kapF T hn J G (x.1, x.2.2))
        simp only [Pi.zero_apply, zero_add]; exact this
      exact hvan t v hsubp (by linarith) (by linarith) _ hq hqν
  intro t v hPt h hh hhν ⟨w₂, hw₂, hw₂ν⟩
  obtain ⟨hb, hpv⟩ := Om_of_pt hPt
  have hpi : piE (t, v) = (t, v) := by show (t, projE' v) = (t, v); rw [hpv]
  have hA := hmain hb ((G.nu t v w₂ l)⁻¹ • h) (by rw [show (t, v).2 = v from rfl, hpv]; exact GoodPt.Kker_smul _ hh)
    w₂ (by rw [show (t, v).2 = v from rfl, hpv]; exact hw₂)
  rw [hpi] at hA
  have hcombo : combo G (t, v) l ((G.nu t v w₂ l)⁻¹ • h) w₂ = h := by
    simp only [combo, nu_smul, hhν, mul_zero, zero_smul, sub_zero, smul_smul, mul_inv_cancel₀ hw₂ν, one_smul]
  rw [hcombo] at hA
  exact hA

/-- **`PtVanish` in chart form on the whole chart**: at chart points with `y ∈ H₀` and `ν_l ≢ 0` on `K`,
`f_l(e^t, Z_t q) = 0` for every `q ∈ H₀(t, v)` -/
theorem ptVanish_spreadT (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hUT : twoR T ≤ twoK T + 2)
    (hn3 : Nonempty3 m₁ m₂ m₃) (hb4 : bDs T = bEs T)
    {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G) (hsep : Sep G)
    (l : Fin 3) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    (hvanG : ∀ t v, G.Pt t v → Fev T t f (G.y t v) = 0) :
    ∀ t v, G.Pt t v → G.y t v ∈ G.H0 T t v → (∃ w₂ ∈ G.Kker T t v, G.nu t v w₂ l ≠ 0) →
      ∀ q ∈ G.H0 T t v, Fev T t f q = 0 := by
  intro t v hPt hyH hw q hq
  have h := gauss_vanish_spreadT hHol hGauss hUT hn3 hb4 hG hsep l hf hvanG t v hPt (q - G.y t v)
    (GoodPt.Kker_sub hq.1 hyH.1) (by
      have h1 : G.nu t v q = 0 := hq.2
      have h2 : G.nu t v (G.y t v) = 0 := hyH.2
      rw [← nuL_apply, map_sub, Pi.sub_apply, nuL_apply, nuL_apply, h1, h2]; simp) hw
  rwa [add_sub_cancel] at h

end S3.VC
