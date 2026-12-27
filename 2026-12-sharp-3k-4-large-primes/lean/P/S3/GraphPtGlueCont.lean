import P.S3.GraphPtContC
import P.S3.GraphPtGlueDefs

/-!
# S3/GraphPtGlueCont — the glue of the seed: spreading from generic points of one bundle ball to the whole bundle

* `bundle_spread`: block C for one function `PhiF` (the proof of `rootAllB_of_rootSeedB`, for any `Y`, `N`, `i`),
  from vanishing near one point of a frame.
* `gen_all` (**generic ⇒ all**): if the bundle map is not contained in `{P = 0}` and `N(p)(betaF) = 0` at the
  points of ONE bundle ball where `P(p) ≠ 0`, then `N(p)(betaF) = 0` at every bundle point with `ν_i(w) ≠ 0`.
  (Identity theorem on a convex frame domain for the two holomorphic functions `PhiF N` and `P ∘ p`, whose product
  vanishes near a point: one of them vanishes identically.)
* `dense_of_dom`: hence the second hypothesis of `SeedSelAt` at every bundle point.
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "XX" => (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)

theorem PhiF_C (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → R) (P : R) (i : Fin 3)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (w : Idx m₁ m₂ m₃ → ℂ) :
    PhiF T G Y (Polynomial.C P) i z w = MvPolynomial.eval (chartPt T G z w) P := by
  simp [PhiF, homEval]

/-- block C for one function: vanishing near one point of a frame gives vanishing on the whole bundle -/
theorem bundle_spread (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G)
    (Y : Idx m₁ m₂ m₃ → R) (N : Polynomial R) (i : Fin 3)
    {b : ℂ × (Idx m₁ m₂ m₃ → ℂ)} {J : Finset (Idx m₁ m₂ m₃)} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball b r ⊆ Om G)
    (hfr : ∀ b' ∈ Metric.ball b r, (∀ e, kapF T hn J G (b', e) ∈ G.Kker T b'.1 (projE' b'.2)) ∧
      ∀ w ∈ G.Kker T b'.1 (projE' b'.2), ∃ e, w = kapF T hn J G (b', e))
    {x₀ : XX} (hx₀ : x₀.1 ∈ Metric.ball b r)
    (h0 : ∀ᶠ x in 𝓝 x₀, PhiF T G Y N i (piE x.1) (kapF T hn J G x) = 0) :
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker T t v → PhiF T G Y N i (t, v) w = 0 := by
  have hmain : Om G ⊆ {b : ℂ × (Idx m₁ m₂ m₃ → ℂ) | ∀ w ∈ G.Kker T b.1 (projE' b.2),
      PhiF T G Y N i (piE b) w = 0} := by
    refine subset_of_spread (isPreconnected_Om G) ?_ ?_
    · intro b hb
      obtain ⟨J, r, hr, hsub, hfr⟩ := local_frame hn hG hb
      refine ⟨Metric.ball b r, Metric.ball_mem_nhds b hr, ?_⟩
      rintro ⟨y, hy, hyA⟩
      have hev : ∀ᶠ x : XX in 𝓝 (y, 0), PhiF T G Y N i (piE x.1) (kapF T hn J G x) = 0 := by
        have h1 := (isOpen_interior.eventually_mem hyA).and (Metric.isOpen_ball.eventually_mem hy)
        have h2 := (continuous_fst.continuousAt (x := ((y, 0) : XX))).eventually h1
        filter_upwards [h2] with x hx
        exact interior_subset hx.1 _ ((hfr x.1 hx.2).1 x.2)
      exact fun b' hb' => frame_spread hHol hn hG Y N i hsub hfr (x₀ := (y, 0)) hy hev b' hb'
    · refine ⟨b, hsub (Metric.mem_ball_self hr),
        mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds _ hr) ?_)⟩
      exact fun b' hb' => frame_spread hHol hn hG Y N i hsub hfr hx₀ h0 b' hb'
  intro t v w hpt hw
  obtain ⟨hb, hpv⟩ := Om_of_pt hpt
  have hz := hmain hb w (by show w ∈ G.Kker T t (projE' v); rw [hpv]; exact hw)
  have hpi : piE (t, v) = (t, v) := by show (t, projE' v) = (t, v); rw [hpv]
  rwa [hpi] at hz

/-- frame coordinates around a bundle point: near the point all frame points lie in the bundle ball -/
theorem frame_near (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G)
    {t₀ : ℂ} {v₀ w₀ : Idx m₁ m₂ m₃ → ℂ} {r : ℝ} (hr : 0 < r) (hpt₀ : G.Pt t₀ v₀)
    (hw₀ : w₀ ∈ G.Kker T t₀ v₀) (hν₀ : ∀ i, G.nu t₀ v₀ w₀ i ≠ 0) :
    ∃ (J : Finset (Idx m₁ m₂ m₃)) (r' : ℝ) (e₀ : Idx m₁ m₂ m₃ → ℂ), 0 < r' ∧
      Metric.ball (t₀, v₀) r' ⊆ Om G ∧
      (∀ b' ∈ Metric.ball (t₀, v₀) r', (∀ e, kapF T hn J G (b', e) ∈ G.Kker T b'.1 (projE' b'.2)) ∧
        ∀ w ∈ G.Kker T b'.1 (projE' b'.2), ∃ e, w = kapF T hn J G (b', e)) ∧
      ∀ᶠ x : XX in 𝓝 ((t₀, v₀), e₀), x.1 ∈ Metric.ball (t₀, v₀) r' ∧
        BNear T G t₀ v₀ w₀ r (piE x.1).1 (piE x.1).2 (kapF T hn J G x) := by
  obtain ⟨hb₀, hpv₀⟩ := Om_of_pt hpt₀
  obtain ⟨J, r', hr', hsub, hfr⟩ := local_frame hn hG hb₀
  have hb₀' : (t₀, v₀) ∈ Metric.ball (t₀, v₀) r' := Metric.mem_ball_self hr'
  have hw₀' : w₀ ∈ G.Kker T t₀ (projE' v₀) := by rw [hpv₀]; exact hw₀
  obtain ⟨e₀, he₀⟩ := (hfr _ hb₀').2 w₀ hw₀'
  have hpi₀ : piE (t₀, v₀) = (t₀, v₀) := by show (t₀, projE' v₀) = (t₀, v₀); rw [hpv₀]
  refine ⟨J, r', e₀, hr', hsub, hfr, ?_⟩
  have hbox₀ : piE (((t₀, v₀), e₀) : XX).1 ∈ box G := box_of_Om hb₀
  have hkd := differentiableAt_kapF (T := T) hn J hG hbox₀
  have hpd : DifferentiableAt ℂ (fun x : XX => piE x.1) ((t₀, v₀), e₀) :=
    (differentiable_piE _).comp _ differentiableAt_fst
  have e1 : ∀ᶠ x : XX in 𝓝 ((t₀, v₀), e₀), x.1 ∈ Metric.ball (t₀, v₀) r' :=
    (continuous_fst.continuousAt (x := (((t₀, v₀), e₀) : XX))).eventually (Metric.ball_mem_nhds _ hr')
  have e2 : ∀ᶠ x : XX in 𝓝 ((t₀, v₀), e₀), piE x.1 ∈ Metric.ball (t₀, v₀) r := by
    have h5 : ∀ᶠ y in 𝓝 (piE (t₀, v₀)), y ∈ Metric.ball (t₀, v₀) r := by
      rw [hpi₀]; exact Metric.ball_mem_nhds _ hr
    exact hpd.continuousAt.eventually h5
  have e3 : ∀ᶠ x : XX in 𝓝 ((t₀, v₀), e₀), kapF T hn J G x ∈ Metric.ball w₀ r := by
    have h5 : ∀ᶠ y in 𝓝 (kapF T hn J G ((t₀, v₀), e₀)), y ∈ Metric.ball w₀ r := by
      rw [← he₀]; exact Metric.ball_mem_nhds _ hr
    exact hkd.continuousAt.eventually h5
  have e4 : ∀ j, ∀ᶠ x : XX in 𝓝 ((t₀, v₀), e₀),
      G.nu (piE x.1).1 (piE x.1).2 (kapF T hn J G x) j ≠ 0 := fun j => by
    refine (differentiableAt_nu_fam hHol hG (zf := fun x : XX => piE x.1) hbox₀ hpd hkd
      j).continuousAt.eventually_ne ?_
    show G.nu t₀ (projE' v₀) (kapF T hn J G ((t₀, v₀), e₀)) j ≠ 0
    rw [← he₀, hpv₀]; exact hν₀ j
  filter_upwards [e1, e2, e3, Filter.eventually_all.2 e4] with x h1 h2 h3 h4
  have hK := (hfr x.1 h1).1 x.2
  rw [Metric.mem_ball, dist_eq_norm] at h2 h3
  exact ⟨h1, lt_of_le_of_lt (norm_fst_le (piE x.1 - (t₀, v₀))) h2,
    lt_of_le_of_lt (norm_snd_le (piE x.1 - (t₀, v₀))) h2, h3, pt_of_Om (hsub h1), hK, h4⟩

/-- **generic ⇒ all**: vanishing at the points of one bundle ball where `P ≠ 0` gives vanishing on the bundle -/
theorem gen_all (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (P : R)
    (hP : ∃ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v ∧ w ∈ G.Kker T t v ∧
      MvPolynomial.eval (ptOf T t (G.y t v + w)) P ≠ 0)
    (Y : Idx m₁ m₂ m₃ → R) (N : Polynomial R) (i : Fin 3)
    {t₀ : ℂ} {v₀ w₀ : Idx m₁ m₂ m₃ → ℂ} {r : ℝ} (hr : 0 < r) (hpt₀ : G.Pt t₀ v₀)
    (hw₀ : w₀ ∈ G.Kker T t₀ v₀) (hν₀ : ∀ i, G.nu t₀ v₀ w₀ i ≠ 0)
    (h : ∀ t v w, BNear T G t₀ v₀ w₀ r t v w → MvPolynomial.eval (ptOf T t (G.y t v + w)) P ≠ 0 →
      (N.map (MvPolynomial.eval (ptOf T t (G.y t v + w)))).eval
        (betaF T G t v w i fun a => MvPolynomial.eval (ptOf T t (G.y t v + w)) (Y a)) = 0) :
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker T t v → G.nu t v w i ≠ 0 →
      (N.map (MvPolynomial.eval (ptOf T t (G.y t v + w)))).eval
        (betaF T G t v w i fun a => MvPolynomial.eval (ptOf T t (G.y t v + w)) (Y a)) = 0 := by
  obtain ⟨J, r', e₀, hr', hsub, hfr, hev⟩ := frame_near hHol hn hG hr hpt₀ hw₀ hν₀
  have hfin : ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker T t v →
      PhiF T G Y N i (t, v) w = 0 := by
    by_cases hg : ∀ᶠ x : XX in 𝓝 ((t₀, v₀), e₀),
        MvPolynomial.eval (chartPt T G (piE x.1) (kapF T hn J G x)) P = 0
    · exfalso
      obtain ⟨t, v, w, hpt, hw, hne⟩ := hP
      have hz := bundle_spread hHol hn hG Y (Polynomial.C P) i hr' hsub hfr
        (x₀ := ((t₀, v₀), e₀)) (Metric.mem_ball_self hr')
        (by filter_upwards [hg] with x hx; rw [PhiF_C]; exact hx) t v w hpt hw
      rw [PhiF_C] at hz
      exact hne hz
    · have hfreq : ∃ᶠ x : XX in 𝓝 ((t₀, v₀), e₀),
          MvPolynomial.eval (chartPt T G (piE x.1) (kapF T hn J G x)) P ≠ 0 := Filter.not_eventually.1 hg
      obtain ⟨x₁, hx₁, hev₁⟩ := (hfreq.and_eventually hev.eventually_nhds).exists
      have hx₁b : x₁.1 ∈ Metric.ball (t₀, v₀) r' := hev₁.self_of_nhds.1
      have hbox₁ : piE x₁.1 ∈ box G := box_of_Om (hsub hx₁b)
      have hkd := differentiableAt_kapF (T := T) hn J hG hbox₁
      have hpd : DifferentiableAt ℂ (fun x : XX => piE x.1) x₁ :=
        (differentiable_piE _).comp _ differentiableAt_fst
      have hgd : DifferentiableAt ℂ (fun x : XX =>
          MvPolynomial.eval (chartPt T G (piE x.1) (kapF T hn J G x)) P) x₁ :=
        differentiableAt_mvEval P (differentiableAt_chartPt (T := T) hG hbox₁ hpd hkd)
      have hne := hgd.continuousAt.eventually_ne hx₁
      refine bundle_spread hHol hn hG Y N i hr' hsub hfr (x₀ := x₁) hx₁b ?_
      filter_upwards [hne, hev₁] with x hx hB
      rw [PhiF_eq T G Y N (hB.2.2.2.2.2.2 i)]
      exact mul_eq_zero_of_right _ (h _ _ _ hB.2 hx)
  intro t v w hpt hw hν
  have hz := hfin t v w hpt hw
  rw [PhiF_eq T G Y N (z := (t, v)) hν] at hz
  exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hν)

/-- the bundle map is Zariski dense near every bundle point as soon as it is not contained in a hypersurface -/
theorem dense_of_dom (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (P : R)
    (hP : ∃ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v ∧ w ∈ G.Kker T t v ∧
      MvPolynomial.eval (ptOf T t (G.y t v + w)) P ≠ 0)
    {t₀ : ℂ} {v₀ w₀ : Idx m₁ m₂ m₃ → ℂ} {r : ℝ} (hr : 0 < r) (hpt₀ : G.Pt t₀ v₀)
    (hw₀ : w₀ ∈ G.Kker T t₀ v₀) (hν₀ : ∀ i, G.nu t₀ v₀ w₀ i ≠ 0) :
    ∃ t v w, BNear T G t₀ v₀ w₀ r t v w ∧ MvPolynomial.eval (ptOf T t (G.y t v + w)) P ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨J, r', e₀, hr', hsub, hfr, hev⟩ := frame_near hHol hn hG hr hpt₀ hw₀ hν₀
  obtain ⟨t, v, w, hpt, hw, hne⟩ := hP
  have hz := bundle_spread hHol hn hG (fun _ => 0) (Polynomial.C P) 0 hr' hsub hfr
    (x₀ := ((t₀, v₀), e₀)) (Metric.mem_ball_self hr')
    (by filter_upwards [hev] with x hx; rw [PhiF_C]; exact hcon _ _ _ hx.2) t v w hpt hw
  rw [PhiF_C] at hz
  exact hne hz

end S3.GPt
#print axioms S3.GPt.gen_all
#print axioms S3.GPt.dense_of_dom
