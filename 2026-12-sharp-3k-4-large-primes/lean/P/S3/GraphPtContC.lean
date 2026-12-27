import P.S3.GraphPtContB
import P.S3.FocalExists

/-!
# S3/GraphPtContC — block C: the continuation, for the corrected statements

**`rootAllB_of_rootSeedB`**: `S3.HolFDeriv → RootSeedB MM S3 ED sℓ → RootAllB MM S3 ED sℓ`, and
**`rootAll_of_rootSeedB`**: `S3.HolFDeriv → RootSeedB MM S3 ED sℓ → RootAll MM S3 ED sℓ`.

Proof. Fix a chart, `Y`, `N`, `i`. The function `PhiF (t, v) w = ν_i(w)^n N(p)(ν_i(Z_t⁻¹ Y(p)) / ν_i(w))`
(denominators cleared) is defined for every `w`. Let `A` be the set of `b = (t, u)` in the domain `Om G` such that
`PhiF (t, π_E u) ·` vanishes on the whole kernel `K_y`. Near every point of `Om G` the kernel has a frame
`kapF` (`S3.kv`, a principal block), linear in `e ∈ ℂ^D` and holomorphic in `b`; on `ball × ℂ^D` (convex) the
identity theorem `eqOn_zero_of_convex` applies. Hence `A` spreads over these balls (`frame_spread`), and
`Om G` is preconnected (`subset_of_spread`). The seed gives one ball inside `A`.

`S3.HolFDeriv` (Hörmander §2.2, named in ChartNormalGen.lean) is used for the holomorphy of `ν` in `(t, v)`.
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- a kernel frame on a ball around every point of the domain -/
theorem local_frame (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) {b : ℂ × (Idx m₁ m₂ m₃ → ℂ)}
    (hb : b ∈ Om G) :
    ∃ J : Finset (Idx m₁ m₂ m₃), ∃ r : ℝ, 0 < r ∧ Metric.ball b r ⊆ Om G ∧ ∀ b' ∈ Metric.ball b r,
      (∀ e, kapF T hn J G (b', e) ∈ G.Kker T b'.1 (projE' b'.2)) ∧
      ∀ w ∈ G.Kker T b'.1 (projE' b'.2), ∃ e, w = kapF T hn J G (b', e) := by
  obtain ⟨J, -, -, hev⟩ := exists_block hn hG (pt_of_Om hb)
  have hev' := (differentiable_piE.continuous.continuousAt (x := b)).eventually hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (((isOpen_Om G).eventually_mem hb).and hev')
  refine ⟨J, r, hr, fun b' hb' => (hball b' hb').1, fun b' hb' => ?_⟩
  obtain ⟨hO, hR⟩ := hball b' hb'
  have ht : (piE b').1 ≠ 0 := norm_pos_iff.1 hO.1.1
  have hv : (piE b').2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem _
  obtain ⟨h1, h2⟩ := hR ht hv
  exact ⟨fun e => (mem_Kker_iff G T _ _ _).2 (kv_ker T hn (z := piE b') hv ht h1 h2 e),
    fun w hw => exists_kv T hn (z := piE b') hv ht h2 ((mem_Kker_iff G T _ _ _).1 hw)⟩

/-- vanishing near one point of `ball × ℂ^D` gives vanishing on the kernels over the whole ball -/
theorem frame_spread (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (i : Fin 3)
    {b : ℂ × (Idx m₁ m₂ m₃ → ℂ)} {J : Finset (Idx m₁ m₂ m₃)} {r : ℝ} (hsub : Metric.ball b r ⊆ Om G)
    (hfr : ∀ b' ∈ Metric.ball b r, (∀ e, kapF T hn J G (b', e) ∈ G.Kker T b'.1 (projE' b'.2)) ∧
      ∀ w ∈ G.Kker T b'.1 (projE' b'.2), ∃ e, w = kapF T hn J G (b', e))
    {x₀ : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)} (hx₀ : x₀.1 ∈ Metric.ball b r)
    (h0 : ∀ᶠ x in 𝓝 x₀, PhiF T G Y N i (piE x.1) (kapF T hn J G x) = 0) :
    ∀ b' ∈ Metric.ball b r, ∀ w ∈ G.Kker T b'.1 (projE' b'.2), PhiF T G Y N i (piE b') w = 0 := by
  have hS : IsOpen (Metric.ball b r ×ˢ (Set.univ : Set (Idx m₁ m₂ m₃ → ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hc : Convex ℝ (Metric.ball b r ×ˢ (Set.univ : Set (Idx m₁ m₂ m₃ → ℂ))) :=
    (convex_ball b r).prod convex_univ
  have hF : DifferentiableOn ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) =>
      PhiF T G Y N i (piE x.1) (kapF T hn J G x)) (Metric.ball b r ×ˢ Set.univ) := fun x hx =>
    (differentiableAt_PhiF hHol hG Y N i
      (zf := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) => piE x.1) (wf := kapF T hn J G)
      (box_of_Om (hsub hx.1)) ((differentiable_piE _).comp x differentiableAt_fst)
      (differentiableAt_kapF hn J hG (box_of_Om (hsub hx.1)))).differentiableWithinAt
  have hz := eqOn_zero_of_convex hS hc hF (y := x₀) ⟨hx₀, trivial⟩ h0
  intro b' hb' w hw
  obtain ⟨e, rfl⟩ := (hfr b' hb').2 w hw
  exact hz (b', e) ⟨hb', trivial⟩

/-- **block C, corrected statements** -/
theorem rootAllB_of_rootSeedB (hHol : HolFDeriv) (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (ED : EigenData MM.T) (sℓ : Fin ED.n) (h : RootSeedB MM S3 ED sℓ) : RootAllB MM S3 ED sℓ := by
  intro G hG hsep t v w hpt hw hν i Y hY Q D N hQ hN
  have hn := nonempty3_of_MM MM
  have hmain : Om G ⊆ {b : ℂ × (Idx m₁ m₂ m₃ → ℂ) | ∀ w ∈ G.Kker MM.T b.1 (projE' b.2),
      PhiF MM.T G Y N i (piE b) w = 0} := by
    refine subset_of_spread (isPreconnected_Om G) ?_ ?_
    · intro b hb
      obtain ⟨J, r, hr, hsub, hfr⟩ := local_frame hn hG hb
      refine ⟨Metric.ball b r, Metric.ball_mem_nhds b hr, ?_⟩
      rintro ⟨y, hy, hyA⟩
      have hev : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 (y, 0),
          PhiF MM.T G Y N i (piE x.1) (kapF MM.T hn J G x) = 0 := by
        have h1 := (isOpen_interior.eventually_mem hyA).and (Metric.isOpen_ball.eventually_mem hy)
        have h2 := (continuous_fst.continuousAt
          (x := ((y, 0) : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)))).eventually h1
        filter_upwards [h2] with x hx
        exact interior_subset hx.1 _ ((hfr x.1 hx.2).1 x.2)
      exact fun b' hb' => frame_spread hHol hn hG Y N i hsub hfr (x₀ := (y, 0)) hy hev b' hb'
    · obtain ⟨t₀, v₀, w₀, r, hr, hpt₀, hw₀, hν₀, hseed⟩ := h G hG hsep
      obtain ⟨hb₀, hpv₀⟩ := Om_of_pt hpt₀
      obtain ⟨J, r', hr', hsub, hfr⟩ := local_frame hn hG hb₀
      have hb₀' : (t₀, v₀) ∈ Metric.ball (t₀, v₀) r' := Metric.mem_ball_self hr'
      have hw₀' : w₀ ∈ G.Kker MM.T t₀ (projE' v₀) := by rw [hpv₀]; exact hw₀
      obtain ⟨e₀, he₀⟩ := (hfr _ hb₀').2 w₀ hw₀'
      have hpi₀ : piE (t₀, v₀) = (t₀, v₀) := by show (t₀, projE' v₀) = (t₀, v₀); rw [hpv₀]
      refine ⟨(t₀, v₀), hb₀, mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds _ hr') ?_)⟩
      refine fun b' hb' => frame_spread hHol hn hG Y N i hsub hfr (x₀ := ((t₀, v₀), e₀)) hb₀' ?_ b' hb'
      have hbox₀ : piE (((t₀, v₀), e₀) : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)).1 ∈ box G :=
        box_of_Om hb₀
      have hkd := differentiableAt_kapF (T := MM.T) hn J hG hbox₀
      have hpd : DifferentiableAt ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) => piE x.1)
          ((t₀, v₀), e₀) := (differentiable_piE _).comp _ differentiableAt_fst
      have e1 : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 ((t₀, v₀), e₀),
          x.1 ∈ Metric.ball (t₀, v₀) r' :=
        (continuous_fst.continuousAt (x := (((t₀, v₀), e₀) :
          (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)))).eventually (Metric.ball_mem_nhds _ hr')
      have e2 : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 ((t₀, v₀), e₀),
          piE x.1 ∈ Metric.ball (t₀, v₀) r := by
        have h5 : ∀ᶠ y in 𝓝 (piE (t₀, v₀)), y ∈ Metric.ball (t₀, v₀) r := by
          rw [hpi₀]; exact Metric.ball_mem_nhds _ hr
        exact hpd.continuousAt.eventually h5
      have e3 : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 ((t₀, v₀), e₀),
          kapF MM.T hn J G x ∈ Metric.ball w₀ r := by
        have h5 : ∀ᶠ y in 𝓝 (kapF MM.T hn J G ((t₀, v₀), e₀)), y ∈ Metric.ball w₀ r := by
          rw [← he₀]; exact Metric.ball_mem_nhds _ hr
        exact hkd.continuousAt.eventually h5
      have e4 : ∀ j, ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 ((t₀, v₀), e₀),
          G.nu (piE x.1).1 (piE x.1).2 (kapF MM.T hn J G x) j ≠ 0 := fun j => by
        refine (differentiableAt_nu_fam hHol hG
          (zf := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) => piE x.1) hbox₀ hpd hkd
          j).continuousAt.eventually_ne ?_
        show G.nu t₀ (projE' v₀) (kapF MM.T hn J G ((t₀, v₀), e₀)) j ≠ 0
        rw [← he₀, hpv₀]; exact hν₀ j
      filter_upwards [e1, e2, e3, Filter.eventually_all.2 e4] with x h1 h2 h3 h4
      have hK := (hfr x.1 h1).1 x.2
      rw [PhiF_eq MM.T G Y N (h4 i)]
      rw [Metric.mem_ball, dist_eq_norm] at h2 h3
      have hs := hseed (piE x.1).1 (piE x.1).2 (kapF MM.T hn J G x)
        (lt_of_le_of_lt (norm_fst_le (piE x.1 - (t₀, v₀))) h2)
        (lt_of_le_of_lt (norm_snd_le (piE x.1 - (t₀, v₀))) h2) h3 (pt_of_Om (hsub h1)) hK h4 i Y hY Q D N hQ hN
      exact mul_eq_zero_of_right _ hs
  obtain ⟨hb, hpv⟩ := Om_of_pt hpt
  have hz := hmain hb w (by show w ∈ G.Kker MM.T t (projE' v); rw [hpv]; exact hw)
  have hpi : piE (t, v) = (t, v) := by show (t, projE' v) = (t, v); rw [hpv]
  rw [hpi, PhiF_eq MM.T G Y N (z := (t, v)) (hν i)] at hz
  exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ (hν i))

/-- **block C**: the corrected seed gives (R) everywhere in the form of the cut -/
theorem rootAll_of_rootSeedB (hHol : HolFDeriv) (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (ED : EigenData MM.T) (sℓ : Fin ED.n) (h : RootSeedB MM S3 ED sℓ) : RootAll MM S3 ED sℓ :=
  rootAll_of_rootAllB (rootAllB_of_rootSeedB hHol MM S3 ED sℓ h)

end S3.GPt
