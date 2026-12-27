import P.S3.Mult17GVanish
import P.S3.GraphPtContA

/-!
# S3/Mult17GVanishC — `PtVanish` propagated from the Gauss ball to the whole parameter domain

`gauss_vanish_spread`: for a focal chart `G` with separation whose graph lies in `{f_l = 0}` (and the hypotheses of the
tangency proof's generic package), `f_l(e^t, Z_t(y + h)) = 0` for every `(t, v) ∈` the chart, every
`h ∈ K(t, v) ∩ ker ν_l`, at points where `ν_l` is not identically zero on `K(t, v)`.

Proof: the seed is `gauss_vanish_local` near the Gauss base point (with `ν_l(y) = 0`, `y ∈ K` at good points); the
holomorphic function `Ψ(b, e₁, e₂) = f(e^t, Z_t(y + ν_l(w₂) w₁ − ν_l(w₁) w₂))`, `w_j = κ_J(b) e_j` (kernel frame),
vanishes near the seed, hence on each frame ball (identity theorem on a convex set), hence on the preconnected domain
`Om G` (`subset_of_spread`); every `h ∈ K ∩ ker ν_l` is `ν_l(w₂) h − ν_l(h) w₂` with `ν_l(w₂) = 1`.

The domain `Om`, `piE`, the kernel frame `kapF`, `local_frame` and the differentiability lemmas are copied from
the GraphPtContB/C (namespace `S3.VC`): those files cannot be imported together with the tangency files
(`S3.pderiv_eq_zero_of_onlyList` is declared in both TanCalc and ProjKernel).
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.VC

open S3.GPt

variable {m₁ m₂ m₃ : ℕ}

/-! ### the domain -/

/-- `(t, u) ↦ (t, π_E u)` -/
def piE (b : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ℂ × (Idx m₁ m₂ m₃ → ℂ) := (b.1, projE' b.2)

theorem projE'_eq_clm : (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) =
    LinearMap.toContinuousLinearMap
      (Matrix.mulVecLin (Fuchs.projZ ℂ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)) := by
  funext x; rw [projE'_eq_projZ]; rfl

theorem differentiable_projE' : Differentiable ℂ (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) := by
  rw [projE'_eq_clm]; exact ContinuousLinearMap.differentiable _

theorem differentiable_piE : Differentiable ℂ (piE : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ × (Idx m₁ m₂ m₃ → ℂ)) :=
  differentiable_fst.prodMk (differentiable_projE'.comp differentiable_snd)

/-- the parameter domain `{0 < |t| < ε} × π_E⁻¹(ball)` -/
def Om (G : FocalChart m₁ m₂ m₃) : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) :=
  {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < G.ε} ×ˢ (projE' ⁻¹' Metric.ball G.v₀ G.ρ)

theorem isOpen_Om (G : FocalChart m₁ m₂ m₃) : IsOpen (Om G) := by
  show IsOpen (({t : ℂ | 0 < ‖t‖} ∩ {t : ℂ | ‖t‖ < G.ε}) ×ˢ (projE' ⁻¹' Metric.ball G.v₀ G.ρ))
  exact ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).prod
    (Metric.isOpen_ball.preimage differentiable_projE'.continuous)

theorem isPreconnected_Om (G : FocalChart m₁ m₂ m₃) : IsPreconnected (Om G) := by
  have hc : Convex ℝ ((projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) ⁻¹' Metric.ball G.v₀ G.ρ) := by
    rw [projE'_eq_clm]
    exact (convex_ball G.v₀ G.ρ).linear_preimage
      ((Matrix.mulVecLin (Fuchs.projZ ℂ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)).restrictScalars ℝ)
  exact (isPreconnected_punctured _).prod hc.isPreconnected

theorem pt_of_Om {G : FocalChart m₁ m₂ m₃} {b : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hb : b ∈ Om G) :
    G.Pt b.1 (projE' b.2) :=
  ⟨hb.1.1, hb.1.2, projE'_mem _, by simpa [dist_eq_norm] using hb.2⟩

theorem box_of_Om {G : FocalChart m₁ m₂ m₃} {b : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hb : b ∈ Om G) : piE b ∈ box G :=
  pt_mem_box G (pt_of_Om hb)

theorem Om_of_pt {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) :
    (t, v) ∈ Om G ∧ projE' v = v := by
  have e := projE'_of_mem hpt.2.2.1
  refine ⟨⟨⟨hpt.1, hpt.2.1⟩, ?_⟩, e⟩
  show projE' v ∈ Metric.ball G.v₀ G.ρ
  rw [e]; simpa [dist_eq_norm] using hpt.2.2.2


/-- the point `(e^t, Z_t(y(t, v) + w))` (as `chartPt`, without `ptOf`) -/
def chartPt (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ))
    (w : Idx m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → ℂ :=
  fun o => Option.elim o (Complex.exp z.1) (fun a => Complex.exp (z.1 * (T.startOf a : ℂ)) * (G.y z.1 z.2 + w) a)

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {zf : X → ℂ × (Idx m₁ m₂ m₃ → ℂ)}
  {wf : X → Idx m₁ m₂ m₃ → ℂ} {x : X}

/-- `ν` along a differentiable family of points and vectors -/
theorem differentiableAt_nu_fam (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) (hz : zf x ∈ box G)
    (hzf : DifferentiableAt ℂ zf x) (hwf : DifferentiableAt ℂ wf x) (i : Fin 3) :
    DifferentiableAt ℂ (fun x => G.nu (zf x).1 (zf x).2 (wf x) i) x := by
  have e : ∀ x, G.nu (zf x).1 (zf x).2 (wf x) i =
      ∑ a, wf x a * G.nu (zf x).1 (zf x).2 (fun j => if a = j then 1 else 0) i := by
    intro x
    have h2 := congrFun (LinearMap.pi_apply_eq_sum_univ (nuL G (zf x).1 (zf x).2) (wf x)) i
    simpa [nuL_apply, Finset.sum_apply, smul_eq_mul] using h2
  rw [show (fun x => G.nu (zf x).1 (zf x).2 (wf x) i) = fun x =>
    ∑ a, wf x a * G.nu (zf x).1 (zf x).2 (fun j => if a = j then 1 else 0) i from funext e]
  refine DifferentiableAt.fun_sum fun a _ => (differentiableAt_pi.1 hwf a).mul ?_
  exact DifferentiableAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
    G.nu z.1 z.2 (fun j => if a = j then 1 else 0) i) x
    (differentiableAt_nu hHol hG hz (differentiableAt_const _) i) hzf

theorem differentiableAt_y (hG : IsFocalChart T Rsp G) {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) :
    DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.y z.1 z.2) z := by
  show DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
    z.2 + z.1 • ∑ l, pu G z l • (eVec l : Idx m₁ m₂ m₃ → ℂ)) z
  exact differentiableAt_snd.add (differentiableAt_fst.smul (DifferentiableAt.fun_sum fun l _ =>
    (differentiableAt_pi.1 (differentiableAt_pu hG hz) l).smul_const _))

theorem differentiableAt_chartPt (hG : IsFocalChart T Rsp G) (hz : zf x ∈ box G)
    (hzf : DifferentiableAt ℂ zf x) (hwf : DifferentiableAt ℂ wf x) (o : ZX m₁ m₂ m₃) :
    DifferentiableAt ℂ (fun x => chartPt T G (zf x) (wf x) o) x := by
  rcases o with _ | a
  · show DifferentiableAt ℂ (fun x => Complex.exp (zf x).1) x
    exact hzf.fst.cexp
  · show DifferentiableAt ℂ (fun x => Complex.exp ((zf x).1 * (T.startOf a : ℂ)) *
      (G.y (zf x).1 (zf x).2 a + wf x a)) x
    have hy : DifferentiableAt ℂ (fun x => G.y (zf x).1 (zf x).2) x :=
      DifferentiableAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.y z.1 z.2) x (differentiableAt_y hG hz) hzf
    exact (hzf.fst.mul_const _).cexp.mul ((differentiableAt_pi.1 hy a).add (differentiableAt_pi.1 hwf a))

/-! ### the kernel frame -/

/-- kernel vectors `κ_J(t, π_E u) e`, linear in `e` -/
def kapF (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) : Idx m₁ m₂ m₃ → ℂ :=
  kv T hn J (piE x.1) (pu G (piE x.1)) x.2

theorem differentiableAt_kapF (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G)
    {x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)} (hx : piE x.1 ∈ box G) :
    DifferentiableAt ℂ (kapF T hn J G) x := by
  have e : ∀ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ), kapF T hn J G x =
      ∑ a, x.2 a • kv T hn J (piE x.1) (pu G (piE x.1)) (fun j => if a = j then 1 else 0) := by
    intro x
    have hl : IsLinearMap ℂ (kv T hn J (piE x.1) (pu G (piE x.1))) :=
      ⟨fun e e' => kv_add T hn J _ _ e e', fun c e => kv_smul T hn J _ _ c e⟩
    exact LinearMap.pi_apply_eq_sum_univ (IsLinearMap.mk' _ hl) x.2
  rw [show kapF T hn J G = fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) =>
    ∑ a, x.2 a • kv T hn J (piE x.1) (pu G (piE x.1)) (fun j => if a = j then 1 else 0) from funext e]
  refine DifferentiableAt.fun_sum fun a _ => ?_
  have h0 : DifferentiableAt ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) => x.2 a) x :=
    differentiableAt_pi.1 differentiableAt_snd a
  refine h0.fun_smul ?_
  have h1 : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z, pu G z)) (piE x.1) :=
    differentiableAt_id.prodMk (differentiableAt_pu hG hx)
  have h2 := (contDiffAt_kv T hn J 1 (fun j => if a = j then (1 : ℂ) else 0)
    (piE x.1, pu G (piE x.1))).differentiableAt one_ne_zero
  have h3 : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      kv T hn J z (pu G z) (fun j => if a = j then (1 : ℂ) else 0)) (piE x.1) :=
    DifferentiableAt.comp (g := fun y : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) =>
      kv T hn J y.1 y.2 (fun j => if a = j then (1 : ℂ) else 0))
      (f := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z, pu G z)) (piE x.1) h2 h1
  exact DifferentiableAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      kv T hn J z (pu G z) (fun j => if a = j then (1 : ℂ) else 0))
    (f := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) => piE x.1) x h3
    ((differentiable_piE _).comp x differentiableAt_fst)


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



/-! ### the spread -/

/-- `ν_l(w₂) w₁ − ν_l(w₁) w₂ ∈ K ∩ ker ν_l` -/
def combo (G : FocalChart m₁ m₂ m₃) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (l : Fin 3) (w₁ w₂ : Idx m₁ m₂ m₃ → ℂ) :
    Idx m₁ m₂ m₃ → ℂ :=
  G.nu z.1 z.2 w₂ l • w₁ - G.nu z.1 z.2 w₁ l • w₂

/-- the function on `(b, e₁, e₂)` -/
def PsiF (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ))) : ℂ :=
  MvPolynomial.eval (chartPt T G (piE x.1)
    (combo G (piE x.1) l (kapF T hn J G (x.1, x.2.1)) (kapF T hn J G (x.1, x.2.2)))) f

theorem differentiableAt_PsiF (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    (hG : IsFocalChart T Rsp G) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    {x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ))} (hx : piE x.1 ∈ box G) :
    DifferentiableAt ℂ (PsiF T hn J G f l) x := by
  set zf : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)) → ℂ × (Idx m₁ m₂ m₃ → ℂ) :=
    fun x => piE x.1
  have hzf : DifferentiableAt ℂ zf x := (differentiable_piE _).comp x differentiableAt_fst
  have hW : ∀ j : Fin 2, DifferentiableAt ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) ×
      ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)) => kapF T hn J G (x.1, if j = 0 then x.2.1 else x.2.2)) x := by
    intro j
    have h1 := differentiableAt_kapF hn J hG (x := (x.1, if j = 0 then x.2.1 else x.2.2)) hx
    refine DifferentiableAt.comp (g := kapF T hn J G) x h1 (differentiableAt_fst.prodMk ?_)
    split_ifs
    · exact differentiableAt_snd.fst
    · exact differentiableAt_snd.snd
  have hW1 := hW 0
  have hW2 := hW 1
  simp only [if_true, show ((1 : Fin 2) = 0) = False from by decide, if_false] at hW1 hW2
  have hn1 := differentiableAt_nu_fam (zf := zf) hHol hG hx hzf hW1 l
  have hn2 := differentiableAt_nu_fam (zf := zf) hHol hG hx hzf hW2 l
  have hc : DifferentiableAt ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)) =>
      combo G (zf x) l (kapF T hn J G (x.1, x.2.1)) (kapF T hn J G (x.1, x.2.2))) x :=
    (hn2.smul hW1).sub (hn1.smul hW2)
  exact differentiableAt_mvEval f fun o => differentiableAt_chartPt (zf := zf) hG hx hzf hc o

/-- vanishing near one point of `ball × ℂ^D × ℂ^D` gives vanishing over the whole frame ball -/
theorem ball_spread (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    {b : ℂ × (Idx m₁ m₂ m₃ → ℂ)} {J : Finset (Idx m₁ m₂ m₃)} {r : ℝ} (hsub : Metric.ball b r ⊆ Om G)
    (hfr : ∀ b' ∈ Metric.ball b r, (∀ e, kapF T hn J G (b', e) ∈ G.Kker T b'.1 (projE' b'.2)) ∧
      ∀ w ∈ G.Kker T b'.1 (projE' b'.2), ∃ e, w = kapF T hn J G (b', e))
    {x₀ : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ))} (hx₀ : x₀.1 ∈ Metric.ball b r)
    (h0 : ∀ᶠ x in 𝓝 x₀, PsiF T hn J G f l x = 0) :
    ∀ b' ∈ Metric.ball b r, ∀ w₁ ∈ G.Kker T b'.1 (projE' b'.2), ∀ w₂ ∈ G.Kker T b'.1 (projE' b'.2),
      MvPolynomial.eval (chartPt T G (piE b') (combo G (piE b') l w₁ w₂)) f = 0 := by
  have hS : IsOpen (Metric.ball b r ×ˢ (Set.univ : Set ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hc : Convex ℝ (Metric.ball b r ×ˢ (Set.univ : Set ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)))) :=
    (convex_ball b r).prod convex_univ
  have hF : DifferentiableOn ℂ (PsiF T hn J G f l) (Metric.ball b r ×ˢ Set.univ) := fun x hx =>
    (differentiableAt_PsiF hHol hn J hG f l (box_of_Om (hsub hx.1))).differentiableWithinAt
  have hz := eqOn_zero_of_convex hS hc hF (y := x₀) ⟨hx₀, trivial⟩ h0
  intro b' hb' w₁ hw₁ w₂ hw₂
  obtain ⟨e₁, rfl⟩ := (hfr b' hb').2 w₁ hw₁
  obtain ⟨e₂, rfl⟩ := (hfr b' hb').2 w₂ hw₂
  exact hz (b', (e₁, e₂)) ⟨hb', trivial⟩

theorem nu_smul (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) (l : Fin 3) :
    G.nu t v (c • w) l = c * G.nu t v w l := by
  rw [← nuL_apply, map_smul, Pi.smul_apply, nuL_apply, smul_eq_mul]

theorem nu_combo (G : FocalChart m₁ m₂ m₃) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (l : Fin 3) (w₁ w₂ : Idx m₁ m₂ m₃ → ℂ) :
    G.nu z.1 z.2 (combo G z l w₁ w₂) l = 0 := by
  rw [combo, ← nuL_apply, map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, nuL_apply,
    nuL_apply, smul_eq_mul, smul_eq_mul]
  ring

set_option maxHeartbeats 4000000 in
/-- **`PtVanish` on the whole chart**: `f_l(e^t, Z_t(y + h)) = 0` for `h ∈ K ∩ ker ν_l` (where `ν_l ≢ 0` on `K`) -/
theorem gauss_vanish_spread (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃) (hb4 : bDs MM.T = bEs MM.T)
    {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart MM.T Rsp G) (hsep : Sep G)
    (l : Fin 3) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    (hvanG : ∀ t v, G.Pt t v → Fev MM.T t f (G.y t v) = 0) :
    ∀ t v, G.Pt t v → ∀ h ∈ G.Kker MM.T t v, G.nu t v h l = 0 →
      (∃ w₂ ∈ G.Kker MM.T t v, G.nu t v w₂ l ≠ 0) → Fev MM.T t f (G.y t v + h) = 0 := by
  classical
  have hn := nonempty3_of_MM MM
  obtain ⟨c, hc, hpkT⟩ := generic_package_T hHol hU hstrip MM hb4
  have hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hG.1
  obtain ⟨x, hx, hxρ⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - G.v₀‖ < G.ρ := by
    have hd := dense_eval_ne_zero hc
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} :=
      isOpen_lt ((differentiable_projE'.continuous).sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by
      show ‖projE' G.v₀ - G.v₀‖ < G.ρ
      rw [projE'_of_mem hv₀, sub_self, norm_zero]; exact hG.2.2.1⟩
    exact ⟨x, hx', hx⟩
  obtain ⟨δ₀, hδ₀, hpk⟩ := hpkT Rsp G hG hsep x hx hxρ
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  obtain ⟨t₀, v₀, hpt0, δ, hδ, hvan⟩ := S3.gauss_vanish_local hHol hGauss hn hG hsep hv₁ hδ₀ hpk l hf
    (fun t v h => hvanG t v (hpk t v h).1)
  set A : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := {b | ∀ w₁ ∈ G.Kker MM.T b.1 (projE' b.2),
    ∀ w₂ ∈ G.Kker MM.T b.1 (projE' b.2), MvPolynomial.eval (chartPt MM.T G (piE b) (combo G (piE b) l w₁ w₂)) f = 0}
  have hmain : Om G ⊆ A := by
    refine subset_of_spread (isPreconnected_Om G) ?_ ?_
    · intro b hb
      obtain ⟨J, r, hr, hsub, hfr⟩ := local_frame hn hG hb
      refine ⟨Metric.ball b r, Metric.ball_mem_nhds b hr, ?_⟩
      rintro ⟨y, hy, hyA⟩
      have hev : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × ((Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)) in 𝓝 (y, (0, 0)),
          PsiF MM.T hn J G f l x = 0 := by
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
      have hq : G.y t v + combo G (piE x.1) l (kapF MM.T hn J G (x.1, x.2.1)) (kapF MM.T hn J G (x.1, x.2.2)) ∈
          G.Kker MM.T t v := by
        refine GoodPt.Kker_add Q.y_mem_K (GoodPt.Kker_sub (GoodPt.Kker_smul _ hK1) (GoodPt.Kker_smul _ hK2))
      have hqν : G.nu t v (G.y t v + combo G (piE x.1) l (kapF MM.T hn J G (x.1, x.2.1))
          (kapF MM.T hn J G (x.1, x.2.2))) l = 0 := by
        rw [← nuL_apply, map_add, Pi.add_apply, nuL_apply, nuL_apply, Q.νy]
        have := nu_combo G (piE x.1) l (kapF MM.T hn J G (x.1, x.2.1)) (kapF MM.T hn J G (x.1, x.2.2))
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
theorem ptVanish_spread (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃) (hb4 : bDs MM.T = bEs MM.T)
    {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart MM.T Rsp G) (hsep : Sep G)
    (l : Fin 3) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    (hvanG : ∀ t v, G.Pt t v → Fev MM.T t f (G.y t v) = 0) :
    ∀ t v, G.Pt t v → G.y t v ∈ G.H0 MM.T t v → (∃ w₂ ∈ G.Kker MM.T t v, G.nu t v w₂ l ≠ 0) →
      ∀ q ∈ G.H0 MM.T t v, Fev MM.T t f q = 0 := by
  intro t v hPt hyH hw q hq
  have h := gauss_vanish_spread hHol hGauss hU hstrip MM hb4 hG hsep l hf hvanG t v hPt (q - G.y t v)
    (GoodPt.Kker_sub hq.1 hyH.1) (by
      have h1 : G.nu t v q = 0 := hq.2
      have h2 : G.nu t v (G.y t v) = 0 := hyH.2
      rw [← nuL_apply, map_sub, Pi.sub_apply, nuL_apply, nuL_apply, h1, h2]; simp) hw
  rwa [add_sub_cancel] at h

end S3.VC
