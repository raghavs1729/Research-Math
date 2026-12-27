import P.S3.Chart1Diff
import P.S45.TanGraphChartStmt

/-!
# S3/Chart1Base — `ChartBase` for every trio (part 1: data and the nondegeneracy function)

`ChartBaseT T S3` is `Circle.S45.TG.ChartBase MM S3` (P/S45/TanGraphChartStmt.lean)
with `MM.T` replaced by a general trio `T` (`chartBase_iff : ChartBase MM S3 ↔ ChartBaseT MM.T S3` by `Iff.rfl`).

Parameters `b ∈ ℂ^{1+d}`, `d = dim E`: `t = b 0`, `v = e_E(tail b) ∈ E` (`tf`, `vf`). The kernel frame `U_l = uz`
(through `t = 0`), the matrix `M_{lj} = ν(U_l)_j` and the nondegeneracy function
`Fn b = δ_J(t,v) · τ(t)(U₀,U₁,U₂) · det M`, holomorphic on the convex open set `Upar = {b : (t,v) ∈ box}`, nonzero at
`t = 0` above a generic `v₁` (`Fn_base_ne_zero`), hence (identity theorem) nonzero somewhere in every open subset.
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ}

/-- **`ChartBase`, for a general trio** -/
def ChartBaseT (T : Trio m₁ m₂ m₃) (S3 : S3Data T) : Prop :=
  ∀ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O → (∃ tv ∈ O, S3.G.Pt tv.1 tv.2) →
  ∃ (p : ℕ) (B : Set (Fin p → ℂ)) (r : ℝ) (tf : (Fin p → ℂ) → ℂ) (vf : (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (hf : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ),
    IsOpen B ∧ B.Nonempty ∧ 0 < r ∧ ContinuousOn tf B ∧ ContinuousOn vf B ∧ (∀ j, ContinuousOn (hf j) B) ∧
    (∀ b ∈ B, (tf b, vf b) ∈ O ∧ S3.G.Pt (tf b) (vf b) ∧
      ∀ j, hf j b ∈ S3.G.Kker T (tf b) (vf b) ∧ S3.G.nu (tf b) (vf b) (hf j b) = Pi.single j 1) ∧
    ∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, ∀ O' ∈ 𝓝 u,
      S45.TG.chartMap (S45.TG.Xc S3.G T tf vf) (S45.TG.Wc T tf hf) '' O' ∈
        𝓝 (S45.TG.chartMap (S45.TG.Xc S3.G T tf vf) (S45.TG.Wc T tf hf) u)

theorem chartBase_iff (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) :
    S45.TG.ChartBase MM S3 ↔ ChartBaseT MM.T S3 := Iff.rfl

/-! ## a generic base point at `t = 0` -/

theorem differentiable_eval_poly {σ : Type*} [Fintype σ] (c : MvPolynomial σ ℂ) :
    Differentiable ℂ (fun x : σ → ℂ => MvPolynomial.eval x c) := by
  induction c using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (differentiable_apply i)

theorem continuous_projE' : Continuous (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) := by
  refine continuous_pi fun v => ?_
  simp only [projE']
  exact (continuous_apply v).sub ((continuous_finsetSum _ fun w _ => continuous_apply w).div_const _)

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

theorem exists_generic_v (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) {J : Finset (Idx m₁ m₂ m₃)}
    {c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc₁ : c₁ ≠ 0)
    (hcA : ∀ x, MvPolynomial.eval x c₁ ≠ 0 → (blkA J (Nm T hn 0 (projE' x) 0)).det ≠ 0) :
    ∃ v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v₁ - G.v₀‖ < G.ρ ∧ (blkA J (Nm T hn 0 v₁ 0)).det ≠ 0 := by
  have hv₀ : projE' G.v₀ = G.v₀ := projE'_of_mem hG.1
  have hc : ContinuousAt (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) G.v₀ := continuous_projE'.continuousAt
  rw [ContinuousAt, hv₀] at hc
  obtain ⟨ρ', hρ', hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc (Metric.ball_mem_nhds G.v₀ hG.2.2.1))
  obtain ⟨x₀, hx₀⟩ := Fuchs.exists_eval_ne_zero hc₁
  obtain ⟨x, hx, hxne⟩ := exists_ne_zero_of_convex isOpen_univ convex_univ
    (differentiable_eval_poly c₁).differentiableOn (mem_univ x₀) hx₀ Metric.isOpen_ball
    (x₀ := G.v₀) ⟨Metric.mem_ball_self hρ', mem_univ _⟩
  refine ⟨projE' x, projE'_mem x, ?_, hcA x hxne⟩
  have := hball x hx.1
  rwa [Metric.mem_ball, dist_eq_norm] at this

/-! ## parameters -/

/-- the dimension of `E` -/
abbrev dE (m₁ m₂ m₃ : ℕ) : ℕ := Module.finrank ℂ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))

/-- coordinates on `E` -/
def eE (m₁ m₂ m₃ : ℕ) : (Fin (dE m₁ m₂ m₃) → ℂ) ≃L[ℂ] (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
  (Module.finBasis ℂ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))).equivFun.symm.toContinuousLinearEquiv

def tailL (d : ℕ) : (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

theorem tailL_apply {d : ℕ} (b : Fin (d + 1) → ℂ) : tailL d b = Fin.tail b := rfl

def tf (b : Fin (dE m₁ m₂ m₃ + 1) → ℂ) : ℂ := b 0

def vfL (m₁ m₂ m₃ : ℕ) : (Fin (dE m₁ m₂ m₃ + 1) → ℂ) →L[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
  ((zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)).subtypeL.comp
    ((eE m₁ m₂ m₃ : (Fin (dE m₁ m₂ m₃) → ℂ) →L[ℂ] _))).comp (tailL _)

def vf (b : Fin (dE m₁ m₂ m₃ + 1) → ℂ) : Idx m₁ m₂ m₃ → ℂ := vfL m₁ m₂ m₃ b

theorem vf_mem (b : Fin (dE m₁ m₂ m₃ + 1) → ℂ) : vf b ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
  (eE m₁ m₂ m₃ (Fin.tail b)).2

def ptf (b : Fin (dE m₁ m₂ m₃ + 1) → ℂ) : ℂ × (Idx m₁ m₂ m₃ → ℂ) := (tf b, vf b)

/-- the parameter of a point `(t, v)`, `v ∈ E` -/
def bOfPt (t : ℂ) {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    Fin (dE m₁ m₂ m₃ + 1) → ℂ :=
  Fin.cons t ((eE m₁ m₂ m₃).symm ⟨v, hv⟩)

theorem ptf_bOfPt (t : ℂ) {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    ptf (bOfPt t hv) = (t, v) := by
  simp only [ptf, tf, vf, vfL, bOfPt, ContinuousLinearMap.comp_apply, tailL_apply,
    Fin.tail_cons, Fin.cons_zero, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    Submodule.subtypeL_apply]

theorem differentiable_ptf : Differentiable ℂ (ptf : (Fin (dE m₁ m₂ m₃ + 1) → ℂ) → ℂ × (Idx m₁ m₂ m₃ → ℂ)) :=
  (differentiable_apply 0).prodMk (vfL m₁ m₂ m₃).differentiable

/-- the parameter domain -/
def Upar (G : FocalChart m₁ m₂ m₃) : Set (Fin (dE m₁ m₂ m₃ + 1) → ℂ) := ptf ⁻¹' box G

theorem isOpen_Upar (G : FocalChart m₁ m₂ m₃) : IsOpen (Upar G) :=
  (isOpen_box G).preimage differentiable_ptf.continuous

theorem convex_Upar (G : FocalChart m₁ m₂ m₃) : Convex ℝ (Upar G) := by
  have hbox : Convex ℝ (box G) := (convex_ball _ _).prod (convex_ball _ _)
  have hL : IsLinearMap ℝ (ptf : (Fin (dE m₁ m₂ m₃ + 1) → ℂ) → ℂ × (Idx m₁ m₂ m₃ → ℂ)) :=
    { map_add := fun x y => by
        simp only [ptf, tf, vf, map_add, Pi.add_apply, Prod.mk_add_mk]
      map_smul := fun c x => by
        simp only [ptf, tf, vf, Pi.smul_apply, Prod.smul_mk]
        rw [show (c • x) = ((c : ℂ) • x) from (RCLike.real_smul_eq_coe_smul c x), map_smul]
        simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        rw [Complex.coe_smul] }
  exact hbox.is_linear_preimage hL

/-! ## frame, normal matrix, nondegeneracy function -/

def Uf (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (b : Fin (dE m₁ m₂ m₃ + 1) → ℂ) (l : Fin 3) : Idx m₁ m₂ m₃ → ℂ := uz T hn J (pu G) (ptf b) l

def Mf (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (b : Fin (dE m₁ m₂ m₃ + 1) → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun l j => G.nu (tf b) (vf b) (Uf T hn J G b l) j

def Fn (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (b : Fin (dE m₁ m₂ m₃ + 1) → ℂ) : ℂ :=
  delta T hn J G (ptf b) * tau3 T (tf b) (Uf T hn J G b 0) (Uf T hn J G b 1) (Uf T hn J G b 2) * (Mf T hn J G b).det

variable {hn : Nonempty3 m₁ m₂ m₃} {J : Finset (Idx m₁ m₂ m₃)}

theorem differentiableAt_Uf (hG : IsFocalChart T Rsp G) {b : Fin (dE m₁ m₂ m₃ + 1) → ℂ} (hb : b ∈ Upar G)
    (l : Fin 3) : DifferentiableAt ℂ (fun b => Uf T hn J G b l) b :=
  DifferentiableAt.comp (g := fun z => uz T hn J (pu G) z l) (f := ptf) b (differentiableAt_uz hn J hG hb l)
    (differentiable_ptf b)

theorem differentiableAt_Mf (hG : IsFocalChart T Rsp G) {b : Fin (dE m₁ m₂ m₃ + 1) → ℂ} (hb : b ∈ Upar G)
    (l j : Fin 3) : DifferentiableAt ℂ (fun b => Mf T hn J G b l j) b :=
  differentiableAt_nu hG (zf := ptf) (differentiable_ptf b) hb (differentiableAt_Uf hG hb l) j

theorem differentiableOn_Fn (hG : IsFocalChart T Rsp G) : DifferentiableOn ℂ (Fn T hn J G) (Upar G) := by
  intro b hb
  refine DifferentiableAt.differentiableWithinAt ?_
  refine ((DifferentiableAt.comp (g := delta T hn J G) (f := ptf) b (differentiableAt_delta hn J hG hb)
    (differentiable_ptf b)).mul ?_).mul (differentiableAt_det fun l j => differentiableAt_Mf hG hb l j)
  exact differentiableAt_tau3 T (differentiable_apply 0 b) (differentiableAt_pi.2 fun a =>
      differentiableAt_pi.1 (differentiableAt_Uf hG hb 0) a)
    (differentiableAt_pi.2 fun a => differentiableAt_pi.1 (differentiableAt_Uf hG hb 1) a)
    (differentiableAt_pi.2 fun a => differentiableAt_pi.1 (differentiableAt_Uf hG hb 2) a)

/-- at `t = 0` over a generic `v₁` the nondegeneracy function is nonzero -/
theorem Fn_base_ne_zero (hJ : AvoidsRep hn J) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hA : (blkA J (Nm T hn 0 v₁ 0)).det ≠ 0) :
    Fn T hn J G (bOfPt 0 hv₁) ≠ 0 := by
  set b := bOfPt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 0 hv₁
  have hpt : ptf b = (0, v₁) := ptf_bOfPt 0 hv₁
  have ht : tf b = 0 := congrArg Prod.fst hpt
  have hvv : vf b = v₁ := congrArg Prod.snd hpt
  set Δ := delta T hn J G (0, v₁) with hΔ
  have hΔ0 : Δ ≠ 0 := by rw [hΔ, delta, Mt_zero_sub T hn hJ]; exact hA
  have hU : ∀ l, Uf T hn J G b l = uz T hn J (pu G) (0, v₁) l := fun l => by simp only [Uf, hpt]
  have hus : ∀ l, us (uz T hn J (pu G) (0, v₁) l) = Δ • Pi.single l 1 := fun l => us_uz T hn hJ (pu G) _ l
  have h1 : delta T hn J G (ptf b) = Δ := by rw [hpt]
  have h2 : tau3 T (tf b) (Uf T hn J G b 0) (Uf T hn J G b 1) (Uf T hn J G b 2) = Δ * Δ * Δ := by
    rw [ht, hU, hU, hU, tau3_eq_tri, tauExp_zero, tri_Jform_eq hn, hus, hus, hus]
    simp [det3]
    ring
  have h3 : Mf T hn J G b = Δ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext l j
    simp only [Mf, FocalChart.nu, ht, zero_mul, add_zero, hU]
    have := congrFun (hus l) j
    simp only [us, Pi.smul_apply, smul_eq_mul] at this
    rw [this, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul]
    rcases eq_or_ne l j with h | h
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Fn, h1, h2, h3, Matrix.det_smul, Matrix.det_one]
  simp [hΔ0]

end S3.CZ
