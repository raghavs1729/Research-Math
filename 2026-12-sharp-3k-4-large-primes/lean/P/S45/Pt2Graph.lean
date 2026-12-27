import P.S45.Pt2Spec
import P.S45.PtCover
import P.S45.Chart4Hol
import P.S3.PolarCorrected

/-!
# S45/Pt2Graph — the chart of the distinguished eigenform on an open set of `(z, x)` (item 1, first half)

`G16.GraphChartAt T G ED Δ` is the conclusion's `S3.G16.GraphChart MM S3 ED sℓ` for one chart `G`
(`P/S3/Graph16Stmt.lean`), with `Δ` in place of `O15.orbitSet ED sℓ` and
`scl T t` in place of `Zt T t` (the same function); `polarPt`, `baseQ`, `eigVals`, `BranchVal` are copied
verbatim. It is a **named hypothesis** here (B3.16 at points, owner the spectral graph).

`ChartOpen T G e ED Δ Φ`: a nonempty open set `U` of points `p = (z, x)` with holomorphic `tt, vv, ww` such that
`p = (e^t, e^{tb}(y(t, v) + w))`, `w ∈ K_y`, `ν_i(w) ≠ 0`, `c_i ≠ 0`, `ker L_t(y + w) = H₀ ⊕ ℂw`, the values of
the eigenforms (for every system of branch values), and a pointwise property `Φ (tt p) (vv p)`.

`exists_chartOpen`: `GraphChartAt` and a property `Φ` holding on generic sub-charts give a `ChartOpen`. No inverse
function theorem is used: `polarSec` is a holomorphic section of `polarPt` on `z ≠ 1`.
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

namespace G16

/-- the point `(z, x) = (1 + s, π v + s t e)` of `ℂ^{ZX}` with polar coordinates `q = (s, v, t) ∈ ℂ^{SV}` -/
def polarPt (q : SV m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → ℂ :=
  fun o => MvPolynomial.eval q (polarSubE (X o : MvPolynomial (ZX m₁ m₂ m₃) ℂ))

/-- the polar point over `(v, t)` at `s = 0` -/
def baseQ (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) : SV m₁ m₂ m₃ → ℂ := fun o => Option.elim o 0 vt

/-- the generic point `(z, x)` and the coefficients `λ_s(e_a)` of the eigenforms, in `K̄` -/
def eigVals {T : Trio m₁ m₂ m₃} (ED : EigenData T) :
    ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃) → Kbar m₁ m₂ m₃ :=
  Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt o))
    (fun sa => ED.lam sa.1 (fun b => if sa.2 = b then 1 else 0))

/-- **values of the eigenform coefficients at a point** -/
def BranchVal {T : Trio m₁ m₂ m₃} (ED : EigenData T) (p : ZX m₁ m₂ m₃ → ℂ)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ,
    MvPolynomial.aeval (eigVals ED) P = 0 →
      MvPolynomial.eval (Sum.elim p (fun sa => Lam sa.1 sa.2)) P = 0

/-- **B3.16, chart form, for one chart** (named hypothesis; see the module docstring) -/
def GraphChartAt (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (ED : EigenData T) (Δ : Set (Fin ED.n)) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 →
      ‖projE' (fun a => vt (Sum.inl a)) - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧
        vc (baseQ vt) = projE' (fun a => vt (Sum.inl a)) ∧ wc (baseQ vt) = 0 ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, polarPt q (some a) =
            scl T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          (∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i ≠ 0) ∧
          (∀ h, T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) *ᵥ h = 0 ↔
            ∃ h₀ ∈ G.H0 T (Complex.log (1 + q none)) (vc q), ∃ c : ℂ, h = h₀ + c • wc q) ∧
          (MvPolynomial.eval (polarPt q) cZ ≠ 0 → ∀ Lam, BranchVal ED (polarPt q) Lam →
            ∃ s₀ ∈ Δ, ∀ h₀ ∈ G.H0 T (Complex.log (1 + q none)) (vc q), ∀ c : ℂ,
              ∑ a, Lam s₀ a * scl T (Complex.log (1 + q none)) (h₀ + c • wc q) a = c)

theorem polarPt_none (q : SV m₁ m₂ m₃ → ℂ) : polarPt q none = 1 + q none := by
  simp [polarPt, polarSubE]

theorem polarPt_some (q : SV m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    polarPt q (some a) = q (some (Sum.inl a)) +
      (q none * q (some (Sum.inr (listOf a))) -
        ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), q (some (Sum.inl b))) *
        eVec (listOf a) a := by
  simp [polarPt, polarSubE]

/-- a section of `polarPt` over `z ≠ 1`: `s = z − 1`, `t_l = (list sum of x) / s`, `v = x − (list sum − u₀) e` -/
def polarSec (u₀ : Fin 3 → ℂ) (p : ZX m₁ m₂ m₃ → ℂ) : SV m₁ m₂ m₃ → ℂ := fun o =>
  match o with
  | none => p none - 1
  | some (Sum.inl a) =>
      p (some a) - (listSum (listOf a) (fun b => p (some b)) - u₀ (listOf a)) * eVec (listOf a) a
  | some (Sum.inr l) => listSum l (fun b => p (some b)) / (p none - 1)

theorem listSum_def (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ) :
    listSum l x = ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), x b := rfl

/-- the list sums of the `v`-part of `polarSec` -/
theorem polarSec_sum (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1) (u₀ : Fin 3 → ℂ)
    (p : ZX m₁ m₂ m₃ → ℂ) (l : Fin 3) :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), polarSec u₀ p (some (Sum.inl b)) = u₀ l := by
  have h1 : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), polarSec u₀ p (some (Sum.inl b)) =
      ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l),
        (p (some b) - (listSum l (fun b => p (some b)) - u₀ l) * eVec l b) :=
    Finset.sum_congr rfl fun b hb => by
      rw [Finset.mem_filter] at hb
      show p (some b) - (listSum (listOf b) (fun b => p (some b)) - u₀ (listOf b)) * eVec (listOf b) b = _
      rw [hb.2]
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← listSum_def l (eVec l), hε, ← listSum_def]
  ring

/-- `polarSec` is a section of `polarPt` over `z ≠ 1` -/
theorem polarPt_sec (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1) (u₀ : Fin 3 → ℂ)
    {p : ZX m₁ m₂ m₃ → ℂ} (hp : p none ≠ 1) : polarPt (polarSec u₀ p) = p := by
  have hp' : p none - 1 ≠ 0 := sub_ne_zero.2 hp
  funext o
  rcases o with _ | a
  · rw [polarPt_none]; show 1 + (p none - 1) = p none; ring
  · rw [polarPt_some, polarSec_sum hε]
    show p (some a) - (listSum (listOf a) (fun b => p (some b)) - u₀ (listOf a)) * eVec (listOf a) a +
      ((p none - 1) * (listSum (listOf a) (fun b => p (some b)) / (p none - 1)) - u₀ (listOf a)) *
        eVec (listOf a) a = p (some a)
    rw [mul_div_cancel₀ _ hp']
    ring

/-- on polar points whose `v`-part has list sums `u₀`, `polarSec` inverts `polarPt` -/
theorem polarSec_polarPt (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1) (u₀ : Fin 3 → ℂ)
    {q : SV m₁ m₂ m₃ → ℂ} (hq : q none ≠ 0)
    (hu : ∀ l, ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), q (some (Sum.inl b)) = u₀ l) :
    polarSec u₀ (polarPt q) = q := by
  have hls : ∀ l, listSum l (fun b => polarPt q (some b)) = q none * q (some (Sum.inr l)) := by
    intro l
    have h1 : listSum l (fun b => polarPt q (some b)) =
        ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l),
          (q (some (Sum.inl b)) + (q none * q (some (Sum.inr l)) - u₀ l) * eVec l b) := by
      rw [listSum_def]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_filter] at hb
      rw [polarPt_some, hu, hb.2]
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← listSum_def l (eVec l), hε, hu]
    ring
  funext o
  rcases o with _ | a | l
  · show polarPt q none - 1 = q none
    rw [polarPt_none]; ring
  · show polarPt q (some a) - (listSum (listOf a) (fun b => polarPt q (some b)) - u₀ (listOf a)) *
      eVec (listOf a) a = q (some (Sum.inl a))
    rw [hls, polarPt_some, hu]; ring
  · show listSum l (fun b => polarPt q (some b)) / (polarPt q none - 1) = q (some (Sum.inr l))
    rw [hls, polarPt_none, add_sub_cancel_left, mul_div_cancel_left₀ _ hq]

theorem differentiableAt_polarSec (u₀ : Fin 3 → ℂ) {p : ZX m₁ m₂ m₃ → ℂ} (hp : p none ≠ 1) :
    DifferentiableAt ℂ (polarSec (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u₀) p := by
  have hp' : p none - 1 ≠ 0 := sub_ne_zero.2 hp
  have hls : ∀ l, DifferentiableAt ℂ (fun p : ZX m₁ m₂ m₃ → ℂ => listSum l (fun b => p (some b))) p := by
    intro l
    simp only [listSum_def]
    fun_prop
  rw [differentiableAt_pi]
  intro o
  rcases o with _ | a | l
  · show DifferentiableAt ℂ (fun p : ZX m₁ m₂ m₃ → ℂ => p none - 1) p
    fun_prop
  · show DifferentiableAt ℂ (fun p : ZX m₁ m₂ m₃ → ℂ =>
      p (some a) - (listSum (listOf a) (fun b => p (some b)) - u₀ (listOf a)) * eVec (listOf a) a) p
    exact (differentiableAt_apply (some a) p).sub (((hls _).sub (differentiableAt_const _)).mul_const _)
  · show DifferentiableAt ℂ (fun p : ZX m₁ m₂ m₃ → ℂ => listSum l (fun b => p (some b)) / (p none - 1)) p
    simp only [listSum_def]
    fun_prop (disch := exact hp')

end G16

open G16

/-- **the chart of the distinguished eigenform on an open set of `(z, x)`** -/
structure ChartOpen (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (e : Fin 3 → Idx m₁ m₂ m₃) (ED : EigenData T)
    (Δ : Set (Fin ED.n)) (Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop) where
  U : Set (ZX m₁ m₂ m₃ → ℂ)
  isOpen : IsOpen U
  nonempty : U.Nonempty
  tt : (ZX m₁ m₂ m₃ → ℂ) → ℂ
  vv : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ
  ww : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ
  dtt : DifferentiableOn ℂ tt U
  dvv : DifferentiableOn ℂ vv U
  dww : DifferentiableOn ℂ ww U
  hΦ : ∀ p ∈ U, Φ (tt p) (vv p)
  hPt : ∀ p ∈ U, G.Pt (tt p) (vv p)
  hz : ∀ p ∈ U, p none = Complex.exp (tt p)
  hx : ∀ p ∈ U, (fun a => p (some a)) = scl T (tt p) (G.y (tt p) (vv p) + ww p)
  hwK : ∀ p ∈ U, ww p ∈ G.Kker T (tt p) (vv p)
  hν : ∀ p ∈ U, ∀ i, G.nu (tt p) (vv p) (ww p) i ≠ 0
  hc : ∀ p ∈ U, ∀ i, cnorm G T (tt p) (vv p) e i ≠ 0
  hker : ∀ p ∈ U, ∀ h, T.Lt (tt p) (G.y (tt p) (vv p) + ww p) *ᵥ h = 0 ↔
    ∃ h₀ ∈ G.H0 T (tt p) (vv p), ∃ c : ℂ, h = h₀ + c • ww p
  hval : ∀ p ∈ U, ∀ Lam, BranchVal ED p Lam →
    ∃ s₀ ∈ Δ, ∀ h₀ ∈ G.H0 T (tt p) (vv p), ∀ c : ℂ, ∑ a, Lam s₀ a * scl T (tt p) (h₀ + c • ww p) a = c

/-- continuity of `v ↦ projE' v` composed with a coordinate projection -/
theorem continuous_projE'_inl :
    Continuous fun vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ => projE' (fun a => vt (Sum.inl a)) := by
  refine continuous_pi fun v => ?_
  unfold projE'
  fun_prop

/-- the normalizing constants are `1` at `t = 0` -/
theorem cnorm_zero (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → ℂ)
    {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) (i : Fin 3) : cnorm G T 0 v e i = 1 := by
  have hs : scl T (-0) (uvec (e i)) = uvec (e i) := by
    funext a; rw [scl_apply]; simp
  rw [cnorm, hs]
  simp only [FocalChart.nu, zero_mul, add_zero]
  rw [listSum_def, Finset.sum_eq_single (e i)]
  · simp [uvec]
  · intro b _ hb; simp [uvec, Ne.symm hb]
  · intro h; exact (h (by simp [he i])).elim

/-- the normalizing constants are continuous on the box of the chart -/
theorem continuousAt_cnorm {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (e : Fin 3 → Idx m₁ m₂ m₃) (i : Fin 3)
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ S3.box G) :
    ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => cnorm G T z.1 z.2 e i) z := by
  have hX : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => scl T (-z.1) (uvec (e i))) z := by
    rw [differentiableAt_pi]
    intro a
    simp only [scl_apply]
    fun_prop
  exact (S3.differentiableAt_nu holFDeriv_S3 hG hz hX i).continuousAt

set_option maxHeartbeats 1600000 in
/-- **the chart on an open set from B3.16 at points** -/
theorem exists_chartOpen {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1)
    {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) {ED : EigenData T} {Δ : Set (Fin ED.n)}
    (hGC : GraphChartAt T G ED Δ) {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}
    (hΦ : ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v → Φ t v) :
    Nonempty (ChartOpen T G e ED Δ Φ) := by
  classical
  obtain ⟨cΦ, hcΦ, HΦ⟩ := hΦ
  obtain ⟨cZ, hcZ, c, hc, HG⟩ := hGC
  have hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hG.1
  -- a generic `vt`
  set O : Set (Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) := {vt | ‖projE' (fun a => vt (Sum.inl a)) - G.v₀‖ < G.ρ} with hO
  have hOo : IsOpen O :=
    isOpen_lt ((continuous_projE'_inl.sub continuous_const).norm) continuous_const
  have hOne : O.Nonempty := by
    refine ⟨Sum.elim G.v₀ 0, ?_⟩
    show ‖projE' (fun a => Sum.elim G.v₀ (0 : Fin 3 → ℂ) (Sum.inl a)) - G.v₀‖ < G.ρ
    simp only [Sum.elim_inl]
    rw [S3.projE'_of_mem hv₀, sub_self, norm_zero]
    exact hG.2.2.1
  have hprod : c * rename Sum.inl cΦ ≠ 0 :=
    mul_ne_zero hc fun h => hcΦ (rename_injective _ Sum.inl_injective (by rw [h, map_zero]))
  obtain ⟨vt, hvtO, hvt⟩ : ∃ vt ∈ O, MvPolynomial.eval vt (c * rename Sum.inl cΦ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hprod (AlgBranch.eq_zero_of_open hOo hOne hcon)
  rw [map_mul, eval_rename] at hvt
  have hvt1 : MvPolynomial.eval vt c ≠ 0 := left_ne_zero_of_mul hvt
  have hvt2 : MvPolynomial.eval (fun a => vt (Sum.inl a)) cΦ ≠ 0 := right_ne_zero_of_mul hvt
  set x₀ : Idx m₁ m₂ m₃ → ℂ := fun a => vt (Sum.inl a) with hx₀
  set v₁ := projE' x₀ with hv₁
  have hv₁ρ : ‖v₁ - G.v₀‖ < G.ρ := hvtO
  obtain ⟨δ, hδ, HΦ'⟩ := HΦ x₀ hvt2 hv₁ρ
  obtain ⟨N, hN, vc, wc, hvc, hwc, hvc0, -, HN⟩ := HG vt hvt1 hv₁ρ
  set q₀ := baseQ vt with hq₀
  -- continuity at the base point
  have hvcc : ContinuousAt vc q₀ := (hvc.differentiableAt hN).continuousAt
  have hsc : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => q none) q₀ := (continuous_apply none).continuousAt
  have hq₀n : q₀ none = 0 := rfl
  have hlog0 : Complex.log (1 + q₀ none) = 0 := by rw [hq₀n, add_zero, Complex.log_one]
  have hlogc : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => Complex.log (1 + q none)) q₀ := by
    have h1 : ContinuousAt Complex.log ((fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) q₀) := by
      show ContinuousAt Complex.log (1 + q₀ none)
      rw [hq₀n, add_zero]
      exact continuousAt_clog Complex.one_mem_slitPlane
    have h2 : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) q₀ := continuousAt_const.add hsc
    exact ContinuousAt.comp (g := Complex.log) (f := fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) (x := q₀) h1 h2
  set pr : (SV m₁ m₂ m₃ → ℂ) → ℂ × (Idx m₁ m₂ m₃ → ℂ) := fun q => (Complex.log (1 + q none), vc q) with hpr
  have hpair : ContinuousAt pr q₀ := hlogc.prodMk hvcc
  have hpr0 : pr q₀ = (0, v₁) := by rw [hpr]; show (Complex.log (1 + q₀ none), vc q₀) = _; rw [hlog0, hvc0]
  have hbox : pr q₀ ∈ S3.box G := by
    rw [hpr0]
    exact ⟨Metric.mem_ball_self hG.2.1, by rw [Metric.mem_ball, dist_eq_norm]; exact hv₁ρ⟩
  have hcn : ∀ i, ContinuousAt
      (fun q : SV m₁ m₂ m₃ → ℂ => cnorm G T (Complex.log (1 + q none)) (vc q) e i) q₀ := fun i => by
    have h1 : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => cnorm G T z.1 z.2 e i) (pr q₀) :=
      continuousAt_cnorm hG e i hbox
    exact ContinuousAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => cnorm G T z.1 z.2 e i) (f := pr) (x := q₀)
      h1 hpair
  have hcn0 : ∀ i, cnorm G T (Complex.log (1 + q₀ none)) (vc q₀) e i ≠ 0 := fun i => by
    rw [hlog0, cnorm_zero G T _ he]; exact one_ne_zero
  have hev : ∀ᶠ q in 𝓝 q₀, q ∈ N ∧ ‖q none‖ < 1 ∧ ‖Complex.log (1 + q none)‖ < δ ∧ ‖vc q - v₁‖ < δ ∧
      ∀ i, cnorm G T (Complex.log (1 + q none)) (vc q) e i ≠ 0 := by
    have e1 : ∀ᶠ q in 𝓝 q₀, q ∈ N := hN
    have e2 : ∀ᶠ q in 𝓝 q₀, ‖q none‖ < 1 :=
      hsc.norm.eventually_lt continuousAt_const (by rw [hq₀n, norm_zero]; exact one_pos)
    have e3 : ∀ᶠ q in 𝓝 q₀, ‖Complex.log (1 + q none)‖ < δ :=
      hlogc.norm.eventually_lt continuousAt_const (by rw [hlog0, norm_zero]; exact hδ)
    have e4 : ∀ᶠ q in 𝓝 q₀, ‖vc q - v₁‖ < δ := by
      have hsub : ContinuousAt (fun q => vc q - v₁) q₀ := hvcc.sub continuousAt_const
      exact hsub.norm.eventually_lt continuousAt_const
        (by show ‖vc q₀ - v₁‖ < δ; rw [hvc0, sub_self, norm_zero]; exact hδ)
    have e5 : ∀ᶠ q in 𝓝 q₀, ∀ i, cnorm G T (Complex.log (1 + q none)) (vc q) e i ≠ 0 :=
      eventually_all.2 fun i => (hcn i).eventually_ne (hcn0 i)
    filter_upwards [e1, e2, e3, e4, e5] with q h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨O', hO'sub, hO'o, hq₀O'⟩ := eventually_nhds_iff.1 hev
  -- the section and the open set
  set u₀ : Fin 3 → ℂ := fun l => listSum l x₀ with hu₀
  set sec := polarSec (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u₀ with hsec
  set U₀ : Set (ZX m₁ m₂ m₃ → ℂ) := {p | p none ≠ 1 ∧ sec p ∈ O'} with hU₀
  have hU₀o : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hp1, hpO⟩
    have h1 : ∀ᶠ p' in 𝓝 p, p' none ≠ 1 := (continuous_apply none).continuousAt.eventually_ne hp1
    have h2 : ∀ᶠ p' in 𝓝 p, sec p' ∈ O' :=
      (differentiableAt_polarSec u₀ hp1).continuousAt.eventually (hO'o.mem_nhds hpO)
    exact (h1.and h2).mono fun p' h => h
  have hU₀ne : U₀.Nonempty := by
    -- the points `q = (s, x₀, t₀)` with small `s ≠ 0`
    set γ : ℂ → (SV m₁ m₂ m₃ → ℂ) := fun s o => Option.elim o s vt with hγ
    have hγ0 : γ 0 = q₀ := rfl
    have hγc : Continuous γ := by
      refine continuous_pi fun o => ?_
      rcases o with _ | o
      · exact continuous_id
      · exact continuous_const
    have hpre : IsOpen (γ ⁻¹' O') := hO'o.preimage hγc
    have h0pre : (0 : ℂ) ∈ γ ⁻¹' O' := by show γ 0 ∈ O'; rw [hγ0]; exact hq₀O'
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hpre 0 h0pre
    obtain ⟨s, hsO, hs0⟩ : ∃ s : ℂ, γ s ∈ O' ∧ s ≠ 0 := by
      refine ⟨((r / 2 : ℝ) : ℂ), hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      · exact_mod_cast (half_pos hr).ne'
    have hback : sec (polarPt (γ s)) = γ s := polarSec_polarPt hε u₀ hs0 fun l => rfl
    refine ⟨polarPt (γ s), ?_, ?_⟩
    · rw [polarPt_none]; show (1 : ℂ) + s ≠ 1; simpa using hs0
    · show sec (polarPt (γ s)) ∈ O'
      rw [hback]; exact hsO
  set U : Set (ZX m₁ m₂ m₃ → ℂ) := U₀ ∩ {p | MvPolynomial.eval p cZ ≠ 0} with hU
  have hUo : IsOpen U := hU₀o.inter ((MvPolynomial.continuous_eval cZ).isOpen_preimage _ isOpen_ne)
  have hUne : U.Nonempty := by
    by_contra hcon
    refine hcZ (AlgBranch.eq_zero_of_open hU₀o hU₀ne fun p hp => ?_)
    by_contra hpz
    exact hcon ⟨p, hp, hpz⟩
  -- the facts at the points of `U`
  have hone : ∀ p ∈ U, 1 + sec p none = p none := fun p _ => by
    show (1 : ℂ) + (p none - 1) = p none; ring
  have hfacts : ∀ p ∈ U, sec p ∈ O' ∧ sec p none ≠ 0 ∧ polarPt (sec p) = p ∧ MvPolynomial.eval p cZ ≠ 0 :=
    fun p hp => ⟨hp.1.2, sub_ne_zero.2 hp.1.1, polarPt_sec hε u₀ hp.1.1, hp.2⟩
  refine ⟨{ U := U, isOpen := hUo, nonempty := hUne
            tt := fun p => Complex.log (p none), vv := fun p => vc (sec p), ww := fun p => wc (sec p)
            dtt := ?_, dvv := ?_, dww := ?_, hΦ := ?_, hPt := ?_, hz := ?_, hx := ?_, hwK := ?_, hν := ?_
            hc := ?_, hker := ?_, hval := ?_ }⟩
  · intro p hp
    obtain ⟨hO1, -, -, -⟩ := hfacts p hp
    have hlt := (hO'sub _ hO1).2.1
    have hsl : p none ∈ Complex.slitPlane := by
      rw [← hone p hp]
      left
      have h1 : -(sec p none).re ≤ ‖sec p none‖ := by
        have := Complex.abs_re_le_norm (sec p none)
        exact (neg_le_abs _).trans this
      simp only [Complex.add_re, Complex.one_re]
      linarith
    exact ((Complex.differentiableAt_log hsl).comp p (differentiableAt_apply none p)).differentiableWithinAt
  · intro p hp
    obtain ⟨hO1, -, -, -⟩ := hfacts p hp
    have h1 : DifferentiableAt ℂ vc (sec p) := hvc.differentiableAt (mem_of_superset (hO'o.mem_nhds hO1)
      fun q hq => (hO'sub q hq).1)
    exact (h1.comp p (differentiableAt_polarSec u₀ hp.1.1)).differentiableWithinAt
  · intro p hp
    obtain ⟨hO1, -, -, -⟩ := hfacts p hp
    have h1 : DifferentiableAt ℂ wc (sec p) := hwc.differentiableAt (mem_of_superset (hO'o.mem_nhds hO1)
      fun q hq => (hO'sub q hq).1)
    exact (h1.comp p (differentiableAt_polarSec u₀ hp.1.1)).differentiableWithinAt
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨hNq, -, hlt, hvlt, -⟩ := hO'sub _ hO1
    obtain ⟨hPt, -⟩ := HN _ hNq hs
    rw [hone p hp] at hPt hlt
    exact HΦ' _ _ ⟨hPt.1, hlt, hPt.2.2.1, hvlt⟩
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨hPt, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hPt
    exact hPt
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    have hlt := (hO'sub _ hO1).2.1
    have hp0 : p none ≠ 0 := by
      rw [← hone p hp]
      intro h0
      have : sec p none = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at hlt
      exact lt_irrefl _ hlt
    exact (Complex.exp_log hp0).symm
  · intro p hp
    obtain ⟨hO1, hs, hpp, -⟩ := hfacts p hp
    obtain ⟨-, -, hx, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hx
    funext a
    rw [← hx a, hpp]
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨-, hw, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hw
    exact hw
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨-, -, -, hν, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hν
    exact hν
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    have := (hO'sub _ hO1).2.2.2.2
    rw [hone p hp] at this
    exact this
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨-, -, -, -, hk, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hk
    exact hk
  · intro p hp Lam hLam
    obtain ⟨hO1, hs, hpp, hcz⟩ := hfacts p hp
    obtain ⟨-, -, -, -, -, hv⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp, hpp] at hv
    exact hv hcz Lam hLam

end S45

end Circle
