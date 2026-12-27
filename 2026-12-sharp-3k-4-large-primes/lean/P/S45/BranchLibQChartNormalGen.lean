import P.S45.BranchLibQBase
import P.S45.BranchLibQChartNormal
import P.S3.VanishFin

/-!
# B3.5 `normalMaps` on generic sub-charts (holomorphic `ρ` with `ρ(0, ·) = 1`)

**Library fact missing** (`HolFDeriv`): the derivative of a holomorphic function of several complex variables is
holomorphic. mathlib has this only in one variable (`DifferentiableOn.contDiffOn` for `ℂ → E`). Reference:
L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2 (Cauchy integral formula in polydiscs;
holomorphic functions are `C^∞`, indeed analytic). Stated for scalar functions on `Fin n → ℂ`; transported here
(`differentiableOn_fderiv`). `ρ` involves `dG = −∂_v p`, whose holomorphy in `(t, v)` needs it.

`normalMaps_generic`: for every focal chart with the product structure there is a polynomial `c ≠ 0` such that for
`c(x) ≠ 0` (base point `projE' x` in the chart) conclusion of `normalMaps` holds verbatim for the
sub-chart `G.sub_Q (projE' x) δ`, some `δ > 0`, with `ρ = τ(t)(ũ₀, ũ₁, ũ₂) / det(νũ₀, νũ₁, νũ₂)`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

/-- **library fact (Hörmander §2.2)**: holomorphic functions of several variables have holomorphic derivatives -/
def HolFDeriv : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)), IsOpen U → DifferentiableOn ℂ f U →
    DifferentiableOn ℂ (fderiv ℂ f) U

theorem differentiableOn_fderiv (hHol : HolFDeriv) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [FiniteDimensional ℂ E'] {f : E' → ℂ} {U : Set E'} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U := by
  set g := f ∘ (finEquiv E').symm
  have hgd : DifferentiableOn ℂ g ((finEquiv E').symm ⁻¹' U) := transport_diff hf
  have hg := hHol _ g _ (transport_open hU) hgd
  have hmem : ∀ x ∈ U, (finEquiv E') x ∈ (finEquiv E').symm ⁻¹' U := fun x hx => by
    show (finEquiv E').symm ((finEquiv E') x) ∈ U
    rw [ContinuousLinearEquiv.symm_apply_apply]; exact hx
  have heq : ∀ x ∈ U, fderiv ℂ f x =
      (fderiv ℂ g ((finEquiv E') x)).comp ((finEquiv E') : E' →L[ℂ] (Fin (finrank ℂ E') → ℂ)) := by
    intro x hx
    have hf' : f = g ∘ (finEquiv E') := by funext y; simp [g]
    have hgx : DifferentiableAt ℂ g ((finEquiv E') x) :=
      hgd.differentiableAt ((transport_open hU).mem_nhds (hmem x hx))
    rw [hf', fderiv_comp x hgx (finEquiv E').differentiableAt, (finEquiv E').fderiv]
  refine DifferentiableOn.congr (f := fun x => (fderiv ℂ g ((finEquiv E') x)).comp ((finEquiv E') : E' →L[ℂ] _))
    ?_ heq
  intro x hx
  have h1 : DifferentiableAt ℂ (fun x => fderiv ℂ g ((finEquiv E') x)) x :=
    DifferentiableAt.comp (g := fderiv ℂ g) (f := (finEquiv E')) x
      ((hg _ (hmem x hx)).differentiableAt ((transport_open hU).mem_nhds (hmem x hx)))
      (finEquiv E').differentiableAt
  exact (h1.clm_comp (differentiableAt_const _)).differentiableWithinAt

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- the partial derivative in `v` through the full derivative -/
theorem fderiv_partial {F : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}
    (hF : DifferentiableAt ℂ F (t, v)) :
    fderiv ℂ (fun v' => F (t, v')) v = (fderiv ℂ F (t, v)).comp (ContinuousLinearMap.inr ℂ ℂ _) := by
  have h : HasFDerivAt (fun v' => F (t, v')) ((fderiv ℂ F (t, v)).comp (ContinuousLinearMap.inr ℂ ℂ _)) v :=
    hF.hasFDerivAt.comp v (hasFDerivAt_prodMk_right t v)
  exact h.fderiv

/-- `ν` along a differentiable family of vectors is differentiable (needs `HolFDeriv`) -/
theorem differentiableAt_nu (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G)
    {X : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G)
    (hX : DifferentiableAt ℂ X z) (i : Fin 3) :
    DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.nu z.1 z.2 (X z) i) z := by
  set F : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun z => G.p z.1 z.2 i
  have hFd : DifferentiableOn ℂ F (box G) := fun z hz =>
    ((differentiableAt_pi.1 (differentiableAt_pu hG hz)) i).differentiableWithinAt
  have hF' := differentiableOn_fderiv hHol (isOpen_box G) hFd
  have heq : ∀ᶠ z' in 𝓝 z, G.nu z'.1 z'.2 (X z') i =
      listSum i (X z') + z'.1 * -(fderiv ℂ F z' (0, FocalChart.projL i (X z'))) := by
    filter_upwards [(isOpen_box G).mem_nhds hz] with z' hz'
    have hd : DifferentiableAt ℂ F (z'.1, z'.2) := (hFd z' hz').differentiableAt ((isOpen_box G).mem_nhds hz')
    simp only [FocalChart.nu, FocalChart.dG]
    rw [show (fun v' => G.p z'.1 v' i) = fun v' => F (z'.1, v') from rfl, fderiv_partial hd]
    rfl
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hls : DifferentiableAt ℂ (fun z' => listSum i (X z')) z :=
    (LinearMap.toContinuousLinearMap (listSum i : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)).differentiableAt.comp z hX
  have hproj : DifferentiableAt ℂ (fun z' => FocalChart.projL i (X z')) z := by
    rw [differentiableAt_pi]
    intro a
    simp only [FocalChart.projL]
    split_ifs
    · exact ((differentiableAt_pi.1 hX) a).sub (hls.const_mul _)
    · exact differentiableAt_const _
  have hpair : DifferentiableAt ℂ (fun z' => ((0 : ℂ), FocalChart.projL i (X z'))) z :=
    (differentiableAt_const _).prodMk hproj
  have happ : DifferentiableAt ℂ (fun z' => fderiv ℂ F z' (0, FocalChart.projL i (X z'))) z :=
    ((hF' z hz).differentiableAt ((isOpen_box G).mem_nhds hz)).clm_apply hpair
  exact hls.add (differentiableAt_fst.mul happ.neg)

theorem differentiableAt_tri {t : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ} {a b c : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (ht : DifferentiableAt ℂ t z) (ha : DifferentiableAt ℂ a z)
    (hb : DifferentiableAt ℂ b z) (hc : DifferentiableAt ℂ c z) :
    DifferentiableAt ℂ (fun y => tri (T.tauExp (t y)) (a y) (b y) (c y)) z := by
  have hτ : ∀ u v w, DifferentiableAt ℂ (fun y => T.tauExp (t y) u v w) z := fun u v w => by
    have h : Differentiable ℂ (fun s : ℂ => T.tauExp s u v w) := by
      have : (fun s : ℂ => T.tauExp s u v w) = fun s => Jform u v w + s * tau1 T s u v w := by
        funext s; exact tauExp_eq T s u v w
      rw [this]
      exact (differentiable_const _).add (differentiable_id.mul (differentiable_tau1 T u v w))
    exact (h (t z)).comp z ht
  simp only [tri_apply']
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ => ?_
  exact ((((differentiableAt_pi.1 ha) k).mul ((differentiableAt_pi.1 hb) i)).mul
    ((differentiableAt_pi.1 hc) j)).mul (hτ k i j)

/-- numerator, denominator and block determinant of `ρ` -/
def numF (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ℂ :=
  tri (T.tauExp z.1) (uz T hn J (pu G) z 0) (uz T hn J (pu G) z 1) (uz T hn J (pu G) z 2)

def denF (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ℂ :=
  det3 (G.nu z.1 z.2 (uz T hn J (pu G) z 0)) (G.nu z.1 z.2 (uz T hn J (pu G) z 1))
    (G.nu z.1 z.2 (uz T hn J (pu G) z 2))

def blkF (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ℂ :=
  ((Mt T hn z (pu G z)).submatrix (jv J) (jv J)).det

theorem differentiableAt_uz (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G)
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) (l : Fin 3) :
    DifferentiableAt ℂ (fun z => uz T hn J (pu G) z l) z := by
  have h1 : DifferentiableAt ℂ (fun z => (z, pu G z)) z := differentiableAt_id.prodMk (differentiableAt_pu hG hz)
  have h2 : DifferentiableAt ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) =>
      kv T hn J x.1 x.2 (Pi.single (rep hn l) 1)) (z, pu G z) :=
    (contDiffAt_kv T hn J 1 (Pi.single (rep hn l) 1) (z, pu G z)).differentiableAt one_ne_zero
  exact DifferentiableAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) =>
      kv T hn J x.1 x.2 (Pi.single (rep hn l) 1)) (f := fun z => (z, pu G z)) z h2 h1

theorem differentiableAt_numF (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G)
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) : DifferentiableAt ℂ (numF T hn J G) z :=
  differentiableAt_tri differentiableAt_fst (differentiableAt_uz hn J hG hz 0) (differentiableAt_uz hn J hG hz 1)
    (differentiableAt_uz hn J hG hz 2)

theorem differentiableAt_denF (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    (hG : IsFocalChart T Rsp G) {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) :
    DifferentiableAt ℂ (denF T hn J G) z := by
  have h := fun l i => differentiableAt_nu hHol hG hz (differentiableAt_uz hn J hG hz l) i
  unfold denF
  simp only [det3]
  exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).add
    ((h 0 1).mul (((h 1 2).mul (h 2 0)).sub ((h 1 0).mul (h 2 2))))).add
    ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))

theorem denF_zero (hn : Nonempty3 m₁ m₂ m₃) {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J)
    (v : Idx m₁ m₂ m₃ → ℂ) : denF T hn J G (0, v) = blkF T hn J G (0, v) ^ 3 := by
  have hν0 : ∀ w, G.nu 0 v w = us w := fun w => by funext i; simp [FocalChart.nu, us]
  unfold denF blkF
  simp only [hν0, us_uz T hn hJ]
  simp [det3]; ring

theorem numF_zero (hn : Nonempty3 m₁ m₂ m₃) {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J)
    (v : Idx m₁ m₂ m₃ → ℂ) : numF T hn J G (0, v) = blkF T hn J G (0, v) ^ 3 := by
  unfold numF blkF
  rw [tauExp_zero, tri_Jform_eq hn, us_uz T hn hJ, us_uz T hn hJ, us_uz T hn hJ]
  simp [det3]; ring

set_option maxHeartbeats 2000000 in
/-- **B3.5, corrected**: conclusion verbatim on a sub-chart at a generic base point -/
theorem normalMaps_sub (hHol : HolFDeriv) (_hU : True) (_hstrip : StripTheorem)
    (MM : TrioN m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hn : Nonempty3 m₁ m₂ m₃) {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK MM.T)
    (v₁ : Idx m₁ m₂ m₃ → ℂ) (hxρ : ‖v₁ - G.v₀‖ < G.ρ) (hA₁ : (blkA J (Nm MM.T hn 0 v₁ 0)).det ≠ 0) :
    ∃ δ > 0, (∀ t v, (G.sub_Q (v₁) δ).Pt t v → G.Pt t v) ∧
    ∃ ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ,
      DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ρ tv.1 tv.2)
        (Metric.ball 0 (G.sub_Q (v₁) δ).ε ×ˢ Metric.ball (G.sub_Q (v₁) δ).v₀ (G.sub_Q (v₁) δ).ρ) ∧
      (∀ v, ‖v - (G.sub_Q (v₁) δ).v₀‖ < (G.sub_Q (v₁) δ).ρ → ρ 0 v = 1) ∧
      ∀ t v, (G.sub_Q (v₁) δ).Pt t v →
        ρ t v ≠ 0 ∧
        (∀ c : Fin 3 → ℂ, ∃ h ∈ (G.sub_Q (v₁) δ).Kker MM.T t v, (G.sub_Q (v₁) δ).nu t v h = c) ∧
        (∀ p, ∀ h ∈ (G.sub_Q (v₁) δ).Kker MM.T t v, ∀ l ∈ (G.sub_Q (v₁) δ).Kker MM.T t v,
          tau3 MM.T t p h l = ρ t v * FocalChart.det3 ((G.sub_Q (v₁) δ).nu t v p)
            ((G.sub_Q (v₁) δ).nu t v h) ((G.sub_Q (v₁) δ).nu t v l)) ∧
        (∀ h ∈ (G.sub_Q (v₁) δ).Kker MM.T t v, ∀ l ∈ (G.sub_Q (v₁) δ).Kker MM.T t v, ∀ p,
          (G.sub_Q (v₁) δ).theta MM.T t v (ρ t v) h l p = 0) ∧
        (G.sub_Q (v₁) δ).y t v ∈ (G.sub_Q (v₁) δ).H0 MM.T t v ∧
        (∀ z, (∀ p, (G.sub_Q (v₁) δ).ωth MM.T t v (ρ t v) z p = 0) ↔
          z ∈ (G.sub_Q (v₁) δ).Kker MM.T t v) ∧
        (∀ h ∈ (G.sub_Q (v₁) δ).Kker MM.T t v, ∃ A, (G.sub_Q (v₁) δ).Represents MM.T t v (ρ t v) h A) ∧
        (∀ h ∈ (G.sub_Q (v₁) δ).Kker MM.T t v, ∀ A, (G.sub_Q (v₁) δ).Represents MM.T t v (ρ t v) h A →
          ∀ z p, (G.sub_Q (v₁) δ).ωth MM.T t v (ρ t v) (A z) p =
            (G.sub_Q (v₁) δ).ωth MM.T t v (ρ t v) z (A p)) := by
  classical
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), v₁) with hz₀def
  have hz₀ : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hxρ⟩
  have hΔ0 : blkF MM.T hn J G z₀ ≠ 0 := by
    show ((Mt MM.T hn z₀ (pu G z₀)).submatrix (jv J) (jv J)).det ≠ 0
    rw [Mt_zero_sub MM.T hn hJ]; exact hA₁
  have cΔ : ContinuousAt (blkF MM.T hn J G) z₀ :=
    continuousAt_Mt_det (T := MM.T) hn J (differentiableAt_pu hG hz₀).continuousAt
  have cden : ContinuousAt (denF MM.T hn J G) z₀ := (differentiableAt_denF hHol hn J hG hz₀).continuousAt
  have hden₀ : denF MM.T hn J G z₀ ≠ 0 := by
    rw [hz₀def, denF_zero hn hJ]; exact pow_ne_zero _ hΔ0
  have hboxev : ∀ᶠ z in 𝓝 z₀, z ∈ box G := (isOpen_box G).mem_nhds hz₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((local_nondeg hn hG hJ hcard hxρ hA₁).and (hboxev.and
      ((cΔ.eventually_ne hΔ0).and (cden.eventually_ne hden₀))))
  have hsub_ball : ∀ t v, ‖t‖ < δ → ‖v - v₁‖ < δ → dist (t, v) z₀ < δ := fun t v ht hv => by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]; exact ⟨ht, hv⟩
  have hPt : ∀ t v, (G.sub_Q v₁ δ).Pt t v → G.Pt t v := fun t v hpt =>
    ((hball (FocalChart.sub_dist_Q hpt)).1 (norm_pos_iff.1 hpt.1) hpt.2.2.1).1
  refine ⟨δ, hδ, hPt, fun t v => numF MM.T hn J G (t, v) / denF MM.T hn J G (t, v), ?_, ?_, ?_⟩
  · -- holomorphy
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have hz := hball (hsub_ball t v ht hv)
    have h := (differentiableAt_numF hn J hG hz.2.1).mul ((differentiableAt_denF hHol hn J hG hz.2.1).inv hz.2.2.2)
    show DifferentiableWithinAt ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      numF MM.T hn J G (tv.1, tv.2) / denF MM.T hn J G (tv.1, tv.2)) _ (t, v)
    simp only [Prod.mk.eta, div_eq_mul_inv]
    exact h.differentiableWithinAt
  · intro v hv
    have hz := hball (hsub_ball 0 v (by simpa using hδ) hv)
    show numF MM.T hn J G (0, v) / denF MM.T hn J G (0, v) = 1
    rw [numF_zero hn hJ, denF_zero hn hJ]
    exact div_self (pow_ne_zero _ hz.2.2.1)
  · intro t v hpt
    have hpt' := hPt t v hpt
    have hz := hball (FocalChart.sub_dist_Q hpt)
    obtain ⟨-, -, hUK, hvol, -⟩ := hz.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
    have hnd : NondegPt MM.T G t v :=
      ⟨uz MM.T hn J (pu G) (t, v), fun l => (mem_Kker_iff _ _ _ _ _).2 (hUK l), by rw [tau3_eq_tri]; exact hvol⟩
    obtain ⟨ρ₀, hρ0, hi, hrel, hiii, hiv, hv', hvi, hsa⟩ := normalMaps_pt hn hG hsep hpt' hnd
    have hρ : ρ₀ = numF MM.T hn J G (t, v) / denF MM.T hn J G (t, v) := by
      have := hrel (uz MM.T hn J (pu G) (t, v) 0) (uz MM.T hn J (pu G) (t, v) 1)
        ((mem_Kker_iff _ _ _ _ _).2 (hUK 1)) (uz MM.T hn J (pu G) (t, v) 2) ((mem_Kker_iff _ _ _ _ _).2 (hUK 2))
      rw [tau3_eq_tri, det3_eq] at this
      rw [eq_div_iff hz.2.2.2]
      exact this.symm
    beta_reduce
    rw [← hρ]
    exact ⟨hρ0, hi, hrel, hiii, hiv, hv', hvi, hsa⟩

set_option maxHeartbeats 1000000 in
/-- **B3.5, corrected**: conclusion verbatim on a sub-chart at a generic base point -/
theorem normalMaps_generic (hHol : HolFDeriv) (hU : True) (hstrip : StripTheorem)
    (MM : TrioN m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub_Q (projE' x) δ).Pt t v → G.Pt t v) ∧
    ∃ ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ,
      DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ρ tv.1 tv.2)
        (Metric.ball 0 (G.sub_Q (projE' x) δ).ε ×ˢ Metric.ball (G.sub_Q (projE' x) δ).v₀ (G.sub_Q (projE' x) δ).ρ) ∧
      (∀ v, ‖v - (G.sub_Q (projE' x) δ).v₀‖ < (G.sub_Q (projE' x) δ).ρ → ρ 0 v = 1) ∧
      ∀ t v, (G.sub_Q (projE' x) δ).Pt t v →
        ρ t v ≠ 0 ∧
        (∀ c : Fin 3 → ℂ, ∃ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, (G.sub_Q (projE' x) δ).nu t v h = c) ∧
        (∀ p, ∀ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ l ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v,
          tau3 MM.T t p h l = ρ t v * FocalChart.det3 ((G.sub_Q (projE' x) δ).nu t v p)
            ((G.sub_Q (projE' x) δ).nu t v h) ((G.sub_Q (projE' x) δ).nu t v l)) ∧
        (∀ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ l ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ p,
          (G.sub_Q (projE' x) δ).theta MM.T t v (ρ t v) h l p = 0) ∧
        (G.sub_Q (projE' x) δ).y t v ∈ (G.sub_Q (projE' x) δ).H0 MM.T t v ∧
        (∀ z, (∀ p, (G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) z p = 0) ↔
          z ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v) ∧
        (∀ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∃ A, (G.sub_Q (projE' x) δ).Represents MM.T t v (ρ t v) h A) ∧
        (∀ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ A, (G.sub_Q (projE' x) δ).Represents MM.T t v (ρ t v) h A →
          ∀ z p, (G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) (A z) p =
            (G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) z (A p)) := by
  have hn := nonempty3_of_MM MM
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block MM.T hn
  exact ⟨c, hc, fun x hx hxρ =>
    normalMaps_sub hHol hU hstrip MM Rsp G hG hsep hn hJ hcard (projE' x) hxρ (hcA x hx)⟩

end S3Q
