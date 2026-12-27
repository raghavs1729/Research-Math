import P.S45.PtLogCover
import P.S45.Pt2Graph
import P.S3.ChartHess

/-! # S45/Pt4LogAn — the analytic step of `HLog` (block the local chart) -/

open Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- `q ↦ ν_i(t(q), v(q))(e^{-t(q) b} h)` is differentiable at a chart point -/
private theorem differentiableAt_nu_scl {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G)
    {U : Set (ZX m₁ m₂ m₃ → ℂ)} (hU : IsOpen U) {tt : (ZX m₁ m₂ m₃ → ℂ) → ℂ}
    {vv : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (dtt : DifferentiableOn ℂ tt U) (dvv : DifferentiableOn ℂ vv U)
    (hPt : ∀ q ∈ U, G.Pt (tt q) (vv q)) {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ U) (i : Fin 3)
    (h : Idx m₁ m₂ m₃ → ℂ) :
    DifferentiableAt ℂ (fun q => G.nu (tt q) (vv q) (scl T (-tt q) h) i) p := by
  have hz : (tt p, vv p) ∈ S3.box G := S3.pt_mem_box G (hPt p hp)
  have hX : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => scl T (-z.1) h) (tt p, vv p) := by
    rw [differentiableAt_pi]
    intro a
    simp only [scl_apply]
    fun_prop
  have hd : DifferentiableAt ℂ (fun q => (tt q, vv q)) p :=
    ((dtt p hp).differentiableAt (hU.mem_nhds hp)).prodMk ((dvv p hp).differentiableAt (hU.mem_nhds hp))
  have h1 := S3.differentiableAt_nu holFDeriv_S3 hG hz hX i
  exact DifferentiableAt.comp p h1 hd

/-- the derivative in `v` of `ν_i(t, v)(k)` at fixed `t`, `k` -/
private theorem hasFDerivAt_nu_const {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hvs : v ∈ S3.slice G t)
    (k : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) :
    ∃ f' : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun v' => G.nu t v' k i) f' v ∧
      ∀ w, f' w = t * G.d2G t v i w (FocalChart.projL i k) := by
  obtain ⟨F, hFdef⟩ : ∃ F : (Idx m₁ m₂ m₃ → ℂ) → ((Idx m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ),
      F = fun v' => fderiv ℂ (fun u => G.p t u i) v' := ⟨_, rfl⟩
  have hF : DifferentiableAt ℂ F v := by
    rw [hFdef]
    exact (S3.differentiableOn_fderiv holFDeriv_S3 (S3.isOpen_slice t) (S3.differentiableOn_pi_slice hG t i) v
      hvs).differentiableAt ((S3.isOpen_slice t).mem_nhds hvs)
  have h2 := ((ContinuousLinearMap.apply ℂ ℂ (FocalChart.projL i k)).hasFDerivAt.comp v
    hF.hasFDerivAt).neg.const_mul t
  have h3 := (hasFDerivAt_const (listSum i k) v).add h2
  refine ⟨0 + t • -((ContinuousLinearMap.apply ℂ ℂ (FocalChart.projL i k)).comp (fderiv ℂ F v)), ?_, ?_⟩
  · have heq : (fun v' => G.nu t v' k i) =
        fun v' => listSum i k + t * -(F v' (FocalChart.projL i k)) := by
      rw [hFdef]; rfl
    rw [heq]
    exact h3
  · intro w
    rw [hFdef]
    simp [FocalChart.d2G]

set_option maxHeartbeats 1600000 in
/-- the derivative in `x_a` of the chart conormal `ν'_i` vanishes on `h`, if `ν_i(e^{-tb}h) = 0` and
`d²G_i(w, π_i e^{-tb} h) = 0` for all `w ∈ E` -/
theorem hL_of_kill {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G)
    {U : Set (ZX m₁ m₂ m₃ → ℂ)} (hU : IsOpen U) {tt : (ZX m₁ m₂ m₃ → ℂ) → ℂ}
    {vv : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (dtt : DifferentiableOn ℂ tt U) (dvv : DifferentiableOn ℂ vv U)
    (hPt : ∀ q ∈ U, G.Pt (tt q) (vv q))
    (htz : ∀ p ∈ U, ∀ q ∈ U, p none = q none → tt p = tt q)
    (e : Fin 3 → Idx m₁ m₂ m₃) {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ U)
    (hc : ∀ i, cnorm G T (tt p) (vv p) e i ≠ 0) (a : Idx m₁ m₂ m₃) (i : Fin 3) (h : Idx m₁ m₂ m₃ → ℂ)
    (hν0 : G.nu (tt p) (vv p) (scl T (-tt p) h) i = 0)
    (Hkill : ∀ w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
      G.d2G (tt p) (vv p) i w (FocalChart.projL i (scl T (-tt p) h)) = 0) :
    ∑ c, pdx a (fun q => nuPt G T (tt q) (vv q) e i c) p * h c = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ZX m₁ m₂ m₃ → ℂ, d = Pi.single (some a) (1 : ℂ) := ⟨_, rfl⟩
  obtain ⟨num, hnumdef⟩ : ∃ num : (ZX m₁ m₂ m₃ → ℂ) → ℂ,
      num = fun q => G.nu (tt q) (vv q) (scl T (-tt q) h) i := ⟨_, rfl⟩
  obtain ⟨den, hdendef⟩ : ∃ den : (ZX m₁ m₂ m₃ → ℂ) → ℂ,
      den = fun q => cnorm G T (tt q) (vv q) e i := ⟨_, rfl⟩
  have hnum : DifferentiableAt ℂ num p := by
    rw [hnumdef]; exact differentiableAt_nu_scl hG hU dtt dvv hPt hp i h
  have hden : DifferentiableAt ℂ den p := by
    rw [hdendef]; exact differentiableAt_nu_scl hG hU dtt dvv hPt hp i (uvec (e i))
  have hden0 : den p ≠ 0 := by rw [hdendef]; exact hc i
  have hnum0 : num p = 0 := by rw [hnumdef]; exact hν0
  have hφ : ∀ c, DifferentiableAt ℂ (fun q => nuPt G T (tt q) (vv q) e i c) p := by
    intro c
    have h1 := differentiableAt_nu_scl hG hU dtt dvv hPt hp i (uvec c)
    have h2 : DifferentiableAt ℂ (fun q => cnorm G T (tt q) (vv q) e i) p := by rw [← hdendef]; exact hden
    have h3 := h1.mul (h2.inv (hc i))
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    show nuPt G T (tt q) (vv q) e i c = _
    rw [nuPt, div_eq_mul_inv]; rfl
  -- the sum is the derivative of `num / den`
  have hsum : HasFDerivAt (fun q => ∑ c, nuPt G T (tt q) (vv q) e i c * h c)
      (∑ c, h c • fderiv ℂ (fun q => nuPt G T (tt q) (vv q) e i c) p) p :=
    HasFDerivAt.fun_sum fun c _ => (hφ c).hasFDerivAt.mul_const (h c)
  have hfun : (fun q => ∑ c, nuPt G T (tt q) (vv q) e i c * h c) = fun q => num q * (den q)⁻¹ := by
    funext q
    have := nvecC_nuPt (G := G) (T := T) (t := tt q) (v := vv q) e h i
    rw [nvecC] at this
    rw [this, hnumdef, hdendef, div_eq_mul_inv]
  rw [hfun] at hsum
  have hquot := hnum.hasFDerivAt.mul (hden.inv hden0).hasFDerivAt
  have huniq := hsum.unique hquot
  have hval : ∑ c, pdx a (fun q => nuPt G T (tt q) (vv q) e i c) p * h c = (den p)⁻¹ * fderiv ℂ num p d := by
    have h0 : ∑ c, pdx a (fun q => nuPt G T (tt q) (vv q) e i c) p * h c =
        ∑ c, h c * fderiv ℂ (fun q => nuPt G T (tt q) (vv q) e i c) p d :=
      Finset.sum_congr rfl fun c _ => by rw [pdx, ← hd, mul_comm]
    have h1 := congrArg (fun L : (ZX m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ => L d) huniq
    rw [h0]
    simpa [hnum0] using h1
  rw [hval]
  -- it remains: `fderiv num p d = 0`
  have hline : HasDerivAt (fun s : ℂ => p + s • d) d 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add p
    rw [one_smul] at h; exact h
  have hp0 : p + (0 : ℂ) • d = p := by rw [zero_smul, add_zero]
  have hg : HasDerivAt (fun s : ℂ => num (p + s • d)) (fderiv ℂ num p d) 0 :=
    hnum.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline hp0.symm
  have hvvd : DifferentiableAt ℂ vv p := (dvv p hp).differentiableAt (hU.mem_nhds hp)
  have hγ : HasDerivAt (fun s : ℂ => vv (p + s • d)) (fderiv ℂ vv p d) 0 :=
    hvvd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline hp0.symm
  have hevU : ∀ᶠ s in 𝓝 (0 : ℂ), p + s • d ∈ U :=
    hline.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [hp0]; exact hp))
  have hvs : vv p ∈ S3.slice G (tt p) := S3.pt_mem_box G (hPt p hp)
  obtain ⟨f', hf', hf'w⟩ := hasFDerivAt_nu_const hG hvs (scl T (-tt p) h) i
  have hfγ : HasDerivAt (fun s : ℂ => G.nu (tt p) (vv (p + s • d)) (scl T (-tt p) h) i)
      (f' (fderiv ℂ vv p d)) 0 :=
    hf'.comp_hasDerivAt_of_eq (0 : ℂ) hγ (by rw [hp0])
  have hev : (fun s : ℂ => num (p + s • d)) =ᶠ[𝓝 0]
      fun s : ℂ => G.nu (tt p) (vv (p + s • d)) (scl T (-tt p) h) i := by
    filter_upwards [hevU] with s hs
    have ht : tt (p + s • d) = tt p := by
      refine htz _ hs p hp ?_
      rw [hd]; simp
    rw [hnumdef]
    show G.nu (tt (p + s • d)) (vv (p + s • d)) (scl T (-tt (p + s • d)) h) i = _
    rw [ht]
  have hder : fderiv ℂ num p d = f' (fderiv ℂ vv p d) := hg.unique (hfγ.congr_of_eventuallyEq hev)
  -- the direction is in `E`
  have hw : fderiv ℂ vv p d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
    rw [zeroSum, Submodule.mem_iInf]
    intro l
    rw [LinearMap.mem_ker]
    have hl : HasDerivAt (fun s : ℂ => listSum l (vv (p + s • d))) (listSum l (fderiv ℂ vv p d)) 0 :=
      (LinearMap.toContinuousLinearMap (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)).hasFDerivAt.comp_hasDerivAt
        (0 : ℂ) hγ
    have hl0 : (fun s : ℂ => listSum l (vv (p + s • d))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [hevU] with s hs
      have hmem : vv (p + s • d) ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := (hPt _ hs).2.2.1
      rw [zeroSum, Submodule.mem_iInf] at hmem
      exact LinearMap.mem_ker.1 (hmem l)
    exact hl.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hl0)
  rw [hder, hf'w, Hkill _ hw, mul_zero, mul_zero]

end S45

end Circle
