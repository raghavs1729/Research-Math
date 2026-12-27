import P.S3.TanPoint
import P.S3.TanLocal
import P.S3.TanPkg
import P.S3.TanPoint2
import P.S45.AlgBranchGauss
import P.S45.GraphChartY1
import P.S45.GraphChartCover

/-!
# S45/GaussFibre — the chart input (B4) `GaussFibreAt` on generic sub-charts

`onGenSub_gaussFibre`: for a polynomial `F` in `z` and list `i` vanishing on the graph of a separated focal chart
`G`, the linear Gauss fibre `y + (K ∩ ker ν_i)` lies in `F = 0` at every point of a generic sub-chart:
`OnGenSub G (GaussFibreAt T G F i)`. Source: w2-a6.tex, `lem:w2-tangency` (a) ("Linear fibres of the Gauss map",
"Application": for `w ∈ K`, `ν_i w = 0`, small, `y_i + w_i` lies on the same fibre of the conormal, hence in `X_i`),
under its hypothesis `b_D ≤ b_E` (here claim (4) `bDs = bEs`, as in `S3.tangencyB39_proof`).

Proof. Fix `t`. (1) Seed (`gauss_seed`): at a point `v₀` of maximal Hessian rank of `p_i(t, ·)` on the sub-chart
ball, the library fact `GaussLinearFibre` (proved: `AlgBranch.gaussLinearFibre`) applied to the family constant in the
parameter gives the linear-fibre property near `v₀`; with `gfn_kernel`, `fibre_move`, `y_list_eq` (the B3.9
files) `F(e^t, e^{tb}(y + w)) = 0` for small `w ∈ K ∩ ker ν_i`, hence (identity theorem on the line `s ↦ y + s w`)
for all such `w`, at every `v` near `v₀`. (2) Spread over the (convex, hence connected) ball in `v`: near each point
the kernel is parametrized holomorphically and surjectively by Cramer's rule (`kv`, `exists_kv`), and
`h(e) = ν_i(k₀) k(e) − ν_i(k(e)) k₀` runs over all of `K ∩ ker ν_i`; the function
`(u, e) ↦ F(e^t, e^{tb}(y(t, Πu) + h(u, e)))` is holomorphic on a convex set and vanishes on an open subset as soon
as the property holds near one point of the ball (`eqOn_zero_of_convex`, one-variable identity theorem along lines).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Circle

namespace S45

open S3

/-! ### the identity theorem on a convex open set, through lines -/

/-- a holomorphic function on a convex open set vanishing near one point vanishes on the set -/
theorem eqOn_zero_of_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U) (hf : DifferentiableOn ℂ f U)
    {a : V} (ha : a ∈ U) (h0 : f =ᶠ[𝓝 a] 0) : ∀ b ∈ U, f b = 0 := by
  intro b hb
  set ℓ : ℂ → V := fun s => a + s • (b - a)
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  set Λ := ℓ ⁻¹' U
  have hΛo : IsOpen Λ := hU.preimage hℓc
  have hΛc : Convex ℝ Λ := by
    intro x hx y hy p q hp hq hpq
    show ℓ (p • x + q • y) ∈ U
    have e : ℓ (p • x + q • y) = p • ℓ x + q • ℓ y := by
      calc ℓ (p • x + q • y) = (p + q) • a + (p • x) • (b - a) + (q • y) • (b - a) := by
            simp only [ℓ, hpq, one_smul, add_smul, add_assoc]
        _ = (p + q) • a + p • (x • (b - a)) + q • (y • (b - a)) := by rw [smul_assoc, smul_assoc]
        _ = p • ℓ x + q • ℓ y := by simp only [ℓ, smul_add, add_smul]; abel
    rw [e]
    exact hc hx hy hp hq hpq
  have h0Λ : (0 : ℂ) ∈ Λ := by show ℓ 0 ∈ U; simpa [ℓ] using ha
  have h1Λ : (1 : ℂ) ∈ Λ := by show ℓ 1 ∈ U; simpa [ℓ] using hb
  have hg : DifferentiableOn ℂ (f ∘ ℓ) Λ := by
    intro s hs
    have h1 : DifferentiableAt ℂ f (ℓ s) := (hf _ hs).differentiableAt (hU.mem_nhds hs)
    have h2 : DifferentiableAt ℂ ℓ s :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const _)
    exact (h1.comp s h2).differentiableWithinAt
  have han : AnalyticOnNhd ℂ (f ∘ ℓ) Λ := hg.analyticOnNhd hΛo
  have hz : (f ∘ ℓ) =ᶠ[𝓝 0] 0 := by
    have : Tendsto ℓ (𝓝 0) (𝓝 a) := by
      have := hℓc.tendsto 0; simpa [ℓ] using this
    exact this.eventually h0
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΛc.isPreconnected h0Λ hz h1Λ
  simpa [ℓ] using this

/-! ### generalities on the kernel `K` -/

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

theorem Kker_sub' {t : ℂ} {v a b : Idx m₁ m₂ m₃ → ℂ} (ha : a ∈ H.Kker T t v) (hb : b ∈ H.Kker T t v) :
    a - b ∈ H.Kker T t v := by
  show T.Lt t (H.y t v) *ᵥ (a - b) = 0
  rw [Matrix.mulVec_sub, show T.Lt t (H.y t v) *ᵥ a = 0 from ha, show T.Lt t (H.y t v) *ᵥ b = 0 from hb, sub_zero]

theorem Kker_smul' {t : ℂ} {v a : Idx m₁ m₂ m₃ → ℂ} (c : ℂ) (ha : a ∈ H.Kker T t v) : c • a ∈ H.Kker T t v := by
  show T.Lt t (H.y t v) *ᵥ (c • a) = 0
  rw [Matrix.mulVec_smul, show T.Lt t (H.y t v) *ᵥ a = 0 from ha, smul_zero]

theorem nu_sub' {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (a b : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) :
    H.nu t v (a - b) i = H.nu t v a i - H.nu t v b i := by
  rw [← nuL_apply, map_sub, Pi.sub_apply, nuL_apply, nuL_apply]

theorem nu_smul' {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (c : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) :
    H.nu t v (c • a) i = c * H.nu t v a i := by
  rw [← nuL_apply, map_smul, Pi.smul_apply, nuL_apply, smul_eq_mul]

theorem gaussFibreAt_iff_Fev {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {i : Fin 3} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} :
    GaussFibreAt T H F i t v ↔ ∀ h ∈ H.Kker T t v, H.nu t v h i = 0 → Fev T t F (H.y t v + h) = 0 :=
  Iff.rfl

/-! ### the seed: the linear-fibre property at a fixed `t` -/

set_option maxHeartbeats 800000 in
/-- at a fixed `t`, a point of the sub-chart ball near which `dp_i(t, ·)` is constant along small Hessian-kernel
vectors -/
theorem gauss_seed (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hn : Nonempty3 m₁ m₂ m₃)
    (hH : IsFocalChart T Rsp H) (i : Fin 3) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsubPt : ∀ t v, (H.sub v₁ δ₀).Pt t v → H.Pt t v) {t : ℂ} (ht0 : 0 < ‖t‖) (htδ : ‖t‖ < δ₀) :
    ∃ v₀, (H.sub v₁ δ₀).Pt t v₀ ∧ ∃ δG > 0, ∀ q : Idx m₁ m₂ m₃ → ℂ, ‖q - v₀‖ < δG →
      ∀ lam : Idx m₁ m₂ m₃ → ℂ, (∀ β, fderiv ℂ (fun q' => fderiv ℂ (gfn H hn i t) q' β) q lam = 0) → ‖lam‖ < δG →
        ∀ β, fderiv ℂ (gfn H hn i t) (q + lam) β = fderiv ℂ (gfn H hn i t) q β := by
  classical
  set B : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := {w | ‖projPi hn w.2 - v₁‖ < δ₀}
  have c2 : Continuous fun w : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ‖projPi hn w.2 - v₁‖ :=
    (((projPi hn).continuous.comp continuous_snd).sub continuous_const).norm
  have hBopen : IsOpen B := isOpen_lt c2 continuous_const
  have hBsub : ∀ w ∈ B, (H.sub v₁ δ₀).Pt t (projPi hn w.2) := fun w hw => ⟨ht0, htδ, projPi_mem hn _, hw⟩
  have hBdom : ∀ w ∈ B, (t, projPi hn w.2) ∈ box H := fun w hw => pt_mem_box H (hsubPt _ _ (hBsub w hw))
  have hBne : B.Nonempty := ⟨((0 : ℂ), v₁), by
    show ‖projPi hn v₁ - v₁‖ < δ₀
    simp [projPi_of_mem hn hv₁, hδ₀]⟩
  set M : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun w =>
    Matrix.of fun α β => fderiv ℂ (fun q => fderiv ℂ (gfn H hn i t) q (Pi.single β 1)) w.2 (Pi.single α 1)
  have hMc : ∀ α β, ContinuousOn (fun w => M w α β) B := fun α β => by
    have h := (continuousOn_gfn_entry hHol hn hH i α β).comp
      ((continuous_const (y := t)).prodMk continuous_snd).continuousOn
      (fun w (hw : w ∈ B) => (hBdom w hw : (t, projPi hn w.2) ∈ box H))
    exact h
  obtain ⟨m, x₀, hx₀B, hWopen, hx₀W, hWrank⟩ := exists_const_rank hBopen hBne hMc
  set W := {x ∈ B | m ≤ (M x).rank}
  have hdiff : DifferentiableOn ℂ (fun w : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (fun (_ : ℂ) q => gfn H hn i t q) w.1 w.2) W := by
    intro w hw
    have h := (differentiableOn_gfn (H := H) hn hH i) (t, w.2) (hBdom w hw.1)
    have hopen := isOpen_gfn_dom (H := H) hn
    have h2 := h.differentiableAt (hopen.mem_nhds (hBdom w hw.1))
    exact (h2.comp w ((differentiableAt_const t).prodMk differentiableAt_snd)).differentiableWithinAt
  set v₀ := projPi hn x₀.2
  have hPv : projPi hn v₀ = v₀ := projPi_of_mem hn (projPi_mem hn _)
  have hw₀B : (x₀.1, v₀) ∈ B := by show ‖projPi hn v₀ - v₁‖ < δ₀; rw [hPv]; exact hx₀B
  have hMP : M (x₀.1, v₀) = M x₀ := by
    ext α β; exact gfn_entry_P hHol hn hH i (hBdom x₀ hx₀B) α β
  have hw₀W : (x₀.1, v₀) ∈ W := ⟨hw₀B, by rw [hMP]; exact hx₀W.2⟩
  obtain ⟨δG, hδG, hGF⟩ := hGauss (Idx m₁ m₂ m₃) (fun _ q => gfn H hn i t q) W m hWopen hdiff
    (fun w hw => hWrank w hw) (x₀.1, v₀) hw₀W
  have hpt₀ : (H.sub v₁ δ₀).Pt t v₀ := by
    have := hBsub _ hw₀B; simpa [hPv] using this
  exact ⟨v₀, hpt₀, δG, hδG, fun q hq lam hlam hlδ β => hGF x₀.1 q (by simp [hδG]) hq lam hlam hlδ β⟩

/-! ### the fibre property at a good point with the linear-fibre property -/

/-- `Fev` along a line through `x` is holomorphic -/
theorem differentiable_Fev_line (t : ℂ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (x h : Idx m₁ m₂ m₃ → ℂ) :
    Differentiable ℂ (fun s : ℂ => Fev T t F (x + s • h)) := by
  have h1 : Differentiable ℂ (fun s : ℂ => x + s • h) :=
    (differentiable_const _).add (differentiable_id.smul_const _)
  exact (differentiable_Fev (T := T) t F).comp h1

set_option maxHeartbeats 1600000 in
/-- **the Gauss fibre at a good point** where `dp_i(t, ·)` is constant along small Hessian-kernel vectors -/
theorem gaussFibre_of_linear (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H)
    (hsep : Sep H) (i : Fin 3) {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hF : OnlyList i F)
    (hvan : ∀ t v, H.Pt t v → Fev T t F (H.y t v) = 0) {t : ℂ} {q : Idx m₁ m₂ m₃ → ℂ} (hpt : H.Pt t q)
    (Q : GoodPt H T t q) (H2 : Hess2 H T t q Q.ρ₀) {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
    (hvs : ∀ j, vs j ∈ H.Kker T t q) (hνvs : ∀ j, H.nu t q (vs j) = Pi.single j 1)
    (h1 : Ident1 H T t q Q.ρ₀ vs) {δ : ℝ} (hδ : 0 < δ)
    (hGF : ∀ lam : Idx m₁ m₂ m₃ → ℂ, (∀ β, fderiv ℂ (fun q' => fderiv ℂ (gfn H hn i t) q' β) q lam = 0) →
      ‖lam‖ < δ → ∀ β, fderiv ℂ (gfn H hn i t) (q + lam) β = fderiv ℂ (gfn H hn i t) q β) :
    GaussFibreAt T H F i t q := by
  classical
  have hbox : (t, q) ∈ box H := pt_mem_box H hpt
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_box H) _ hbox
  have hslice0 : ∀ lam : Idx m₁ m₂ m₃ → ℂ, ‖lam‖ < r → (t, q + lam) ∈ box H := fun lam hl => by
    refine hrb ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left]
    exact max_lt hr hl
  set δ' := min δ r
  have hδ' : 0 < δ' := lt_min hδ hr
  have hGF' : ∀ lam : Idx m₁ m₂ m₃ → ℂ, (∀ β, fderiv ℂ (fun q' => fderiv ℂ (gfn H hn i t) q' β) q lam = 0) →
      ‖lam‖ < δ' → ∀ β, fderiv ℂ (gfn H hn i t) (q + lam) β = fderiv ℂ (gfn H hn i t) q β :=
    fun lam hl hlδ => hGF lam hl (lt_of_lt_of_le hlδ (min_le_left _ _))
  have hslice : ∀ lam : Idx m₁ m₂ m₃ → ℂ, ‖lam‖ < δ' → q + lam ∈ slice H t := fun lam hl =>
    hslice0 lam (lt_of_lt_of_le hl (min_le_right _ _))
  have ht : t ≠ 0 := norm_pos_iff.1 hpt.1
  -- small vectors
  have small : ∀ h ∈ H.Kker T t q, H.nu t q h i = 0 → ‖FocalChart.projL i h‖ < δ' →
      Fev T t F (H.y t q + h) = 0 := by
    intro h hh hhi hlt
    have hker := gfn_kernel hn hH hsep hHol hpt Q H2 hvs hνvs h1 i hh hhi
    obtain ⟨hp, -⟩ := fibre_move hn hH hHol hpt i hGF' hslice (projL_mem_E hn i h) hker hlt
    have hE : q + FocalChart.projL i h ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
      Submodule.add_mem _ hpt.2.2.1 (projL_mem_E hn i h)
    have hpt' : H.Pt t (q + FocalChart.projL i h) := pt_of_box H (hslice _ hlt) ht hE
    rw [← hvan t _ hpt']
    refine evalZX_congr_list hF _ fun a ha => ?_
    show Complex.exp (t * (T.startOf a : ℂ)) * (H.y t q + h) a =
      Complex.exp (t * (T.startOf a : ℂ)) * H.y t (q + FocalChart.projL i h) a
    rw [y_list_eq hhi hp a ha]
  -- all vectors: the line `s ↦ y + s h`
  intro h hh hhi
  show Fev T t F (H.y t q + h) = 0
  have hev : (fun s : ℂ => Fev T t F (H.y t q + s • h)) =ᶠ[𝓝 0] 0 := by
    have hc : Tendsto (fun s : ℂ => ‖FocalChart.projL i (s • h)‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℂ => ‖projLL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) i (s • h)‖ :=
        ((projLL i).continuous.comp (continuous_id.smul continuous_const)).norm
      have h0 := this.tendsto 0
      simp only [zero_smul, map_zero, norm_zero] at h0
      exact h0
    filter_upwards [hc.eventually (gt_mem_nhds hδ')] with s hs
    exact small _ (Kker_smul' s hh) (by rw [nu_smul', hhi, mul_zero]) hs
  have := eqOn_zero_of_convex isOpen_univ convex_univ (differentiable_Fev_line t F _ h).differentiableOn
    (Set.mem_univ 0) hev 1 (Set.mem_univ 1)
  simpa using this

/-! ### holomorphic dependence at a fixed `t` -/

/-- the kernel vectors are linear in the free coordinates -/
def kvL (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (q : Fin 3 → ℂ) :
    (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) where
  toFun e := kv T hn J z q e
  map_add' e e' := kv_add T hn J z q e e'
  map_smul' c e := kv_smul T hn J z q c e

theorem kv_sum (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (q : Fin 3 → ℂ)
    (e : Idx m₁ m₂ m₃ → ℂ) :
    kv T hn J z q e = ∑ b, e b • kv T hn J z q (fun j => if b = j then (1 : ℂ) else 0) := by
  have h := congrArg (kvL (T := T) hn J z q) (pi_eq_sum_univ e)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

attribute [local irreducible] S3.kv

theorem differentiableAt_kvU1 (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) (J : Finset (Idx m₁ m₂ m₃))
    (t : ℂ) {u : Idx m₁ m₂ m₃ → ℂ} (hw : (t, projPi hn u) ∈ box H) (e : Idx m₁ m₂ m₃ → ℂ) :
    DifferentiableAt ℂ (fun u : Idx m₁ m₂ m₃ → ℂ =>
      kv T hn J (t, projPi hn u) (pu H (t, projPi hn u)) e) u := by
  have hL : DifferentiableAt ℂ (fun u : Idx m₁ m₂ m₃ → ℂ => (t, projPi hn u)) u :=
    (differentiableAt_const t).prodMk (projPi hn).differentiableAt
  have hg : DifferentiableAt ℂ (fun u : Idx m₁ m₂ m₃ → ℂ =>
      ((t, projPi hn u), pu H (t, projPi hn u))) u :=
    hL.prodMk (DifferentiableAt.comp (g := pu H) (f := fun u : Idx m₁ m₂ m₃ → ℂ => (t, projPi hn u)) u
      (differentiableAt_pu hH hw) hL)
  have hk : DifferentiableAt ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => kv T hn J x.1 x.2 e)
      ((t, projPi hn u), pu H (t, projPi hn u)) :=
    (contDiffAt_kv T hn J 1 e _).differentiableAt one_ne_zero
  exact DifferentiableAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => kv T hn J x.1 x.2 e)
    (f := fun u : Idx m₁ m₂ m₃ → ℂ => ((t, projPi hn u), pu H (t, projPi hn u))) u hk hg

theorem differentiableAt_kvU (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) (J : Finset (Idx m₁ m₂ m₃))
    (t : ℂ) {w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)} (hw : (t, projPi hn w.1) ∈ box H) :
    DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) =>
      kv T hn J (t, projPi hn w.1) (pu H (t, projPi hn w.1)) w.2) w := by
  have hb : ∀ b, DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) =>
      kv T hn J (t, projPi hn w.1) (pu H (t, projPi hn w.1)) (fun j => if b = j then (1 : ℂ) else 0)) w := fun b =>
    DifferentiableAt.comp (g := fun u : Idx m₁ m₂ m₃ → ℂ =>
      kv T hn J (t, projPi hn u) (pu H (t, projPi hn u)) (fun j => if b = j then (1 : ℂ) else 0)) w
      (differentiableAt_kvU1 hn hH J t hw _) differentiableAt_fst
  have e : (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) =>
      kv T hn J (t, projPi hn w.1) (pu H (t, projPi hn w.1)) w.2) = fun w =>
      ∑ b, w.2 b • kv T hn J (t, projPi hn w.1) (pu H (t, projPi hn w.1)) (fun j => if b = j then (1 : ℂ) else 0) :=
    funext fun w => kv_sum hn J _ _ _
  rw [e]
  have hs : ∀ b, DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => w.2 b) w := fun b => by
    fun_prop
  have h := DifferentiableAt.sum (u := Finset.univ) fun b _ => (hs b).smul (hb b)
  convert h using 1
  funext w'
  simp only [Finset.sum_apply, Pi.smul_apply']

theorem differentiableAt_nuU (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H)
    (t : ℂ) (i : Fin 3) {X : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    {w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ)} (hw : (t, projPi hn w.1) ∈ box H) (hX : DifferentiableAt ℂ X w) :
    DifferentiableAt ℂ (fun w => H.nu t (projPi hn w.1) (X w) i) w := by
  have e : (fun w => H.nu t (projPi hn w.1) (X w) i) = fun w =>
      (LinearMap.toContinuousLinearMap (listSum i : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)) (X w) +
        t * -(S3.Fp H t i (projPi hn w.1) (projLL i (X w))) := rfl
  rw [e]
  have hF : DifferentiableAt ℂ (S3.Fp H t i) (projPi hn w.1) :=
    (differentiableOn_Fp hHol hH t i _ hw).differentiableAt ((isOpen_slice t).mem_nhds hw)
  have hF' : DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => S3.Fp H t i (projPi hn w.1)) w :=
    hF.comp w ((projPi hn).differentiableAt.comp w differentiableAt_fst)
  exact ((LinearMap.toContinuousLinearMap _).differentiableAt.comp w hX).add
    ((hF'.clm_apply ((projLL i).differentiableAt.comp w hX)).neg.const_mul t)

theorem differentiableAt_yU (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) (t : ℂ)
    {u : Idx m₁ m₂ m₃ → ℂ} (hu : (t, projPi hn u) ∈ box H) :
    DifferentiableAt ℂ (fun u : Idx m₁ m₂ m₃ → ℂ => H.y t (projPi hn u)) u :=
  (hasFDerivAt_y (differentiableAt_p hH hu)).differentiableAt.comp u (projPi hn).differentiableAt

/-! ### spreading at a fixed `t` -/

set_option maxHeartbeats 4000000 in
/-- **spreading the Gauss fibre property over a convex ball in `v`** (fixed `t`) -/
theorem gaussFibre_spread (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) (i : Fin 3)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) {t : ℂ} (ht : t ≠ 0) {B : Set (Idx m₁ m₂ m₃ → ℂ)} (hBo : IsOpen B)
    (hBc : Convex ℝ B) (hBpt : ∀ u ∈ B, H.Pt t (projPi hn u))
    (hBν : ∀ u ∈ B, ∃ k ∈ H.Kker T t (projPi hn u), H.nu t (projPi hn u) k i ≠ 0)
    {a : Idx m₁ m₂ m₃ → ℂ} (ha : a ∈ B) (hseed : ∀ᶠ u in 𝓝 a, GaussFibreAt T H F i t (projPi hn u)) :
    ∀ u ∈ B, GaussFibreAt T H F i t (projPi hn u) := by
  classical
  set P := projPi hn
  set Φ : (Idx m₁ m₂ m₃ → ℂ) → Prop := fun u => GaussFibreAt T H F i t (P u)
  -- the local dichotomy
  have hloc : ∀ x ∈ B, ∃ r > 0, Metric.ball x r ⊆ B ∧
      ((∃ y ∈ Metric.ball x r, ∀ᶠ u in 𝓝 y, Φ u) → ∀ y ∈ Metric.ball x r, Φ y) := by
    intro x hx
    have hpt₁ := hBpt x hx
    obtain ⟨J, -, hδ₁, hr⟩ := exists_block hn hH hpt₁
    obtain ⟨k₁, hk₁K, hk₁ν⟩ := hBν x hx
    obtain ⟨e₀, he₀⟩ := exists_kv T hn (z := (t, P x)) hpt₁.2.2.1 ht hδ₁ ((mem_Kker_iff H T t (P x) _).1 hk₁K)
    set kU : (Idx m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun u e =>
      kv T hn J (t, P u) (pu H (t, P u)) e
    set cU : (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun u => H.nu t (P u) (kU u e₀) i
    set Θ : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun w =>
      Fev T t F (H.y t (P w.1) + (cU w.1 • kU w.1 w.2 - H.nu t (P w.1) (kU w.1 w.2) i • kU w.1 e₀))
    have hc₁ : cU x ≠ 0 := by
      show H.nu t (P x) (kv T hn J (t, P x) (pu H (t, P x)) e₀) i ≠ 0
      rw [← he₀]; exact hk₁ν
    -- the neighbourhood
    have hLz : Continuous fun u : Idx m₁ m₂ m₃ → ℂ => (t, P u) :=
      continuous_const.prodMk (projPi hn).continuous
    have hbox : ∀ᶠ u in 𝓝 x, (t, P u) ∈ box H :=
      hLz.continuousAt.preimage_mem_nhds ((isOpen_box H).mem_nhds (pt_mem_box H hpt₁))
    have hrk : ∀ᶠ u in 𝓝 x, (T.Lt t (P u + t • eOf (pu H (t, P u)))).rank = J.card ∧
        ((Mt T hn (t, P u) (pu H (t, P u))).submatrix (jv J) (jv J)).det ≠ 0 := by
      have := (hLz.tendsto x).eventually hr
      filter_upwards [this] with u hu
      exact hu ht (projPi_mem hn u)
    have hcU : ContinuousAt cU x := by
      have hk := differentiableAt_kvU (T := T) hn hH J t (w := (x, e₀)) (pt_mem_box H hpt₁)
      have hk' : DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => kU w.1 e₀) (x, e₀) :=
        DifferentiableAt.comp (g := fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => kU w.1 w.2)
          (f := fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => (w.1, e₀)) (x, e₀) hk
          (differentiableAt_fst.prodMk (differentiableAt_const e₀))
      have h := differentiableAt_nuU (T := T) hHol hn hH t i (X := fun w => kU w.1 e₀) (w := (x, e₀))
        (pt_mem_box H hpt₁) hk'
      exact ContinuousAt.comp (f := fun u : Idx m₁ m₂ m₃ → ℂ => (u, e₀)) (x := x) h.continuousAt
        (continuous_id.prodMk continuous_const).continuousAt
    have hcne : ∀ᶠ u in 𝓝 x, cU u ≠ 0 := hcU.eventually_ne hc₁
    obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((show ∀ᶠ u in 𝓝 x, u ∈ B from hBo.mem_nhds hx).and (hbox.and (hrk.and hcne)))
    refine ⟨r, hr0, fun y hy => (hball y hy).1, ?_⟩
    -- facts on the ball
    have hK : ∀ y ∈ Metric.ball x r, ∀ e, kU y e ∈ H.Kker T t (P y) := fun y hy e =>
      (mem_Kker_iff H T t (P y) _).2 (kv_ker T hn (z := (t, P y)) (projPi_mem hn y) ht (hball y hy).2.2.1.1
        (hball y hy).2.2.1.2 e)
    have hfwd : ∀ y ∈ Metric.ball x r, Φ y → ∀ e, Θ (y, e) = 0 := by
      intro y hy hΦ e
      refine hΦ _ (Kker_sub' (Kker_smul' _ (hK y hy e)) (Kker_smul' _ (hK y hy e₀))) ?_
      rw [nu_sub', nu_smul', nu_smul']; ring
    have hbwd : ∀ y ∈ Metric.ball x r, (∀ e, Θ (y, e) = 0) → Φ y := by
      intro y hy hΘ h hh hhi
      have hcy : cU y ≠ 0 := (hball y hy).2.2.2
      obtain ⟨e, rfl⟩ := exists_kv T hn (z := (t, P y)) (projPi_mem hn y) ht (hball y hy).2.2.1.2
        ((mem_Kker_iff H T t (P y) _).1 hh)
      have h1 := hΘ ((cU y)⁻¹ • e)
      have e1 : kU y ((cU y)⁻¹ • e) = (cU y)⁻¹ • kU y e := kv_smul T hn J _ _ _ _
      simp only [Θ, e1, nu_smul'] at h1
      have hhi' : H.nu t (P y) (kU y e) i = 0 := hhi
      rw [hhi', mul_zero, zero_smul, sub_zero, smul_smul, mul_inv_cancel₀ hcy, one_smul] at h1
      exact h1
    -- holomorphy of `Θ` on the ball
    have hΘd : DifferentiableOn ℂ Θ (Metric.ball x r ×ˢ Set.univ) := by
      intro w hw
      have hb : (t, P w.1) ∈ box H := (hball w.1 hw.1).2.1
      have hk : DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => kU w.1 w.2) w :=
        differentiableAt_kvU (T := T) hn hH J t hb
      have hk0 : DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => kU w.1 e₀) w :=
        DifferentiableAt.comp (g := fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => kU w.1 w.2)
          (f := fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => (w.1, e₀)) w
          (differentiableAt_kvU (T := T) hn hH J t (w := (w.1, e₀)) hb)
          (differentiableAt_fst.prodMk (differentiableAt_const e₀))
      have hc : DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => cU w.1) w :=
        differentiableAt_nuU (T := T) hHol hn hH t i hb hk0
      have hν : DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) =>
          H.nu t (P w.1) (kU w.1 w.2) i) w := differentiableAt_nuU (T := T) hHol hn hH t i hb hk
      have hy : DifferentiableAt ℂ (fun w : (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => H.y t (P w.1)) w :=
        (differentiableAt_yU (T := T) hn hH t hb).comp w differentiableAt_fst
      exact ((differentiable_Fev (T := T) t F _).comp w (hy.add ((hc.smul hk).sub (hν.smul hk0)))).differentiableWithinAt
    intro ⟨y₀, hy₀, hev⟩ y hy
    refine hbwd y hy fun e => ?_
    have hopen : IsOpen (Metric.ball x r ×ˢ (Set.univ : Set (Idx m₁ m₂ m₃ → ℂ))) :=
      Metric.isOpen_ball.prod isOpen_univ
    have hev' : Θ =ᶠ[𝓝 (y₀, (0 : Idx m₁ m₂ m₃ → ℂ))] 0 := by
      have h1 : ∀ᶠ w in 𝓝 (y₀, (0 : Idx m₁ m₂ m₃ → ℂ)), w.1 ∈ Metric.ball x r ∧ Φ w.1 :=
        (continuous_fst.tendsto (y₀, (0 : Idx m₁ m₂ m₃ → ℂ))).eventually
          ((show ∀ᶠ u in 𝓝 y₀, u ∈ Metric.ball x r from Metric.isOpen_ball.mem_nhds hy₀).and hev)
      filter_upwards [h1] with w hw
      exact hfwd w.1 hw.1 hw.2 w.2
    exact eqOn_zero_of_convex hopen ((convex_ball x r).prod convex_univ) hΘd ⟨hy₀, Set.mem_univ _⟩ hev'
      (y, e) ⟨hy, Set.mem_univ _⟩
  -- connectedness
  choose! rr hrr hrrB hrrD using hloc
  set A := {u | ∀ᶠ u' in 𝓝 u, Φ u'}
  have hAo : IsOpen A := isOpen_setOfPred_eventually_nhds
  set V := ⋃ x ∈ {x ∈ B | ¬ ∃ y ∈ Metric.ball x (rr x), ∀ᶠ u in 𝓝 y, Φ u}, Metric.ball x (rr x)
  have hVo : IsOpen V := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hcover : B ⊆ A ∪ V := by
    intro x hx
    by_cases h : ∃ y ∈ Metric.ball x (rr x), ∀ᶠ u in 𝓝 y, Φ u
    · left
      have hall := hrrD x hx h
      show ∀ᶠ u' in 𝓝 x, Φ u'
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrr x hx))] with u hu
      exact hall u hu
    · right
      exact Set.mem_biUnion (x := x) ⟨hx, h⟩ (Metric.mem_ball_self (hrr x hx))
  intro u hu
  by_contra hΦu
  have huV : u ∈ V := by
    rcases hcover hu with h | h
    · exact absurd h.self_of_nhds hΦu
    · exact h
  obtain ⟨y, hyB, hyA, hyV⟩ := hBc.isPreconnected A V hAo hVo hcover ⟨a, ha, hseed⟩ ⟨u, hu, huV⟩
  simp only [V, Set.mem_iUnion] at hyV
  obtain ⟨x', ⟨hx'B, hx'⟩, hyx'⟩ := hyV
  exact hx' ⟨y, hyx', hyA⟩

/-! ### the input (B4) on generic sub-charts -/

set_option maxHeartbeats 2000000 in
/-- **(B4) `GaussFibreAt` on generic sub-charts**, for a polynomial in `z` and list `i` vanishing on the graph -/
theorem onGenSub_gaussFibre (hU : UnitaryRankBound) (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃)
    (hb4 : bDs MM.T = bEs MM.T) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G) (hsep : Sep G) (i : Fin 3) {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hF : OnlyList i F) (hvan : ∀ t v, G.Pt t v → Fev MM.T t F (G.y t v) = 0) :
    OnGenSub G (GaussFibreAt MM.T G F i) := by
  classical
  have hHol : HolFDeriv := AlgBranch.holFDeriv
  have hGauss : GaussLinearFibre := AlgBranch.gaussLinearFibre
  have hn := nonempty3_of_MM MM
  obtain ⟨c, hc, hpk⟩ := generic_package_T hHol hU hstrip MM hb4
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, hpkx⟩ := hpk Rsp G hG hsep x hx hxρ
  refine ⟨δ, hδ, fun t v hsp => ?_⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  have hsubPt : ∀ t v, (G.sub v₁ δ).Pt t v → G.Pt t v := fun t v h => (hpkx t v h).1
  have ht : t ≠ 0 := norm_pos_iff.1 hsp.1
  obtain ⟨v₀, hpt₀, δG, hδG, hGF⟩ := gauss_seed hHol hGauss hn hG i hv₁ hδ hsubPt hsp.1 hsp.2.1
  set P := projPi hn
  set B : Set (Idx m₁ m₂ m₃ → ℂ) := {u | ‖P u - v₁‖ < δ}
  have hBo : IsOpen B := isOpen_lt (((projPi hn).continuous.sub continuous_const).norm) continuous_const
  have hBc : Convex ℝ B := by
    have : B = (fun u => P u) ⁻¹' Metric.ball v₁ δ := by
      ext u; simp [B, Metric.mem_ball, dist_eq_norm]
    rw [this]
    exact (convex_ball v₁ δ).linear_preimage ((P : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)).restrictScalars ℝ)
  have hBs : ∀ u ∈ B, (G.sub v₁ δ).Pt t (P u) := fun u hu => ⟨hsp.1, hsp.2.1, projPi_mem hn u, hu⟩
  have hBν : ∀ u ∈ B, ∃ k ∈ G.Kker MM.T t (P u), G.nu t (P u) k i ≠ 0 := by
    intro u hu
    obtain ⟨-, Q, -, vs, hvs, hνvs, -⟩ := hpkx t (P u) (hBs u hu)
    exact ⟨vs i, hvs i, by rw [hνvs i]; simp⟩
  have hPv₀ : P v₀ = v₀ := projPi_of_mem hn hpt₀.2.2.1
  have hv₀B : v₀ ∈ B := by show ‖P v₀ - v₁‖ < δ; rw [hPv₀]; exact hpt₀.2.2.2
  have hseed : ∀ᶠ u in 𝓝 v₀, GaussFibreAt MM.T G F i t (P u) := by
    have hcP : Tendsto (fun u => ‖P u - v₀‖) (𝓝 v₀) (𝓝 0) := by
      have hc : Continuous fun u : Idx m₁ m₂ m₃ → ℂ => ‖P u - v₀‖ :=
        ((projPi hn).continuous.sub continuous_const).norm
      simpa [hPv₀] using hc.tendsto v₀
    filter_upwards [hcP.eventually (gt_mem_nhds hδG), hBo.mem_nhds hv₀B] with u hu huB
    obtain ⟨hPt, Q, H2, vs, hvs, hνvs, h1⟩ := hpkx t (P u) (hBs u huB)
    exact gaussFibre_of_linear hHol hn hG hsep i hF hvan hPt Q H2 hvs hνvs h1 hδG (hGF (P u) hu)
  have key := gaussFibre_spread hHol hn hG i F ht hBo hBc (fun u hu => hsubPt _ _ (hBs u hu)) hBν hv₀B hseed
  have hvB : v ∈ B := by show ‖P v - v₁‖ < δ; rw [projPi_of_mem hn hsp.2.2.1]; exact hsp.2.2.2
  have := key v hvB
  rwa [projPi_of_mem hn hsp.2.2.1] at this

/-- a projected equation vanishes on the graph -/
theorem fev_graph_of_projEq {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {l : Fin 3}
    {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : IsProjEq (G.graphPoints T) l f) :
    ∀ t v, G.Pt t v → Fev T t f (G.y t v) = 0 := fun t v hpt =>
  ((hf.2 f hf.1).2 dvd_rfl) _ ⟨t, v, hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2, rfl⟩

/-- **(B4) for the projected equations of the §3 datum** -/
theorem onGenSub_gaussFibre_S3 (hU : UnitaryRankBound) (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃)
    (hb4 : bDs MM.T = bEs MM.T) (S3d : S3Data MM.T) (hsep : S3.G16.ChartSep S3d.G) (i : Fin 3) :
    OnGenSub S3d.G (GaussFibreAt MM.T S3d.G (S3d.f i) i) :=
  onGenSub_gaussFibre hU hstrip MM hb4 S3d.Rsp S3d.G S3d.hG hsep i (S3d.hf i).1.1
    (fev_graph_of_projEq (S3d.hf i).1)

open Sep in
/-- **(Y1) of `GraphPointAt` at the §3 chart, for every `g ∈ K_{s₀}` with `ν_i(g) ≠ 0` and every root**:
`graphY1_cover_of_gauss` with its input (B4) discharged (claim (4) `bDs = bEs` in its place) -/
theorem graphY1_cover_S3 (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (hb4 : bDs MM.T = bEs MM.T) (S3d : S3Data MM.T)
    (hsep : S3.G16.ChartSep S3d.G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3)
    {g : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} (hg : g ∈ jointSpace (Kbar m₁ m₂ m₃) MM.T (ED.lam s₀))
    (hne : nvec N.ν g i ≠ 0)
    {w : Kbar m₁ m₂ m₃} {d : ℕ} (hw : w ^ d = polyBar (X none)) :
    MvPolynomial.aeval (ptY w i (graphVec MM.T N.ν i g)) (coverSubst d (S3d.f i)) = 0 :=
  graphY1_cover_of_gauss hU hstrip MM S3d S3d.G S3d.hG hsep hR2 hGP hs₀ N i (S3d.f i) (S3d.hf i).1.1
    (onGenSub_gaussFibre_S3 hU hstrip MM hb4 S3d hsep i) hg hne hw

end S45

end Circle
