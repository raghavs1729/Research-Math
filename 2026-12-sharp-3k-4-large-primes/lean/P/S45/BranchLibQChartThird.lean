import P.S45.BranchLibQBase
import P.S45.BranchLibQChartFirst

/-!
# Third derivatives of the chart function (for B3.7 (3), second identity)

* `differentiableAt_clm_of`: a family of operators on `ℂ^Idx` is differentiable once its columns are;
* `differentiableAt_fderiv2`: `v' ↦ D²p_i(t, v')` is differentiable on the slice (`HolFDeriv` twice);
* `D3 G t v i = fderiv (v' ↦ d²G_i(v')) v`, totally symmetric (`D3_symm13`), and seeing only list `i` in its first
  argument on `E` (`D3_sep`).
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

/-- the coordinate vector of index `b` -/
def ev (b : Idx m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℂ := fun j => if b = j then 1 else 0

theorem clm_eq_sum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (L : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] Y)
    (q : Idx m₁ m₂ m₃ → ℂ) : L q = ∑ b, q b • L (ev b) :=
  LinearMap.pi_apply_eq_sum_univ (L : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] Y) q

theorem differentiableAt_clm_of {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {Φ : X → (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] Y} {x₀ : X}
    (h : ∀ b, DifferentiableAt ℂ (fun x => Φ x (ev b)) x₀) : DifferentiableAt ℂ Φ x₀ := by
  have e : Φ = fun x => ∑ b, (ContinuousLinearMap.proj b : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ).smulRight (Φ x (ev b)) := by
    funext x
    refine ContinuousLinearMap.ext fun q => ?_
    rw [clm_eq_sum (Φ x) q]
    simp
  rw [e]
  refine DifferentiableAt.fun_sum fun b _ => ?_
  exact (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (Idx m₁ m₂ m₃ → ℂ) Y
    (ContinuousLinearMap.proj b)).differentiableAt.comp x₀ (h b)


theorem fderiv_clm_apply_const {X Y E' : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Φ : X → E' →L[ℂ] Y} {y : X}
    (hΦ : DifferentiableAt ℂ Φ y) (c : E') (a : X) : fderiv ℂ (fun x => Φ x c) y a = fderiv ℂ Φ y a c := by
  rw [(hΦ.hasFDerivAt.clm_apply (hasFDerivAt_const c y)).fderiv]
  simp

theorem hasDerivAt_line_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : (Idx m₁ m₂ m₃ → ℂ) → Y}
    {y : Idx m₁ m₂ m₃ → ℂ} (hf : DifferentiableAt ℂ f y) (q : Idx m₁ m₂ m₃ → ℂ) :
    HasDerivAt (fun s : ℂ => f (y + s • q)) (fderiv ℂ f y q) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_line y q) (by rw [zero_smul, add_zero])

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

/-- `D p_i`, as a function of the base point -/
def Fp (G : FocalChart m₁ m₂ m₃) (t : ℂ) (i : Fin 3) : (Idx m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ :=
  fun v' => fderiv ℂ (fun u => G.p t u i) v'

theorem differentiableOn_Fp (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) (t : ℂ) (i : Fin 3) :
    DifferentiableOn ℂ (Fp G t i) (slice G t) :=
  differentiableOn_fderiv hHol (isOpen_slice t) (differentiableOn_pi_slice hG t i)

theorem differentiableAt_Fp (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {t : ℂ} {y : Idx m₁ m₂ m₃ → ℂ}
    (hy : y ∈ slice G t) (i : Fin 3) : DifferentiableAt ℂ (Fp G t i) y :=
  (differentiableOn_Fp hHol hG t i y hy).differentiableAt ((isOpen_slice t).mem_nhds hy)

theorem d2G_eq (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) (a b : Idx m₁ m₂ m₃ → ℂ) :
    G.d2G t y i a b = -(fderiv ℂ (Fp G t i) y a b) := rfl

/-- `v' ↦ D²p_i(v')` is differentiable on the slice -/
theorem differentiableAt_fderiv_Fp (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {t : ℂ}
    {y : Idx m₁ m₂ m₃ → ℂ} (hy : y ∈ slice G t) (i : Fin 3) :
    DifferentiableAt ℂ (fun v' => fderiv ℂ (Fp G t i) v') y := by
  refine differentiableAt_clm_of fun b => differentiableAt_clm_of fun c => ?_
  set ψ := fun u => Fp G t i u (ev c)
  have hψ : DifferentiableOn ℂ ψ (slice G t) := fun u hu =>
    ((differentiableAt_Fp hHol hG hu i).clm_apply (differentiableAt_const _)).differentiableWithinAt
  have hψ' := differentiableOn_fderiv hHol (isOpen_slice t) hψ
  have h1 : DifferentiableAt ℂ (fun x => fderiv ℂ ψ x (ev b)) y :=
    ((hψ' y hy).differentiableAt ((isOpen_slice t).mem_nhds hy)).clm_apply (differentiableAt_const _)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_slice t).mem_nhds hy] with x hx
  exact (fderiv_clm_apply_const (differentiableAt_Fp hHol hG hx i) (ev c) (ev b)).symm

theorem differentiableAt_d2G (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {t : ℂ}
    {y : Idx m₁ m₂ m₃ → ℂ} (hy : y ∈ slice G t) (i : Fin 3) :
    DifferentiableAt ℂ (fun v' => G.d2G t v' i) y :=
  (differentiableAt_fderiv_Fp hHol hG hy i).neg

/-- symmetry of `d²G` -/
theorem d2G_symm (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {t : ℂ} {y : Idx m₁ m₂ m₃ → ℂ}
    (hy : y ∈ slice G t) (i : Fin 3) (a b : Idx m₁ m₂ m₃ → ℂ) : G.d2G t y i a b = G.d2G t y i b a := by
  rw [d2G_eq, d2G_eq]
  have hf : ∀ᶠ z in 𝓝 y, HasFDerivAt (fun u => G.p t u i) (Fp G t i z) z := by
    filter_upwards [(isOpen_slice t).mem_nhds hy] with z hz
    exact ((differentiableOn_pi_slice hG t i z hz).differentiableAt ((isOpen_slice t).mem_nhds hz)).hasFDerivAt
  rw [second_derivative_symmetric_of_eventually hf (differentiableAt_Fp hHol hG hy i).hasFDerivAt a b]

/-- the third derivative -/
def D3 (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) :
    (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ :=
  fderiv ℂ (fun v' => G.d2G t v' i) v

theorem D3_apply (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {t : ℂ} {y : Idx m₁ m₂ m₃ → ℂ}
    (hy : y ∈ slice G t) (i : Fin 3) (a b c : Idx m₁ m₂ m₃ → ℂ) :
    fderiv ℂ (fun v' => G.d2G t v' i b c) y a = D3 G t y i a b c := by
  have hD := differentiableAt_d2G hHol hG hy i
  rw [fderiv_clm_apply_const (hD.clm_apply (differentiableAt_const b)) c a, fderiv_clm_apply_const hD b a]
  rfl

theorem D3_symm23 (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {t : ℂ} {y : Idx m₁ m₂ m₃ → ℂ}
    (hy : y ∈ slice G t) (i : Fin 3) (a b c : Idx m₁ m₂ m₃ → ℂ) : D3 G t y i a b c = D3 G t y i a c b := by
  rw [← D3_apply hHol hG hy, ← D3_apply hHol hG hy]
  have : (fun v' => G.d2G t v' i b c) =ᶠ[𝓝 y] fun v' => G.d2G t v' i c b := by
    filter_upwards [(isOpen_slice t).mem_nhds hy] with z hz
    exact d2G_symm hHol hG hz i b c
  rw [this.fderiv_eq]

theorem D3_symm12 (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {t : ℂ} {y : Idx m₁ m₂ m₃ → ℂ}
    (hy : y ∈ slice G t) (i : Fin 3) (a b c : Idx m₁ m₂ m₃ → ℂ) : D3 G t y i a b c = D3 G t y i b a c := by
  set φ := fun u => -(Fp G t i u c)
  have hφ : DifferentiableOn ℂ φ (slice G t) := fun u hu =>
    ((differentiableAt_Fp hHol hG hu i).clm_apply (differentiableAt_const _)).neg.differentiableWithinAt
  have hφ' := differentiableOn_fderiv hHol (isOpen_slice t) hφ
  have hφ'y : DifferentiableAt ℂ (fderiv ℂ φ) y := (hφ' y hy).differentiableAt ((isOpen_slice t).mem_nhds hy)
  have hf : ∀ᶠ z in 𝓝 y, HasFDerivAt φ (fderiv ℂ φ z) z := by
    filter_upwards [(isOpen_slice t).mem_nhds hy] with z hz
    exact (hφ z hz).differentiableAt ((isOpen_slice t).mem_nhds hz) |>.hasFDerivAt
  have hs := second_derivative_symmetric_of_eventually hf hφ'y.hasFDerivAt a b
  have key : ∀ a b, fderiv ℂ (fderiv ℂ φ) y a b = D3 G t y i a b c := by
    intro a b
    rw [← fderiv_clm_apply_const hφ'y b a, ← D3_apply hHol hG hy]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_slice t).mem_nhds hy] with z hz
    have hz' := differentiableAt_Fp hHol hG hz i
    show fderiv ℂ (fun u => -(Fp G t i u c)) z b = _
    have h : HasFDerivAt (fun u => -(Fp G t i u c)) (-(fderiv ℂ (fun x => Fp G t i x c) z)) z :=
      (hz'.clm_apply (differentiableAt_const c)).hasFDerivAt.neg
    rw [h.fderiv]
    show -(fderiv ℂ (fun x => Fp G t i x c) z b) = _
    rw [fderiv_clm_apply_const hz' c b]
    rfl
  rw [← key, ← key, hs]

theorem D3_symm13 (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {t : ℂ} {y : Idx m₁ m₂ m₃ → ℂ}
    (hy : y ∈ slice G t) (i : Fin 3) (a b c : Idx m₁ m₂ m₃ → ℂ) : D3 G t y i a b c = D3 G t y i c b a := by
  rw [D3_symm23 hHol hG hy, D3_symm12 hHol hG hy, D3_symm23 hHol hG hy]

/-- `d²G_i(y)(q, r)` sees only list `i` of the base point, along `E` -/
theorem d2G_base_sep (hG : IsFocalChart T Rsp G) (hsep : Sep G) {t : ℂ} {y y' : Idx m₁ m₂ m₃ → ℂ}
    (hy : y ∈ slice G t) (hy' : y' ∈ slice G t) (hyE : y ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hy'E : y' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {i : Fin 3} (hag : ∀ a, listOf a = i → y a = y' a)
    (hHol : HolFDeriv) {q r : Idx m₁ m₂ m₃ → ℂ} (hq : q ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hr : r ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) : G.d2G t y i q r = G.d2G t y' i q r := by
  rw [d2G_eq, d2G_eq, ← fderiv_clm_apply_const (differentiableAt_Fp hHol hG hy i),
    ← fderiv_clm_apply_const (differentiableAt_Fp hHol hG hy' i)]
  have hd : ∀ u ∈ slice G t, HasDerivAt (fun s : ℂ => Fp G t i (u + s • q) r) (fderiv ℂ (fun x => Fp G t i x r) u q) 0 :=
    fun u hu => hasDerivAt_line_comp ((differentiableAt_Fp hHol hG hu i).clm_apply (differentiableAt_const r)) q
  have hcont : ∀ u ∈ slice G t, ∀ᶠ s in 𝓝 (0 : ℂ), u + s • q ∈ slice G t := fun u hu => by
    have hc : Continuous fun s : ℂ => u + s • q := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : u + (0 : ℂ) • q ∈ slice G t := by rw [zero_smul, add_zero]; exact hu
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_slice t).mem_nhds h0)
  have heq : (fun s : ℂ => Fp G t i (y + s • q) r) =ᶠ[𝓝 0] fun s => Fp G t i (y' + s • q) r := by
    filter_upwards [hcont y hy, hcont y' hy'] with s h1 h2
    exact fderiv_p_sep hG hsep h1 h2 (Submodule.add_mem _ hyE (Submodule.smul_mem _ s hq))
      (Submodule.add_mem _ hy'E (Submodule.smul_mem _ s hq)) (fun a ha => by simp [hag a ha]) hr
  rw [(hd y hy).unique ((hd y' hy').congr_of_eventuallyEq heq)]

/-- `D3` sees only list `i` in its first argument, along `E` -/
theorem D3_sep (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) (hsep : Sep G) {t : ℂ} {y : Idx m₁ m₂ m₃ → ℂ}
    (hy : y ∈ slice G t) (hyE : y ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (i : Fin 3)
    {w q r : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hq : q ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hr : r ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    D3 G t y i w q r = D3 G t y i (restr i w) q r := by
  set u := w - restr i w
  have huE : u ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := Submodule.sub_mem _ hw (restr_mem hw i)
  have hu0 : ∀ a, listOf a = i → u a = 0 := fun a ha => by simp [u, restr, ha]
  have hd : HasDerivAt (fun s : ℂ => G.d2G t (y + s • u) i q r) (D3 G t y i u q r) 0 := by
    rw [← D3_apply hHol hG hy]
    exact hasDerivAt_line_comp (((differentiableAt_d2G hHol hG hy i).clm_apply (differentiableAt_const q)).clm_apply
      (differentiableAt_const r)) u
  have hc : ∀ᶠ s in 𝓝 (0 : ℂ), y + s • u ∈ slice G t := by
    have hc : Continuous fun s : ℂ => y + s • u := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : y + (0 : ℂ) • u ∈ slice G t := by rw [zero_smul, add_zero]; exact hy
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_slice t).mem_nhds h0)
  have hconst : (fun s : ℂ => G.d2G t (y + s • u) i q r) =ᶠ[𝓝 0] fun _ => G.d2G t y i q r := by
    filter_upwards [hc] with s hs
    exact d2G_base_sep hG hsep hs hy (Submodule.add_mem _ hyE (Submodule.smul_mem _ s huE)) hyE
      (fun a ha => by simp [hu0 a ha]) hHol hq hr
  have h0 := hd.unique ((hasDerivAt_const (0 : ℂ) (G.d2G t y i q r)).congr_of_eventuallyEq hconst)
  have e : w = restr i w + u := by simp [u]
  calc D3 G t y i w q r = D3 G t y i (restr i w + u) q r := by rw [← e]
    _ = D3 G t y i (restr i w) q r + D3 G t y i u q r := by rw [map_add]; rfl
    _ = _ := by rw [h0, add_zero]

end S3Q
