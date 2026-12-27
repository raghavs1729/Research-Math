import P.S45.AlgBranchHol
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# S45/AlgBranchGauss — linear fibres of the Gauss map with a holomorphic parameter (library)

`AlgBranch.gaussLinearFibre`: the library fact `S3.GaussLinearFibre` (
`P/S3/TanCalc.lean`), statement unfolded word for word: if the Hessian in `q` of a holomorphic family `g(s, q)` has
constant rank `r` on an open `W`, then near each point of `W` the derivative `d_q g(s, ·)` is constant along small
vectors of the Hessian kernel, with a uniform radius.

Proof. `H(q)` the Hessian of `f = g(s, ·)` as a map `E → E*`.
* `exists_PQ`, `gen_inverse`: with fixed `P : ℂ^r → E`, `Q : E* → ℂ^r`, `Q H(w₀) P = 1`, the map
  `A = P (Q H P)⁻¹ Q` satisfies `H A H = H` near `w₀` (constant rank), so `N = 1 - A H` is a holomorphic family of maps
  with image in `ker H` that is the identity on `ker H`.
* `third_zero`: differentiating `H N = 0` and using the symmetry of `H`: `f'''(μ, k', k) = 0` for `k, k' ∈ ker H(q)`.
* `third_eq`: hence `f'''(l, l, ·) = f'''(e, N l + l, ·)` with `e = A (H l)`: a linear equation for `φ = H l`.
* `fibre_const`: along `q + τ l` this gives `‖φ'‖ ≤ K ‖φ‖`, `φ(0) = 0`, so `φ = 0` (Grönwall), and `f'` is constant.
Reference: P. Griffiths, J. Harris, *Algebraic geometry and local differential geometry*, Ann. Sci. ÉNS 12 (1979), §2.
-/

open Metric Topology Filter

noncomputable section

namespace Circle

namespace S45

namespace AlgBranch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- symmetry of the second derivative of a holomorphic map -/
theorem symm2 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G] {f : E → G}
    {O : Set E} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) {q : E} (hq : q ∈ O) (u v : E) :
    fderiv ℂ (fderiv ℂ f) q u v = fderiv ℂ (fderiv ℂ f) q v u := by
  have h1 : ∀ᶠ y in 𝓝 q, HasFDerivAt f (fderiv ℂ f y) y := by
    filter_upwards [hO.mem_nhds hq] with y hy using (hf.differentiableAt (hO.mem_nhds hy)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually h1
    ((differentiableOn_fderiv hO hf).differentiableAt (hO.mem_nhds hq)).hasFDerivAt u v

/-- symmetry of the third derivative in the last two arguments -/
theorem symm3 {f : E → ℂ} {O : Set E} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) {q : E} (hq : q ∈ O)
    (u v w : E) : fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q u v w = fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q u w v := by
  have h2 := ((differentiableOn_fderiv hO (differentiableOn_fderiv hO hf)).differentiableAt
    (hO.mem_nhds hq)).hasFDerivAt
  have h3 : ∀ a b : E, HasFDerivAt (fun y => fderiv ℂ (fderiv ℂ f) y a b)
      (((fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q).flip a).flip b) q := fun a b => by
    have h4 := (h2.clm_apply (hasFDerivAt_const a q)).clm_apply (hasFDerivAt_const b q)
    refine h4.congr_fderiv ?_
    ext x
    simp
  have h5 : (fun y => fderiv ℂ (fderiv ℂ f) y v w) =ᶠ[𝓝 q] fun y => fderiv ℂ (fderiv ℂ f) y w v := by
    filter_upwards [hO.mem_nhds hq] with y hy using symm2 hO hf hy v w
  have h6 := (h3 v w).unique ((h3 w v).congr_of_eventuallyEq h5)
  simpa using congrArg (fun L => L u) h6

/-- frames `P`, `Q` with `Q H P = 1` for a map `H` of rank `r` -/
theorem exists_PQ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (H : E →L[ℂ] F)
    {r : ℕ} (hr : Module.finrank ℂ (LinearMap.range (H : E →ₗ[ℂ] F)) = r) :
    ∃ (P : (Fin r → ℂ) →L[ℂ] E) (Q : F →L[ℂ] (Fin r → ℂ)), Q ∘L H ∘L P = 1 := by
  let R := LinearMap.range (H : E →ₗ[ℂ] F)
  let φ : R ≃ₗ[ℂ] (Fin r → ℂ) := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; exact hr)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (H : E →ₗ[ℂ] F).rangeRestrict
    (LinearMap.range_rangeRestrict _)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective R.subtype R.ker_subtype
  refine ⟨LinearMap.toContinuousLinearMap (s ∘ₗ φ.symm.toLinearMap),
    LinearMap.toContinuousLinearMap (φ.toLinearMap ∘ₗ p), ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : H (s (φ.symm x)) = R.subtype (φ.symm x) :=
    congrArg Subtype.val (LinearMap.congr_fun hs (φ.symm x))
  have h2 : p (R.subtype (φ.symm x)) = φ.symm x := LinearMap.congr_fun hp (φ.symm x)
  change φ (p (H (s (φ.symm x)))) = x
  rw [h1, h2, LinearEquiv.apply_symm_apply]

/-- the generalized inverse `P (Q H P)⁻¹ Q` of a map `H` of rank `r` -/
theorem gen_inverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (H : E →L[ℂ] F)
    {r : ℕ} (hr : Module.finrank ℂ (LinearMap.range (H : E →ₗ[ℂ] F)) = r) (P : (Fin r → ℂ) →L[ℂ] E)
    (Q : F →L[ℂ] (Fin r → ℂ)) (hu : IsUnit (Q ∘L H ∘L P)) (x : E) :
    H (P (Ring.inverse (Q ∘L H ∘L P) (Q (H x)))) = H x := by
  have hinv : ∀ y, Ring.inverse (Q ∘L H ∘L P) (Q (H (P y))) = y := fun y =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) y
  have hinj : Function.Injective ((H : E →ₗ[ℂ] F) ∘ₗ (P : (Fin r → ℂ) →ₗ[ℂ] E)) := fun a b hab => by
    rw [← hinv a, ← hinv b]
    exact congrArg (fun z => Ring.inverse (Q ∘L H ∘L P) (Q z)) hab
  have hle : LinearMap.range ((H : E →ₗ[ℂ] F) ∘ₗ (P : (Fin r → ℂ) →ₗ[ℂ] E)) ≤ LinearMap.range (H : E →ₗ[ℂ] F) :=
    LinearMap.range_comp_le_range _ _
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun, hr])
  have hx : H x ∈ LinearMap.range ((H : E →ₗ[ℂ] F) ∘ₗ (P : (Fin r → ℂ) →ₗ[ℂ] E)) := by
    rw [heq]; exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  have hy' : H (P y) = H x := hy
  rw [← hy', hinv]

/-- the family `A(w) = P (Q f''(w) P)⁻¹ Q` -/
def Afam (f : E → ℂ) {r : ℕ} (P : (Fin r → ℂ) →L[ℂ] E) (Q : (E →L[ℂ] ℂ) →L[ℂ] (Fin r → ℂ)) (w : E) :
    (E →L[ℂ] ℂ) →L[ℂ] E :=
  P ∘L Ring.inverse (Q ∘L fderiv ℂ (fderiv ℂ f) w ∘L P) ∘L Q

/-- `A(w)` is holomorphic -/
theorem differentiableAt_Afam {f : E → ℂ} {O : Set E} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) {r : ℕ}
    (P : (Fin r → ℂ) →L[ℂ] E) (Q : (E →L[ℂ] ℂ) →L[ℂ] (Fin r → ℂ)) {q : E} (hq : q ∈ O)
    (hu : IsUnit (Q ∘L fderiv ℂ (fderiv ℂ f) q ∘L P)) : DifferentiableAt ℂ (Afam f P Q) q := by
  have h2 := (differentiableOn_fderiv hO (differentiableOn_fderiv hO hf)).differentiableAt (hO.mem_nhds hq)
  have h3 : DifferentiableAt ℂ (fun w => Q ∘L fderiv ℂ (fderiv ℂ f) w ∘L P) q :=
    (differentiableAt_const Q).clm_comp (h2.clm_comp (differentiableAt_const P))
  have h4 : DifferentiableAt ℂ (fun w => Ring.inverse (Q ∘L fderiv ℂ (fderiv ℂ f) w ∘L P)) q :=
    h3.inverse hu
  exact (differentiableAt_const P).clm_comp (h4.clm_comp (differentiableAt_const Q))

/-- the third derivative vanishes when two arguments are in the Hessian kernel -/
theorem third_zero {f : E → ℂ} {O : Set E} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) {r : ℕ}
    (P : (Fin r → ℂ) →L[ℂ] E) (Q : (E →L[ℂ] ℂ) →L[ℂ] (Fin r → ℂ))
    (hu : ∀ w ∈ O, IsUnit (Q ∘L fderiv ℂ (fderiv ℂ f) w ∘L P))
    (hr : ∀ w ∈ O, Module.finrank ℂ (LinearMap.range (fderiv ℂ (fderiv ℂ f) w : E →ₗ[ℂ] (E →L[ℂ] ℂ))) = r)
    {q : E} (hq : q ∈ O) {k k' : E} (hk : fderiv ℂ (fderiv ℂ f) q k = 0) (hk' : fderiv ℂ (fderiv ℂ f) q k' = 0)
    (μ : E) : fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q μ k' k = 0 := by
  have h2 := (differentiableOn_fderiv hO (differentiableOn_fderiv hO hf)).differentiableAt (hO.mem_nhds hq)
  have hA := differentiableAt_Afam hO hf P Q hq (hu q hq)
  let n : E → E := fun w => k' - Afam f P Q w (fderiv ℂ (fderiv ℂ f) w k')
  have hn : DifferentiableAt ℂ n q :=
    (differentiableAt_const k').sub (hA.clm_apply (h2.clm_apply (differentiableAt_const k')))
  have hnq : n q = k' := by simp [n, hk']
  have h0 : (fun w => fderiv ℂ (fderiv ℂ f) w (n w)) =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [hO.mem_nhds hq] with w hw
    simp only [n, map_sub, sub_eq_zero]
    exact (gen_inverse _ (hr w hw) P Q (hu w hw) k').symm
  have h3 := h2.hasFDerivAt.clm_apply hn.hasFDerivAt
  have h4 := h3.unique ((hasFDerivAt_const (0 : E →L[ℂ] ℂ) q).congr_of_eventuallyEq h0)
  have h5 : fderiv ℂ (fderiv ℂ f) q (fderiv ℂ n q μ) k + fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q μ (n q) k = 0 :=
    congrArg (fun L : E →L[ℂ] (E →L[ℂ] ℂ) => L μ k) h4
  have h6 : fderiv ℂ (fderiv ℂ f) q k (fderiv ℂ n q μ) = 0 := by rw [hk]; rfl
  rw [symm2 hO hf hq _ k, h6, zero_add, hnq] at h5
  exact h5

/-- the linear equation for `f''(q) l` along the direction `l` -/
theorem third_eq {f : E → ℂ} {O : Set E} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) {r : ℕ}
    (P : (Fin r → ℂ) →L[ℂ] E) (Q : (E →L[ℂ] ℂ) →L[ℂ] (Fin r → ℂ))
    (hu : ∀ w ∈ O, IsUnit (Q ∘L fderiv ℂ (fderiv ℂ f) w ∘L P))
    (hr : ∀ w ∈ O, Module.finrank ℂ (LinearMap.range (fderiv ℂ (fderiv ℂ f) w : E →ₗ[ℂ] (E →L[ℂ] ℂ))) = r)
    {q : E} (hq : q ∈ O) (l : E) :
    fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q l l = fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q
      (Afam f P Q q (fderiv ℂ (fderiv ℂ f) q l)) (l - Afam f P Q q (fderiv ℂ (fderiv ℂ f) q l) + l) := by
  set e := Afam f P Q q (fderiv ℂ (fderiv ℂ f) q l) with he
  have hk : fderiv ℂ (fderiv ℂ f) q (l - e) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (gen_inverse _ (hr q hq) P Q (hu q hq) l).symm
  have s12 : ∀ a b : E, fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q a b = fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q b a :=
    fun a b => symm2 hO (differentiableOn_fderiv hO hf) hq a b
  have s23 := symm3 hO hf hq
  refine ContinuousLinearMap.ext fun μ => ?_
  have hz := third_zero hO hf P Q hu hr hq hk hk μ
  -- `f'''(k, k, μ) = 0`, `k = l - e`
  have hz' : fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q (l - e) (l - e) μ = 0 := by
    rw [s23, s12]; exact hz
  have h1 : fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q e l μ = fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q l e μ := by rw [s12 e l]
  generalize fderiv ℂ (fderiv ℂ (fderiv ℂ f)) q = T at hz' h1 ⊢
  have h2 : T (l - e) (l - e) μ = T l l μ - T e l μ - (T l e μ - T e e μ) := by
    rw [map_sub, map_sub]; rfl
  have h3 : T e (l - e + l) μ = T e l μ - T e e μ + T e l μ := by
    rw [map_add, map_sub]; rfl
  rw [h2] at hz'
  rw [h3]
  linear_combination hz' - h1

omit [FiniteDimensional ℂ E] in
/-- the norm estimate for the equation of `third_eq` -/
theorem norm_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] E →L[ℂ] F)
    (A : F →L[ℂ] E) (y : F) (l : E) (h : T l l = T (A y) (l - A y + l)) :
    ‖T l l‖ ≤ ‖T‖ * ‖A‖ * ‖l - A y + l‖ * ‖y‖ := by
  rw [h]
  have h1 := T.le_opNorm₂ (A y) (l - A y + l)
  have h2 := A.le_opNorm y
  calc _ ≤ ‖T‖ * ‖A y‖ * ‖l - A y + l‖ := h1
    _ ≤ ‖T‖ * (‖A‖ * ‖y‖) * ‖l - A y + l‖ := by gcongr
    _ = _ := by ring

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- `ContinuousOn.norm` with the space named (instance search is slow on nested spaces of maps) -/
theorem norm_cont {X : Type*} [NormedAddCommGroup X] {T : E → X} {O : Set E} (hT : ContinuousOn T O) :
    ContinuousOn (fun w => ‖T w‖) O := by
  exact hT.norm

omit [FiniteDimensional ℂ E] in
/-- continuity of the bound of `norm_bound` -/
theorem continuousOn_kap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {H : E → E →L[ℂ] F}
    {T : E → E →L[ℂ] E →L[ℂ] F} {A : E → F →L[ℂ] E} {O : Set E} (hT : ContinuousOn T O) (hA : ContinuousOn A O)
    (hH : ContinuousOn H O) {l : E} : ContinuousOn (fun w => ‖T w‖ * ‖A w‖ * ‖l - A w (H w l) + l‖) O := by
  have h1 : ContinuousOn (fun w => H w l) O := hH.clm_apply continuousOn_const
  have h2 : ContinuousOn (fun w => A w (H w l)) O := hA.clm_apply h1
  have h3 : ContinuousOn (fun w => l - A w (H w l) + l) O :=
    (ContinuousOn.sub continuousOn_const h2).add continuousOn_const
  have h4 : ContinuousOn (fun w => ‖T w‖) O := norm_cont (X := E →L[ℂ] E →L[ℂ] F) hT
  have h5 : ContinuousOn (fun w => ‖A w‖) O := norm_cont (X := F →L[ℂ] E) hA
  exact (h4.mul h5).mul h3.norm

omit [FiniteDimensional ℂ E] in
/-- the linear differential equation along the segment, in an abstract target space -/
theorem seg_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {H : E → E →L[ℂ] F}
    {T : E → E →L[ℂ] E →L[ℂ] F} {A : E → F →L[ℂ] E} {O : Set E} (hH : ∀ w ∈ O, HasFDerivAt H (T w) w)
    (hT : ContinuousOn T O) (hA : ContinuousOn A O) {q l : E}
    (heq : ∀ w ∈ O, T w l l = T w (A w (H w l)) (l - A w (H w l) + l))
    (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, q + τ • l ∈ O) (hl : H q l = 0) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, H (q + τ • l) l = 0 := by
  have hp : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => q + τ • l) l τ := fun τ => by
    simpa using ((hasDerivAt_id τ).smul_const l).const_add q
  have hpc : ContinuousOn (fun τ : ℝ => q + τ • l) (Set.Icc 0 1) := fun τ _ =>
    (hp τ).continuousAt.continuousWithinAt
  have hφ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => H (q + τ • l) l) (T (q + τ • l) l l) τ :=
    fun τ hτ => by
      have h1 := (hH _ (hseg τ hτ)).clm_apply (hasFDerivAt_const l (q + τ • l))
      have h2 := (h1.restrictScalars ℝ).comp_hasDerivAt τ (hp τ)
      refine h2.congr_deriv ?_
      simp
  let κ : E → ℝ := fun w => ‖T w‖ * ‖A w‖ * ‖l - A w (H w l) + l‖
  have hHc : ContinuousOn H O := fun w hw => (hH w hw).continuousAt.continuousWithinAt
  have hκ : ContinuousOn κ O := continuousOn_kap hT hA hHc
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn (hκ.comp hpc hseg)).bddAbove
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) (f' := fun τ => T (q + τ • l) l l)
    (fun τ hτ => (hφ τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hφ τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt) (by rw [zero_smul, add_zero, hl])
    (fun τ hτ => ?_)
  have hO' := hseg τ (Set.Ico_subset_Icc_self hτ)
  have h2 : κ (q + τ • l) ≤ K := hK ⟨τ, Set.Ico_subset_Icc_self hτ, rfl⟩
  exact (norm_bound (T _) (A _) (H _ l) l (heq _ hO')).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- **along a segment in the direction of a kernel vector the derivative is constant** -/
theorem fibre_const {f : E → ℂ} {O : Set E} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) {r : ℕ}
    (P : (Fin r → ℂ) →L[ℂ] E) (Q : (E →L[ℂ] ℂ) →L[ℂ] (Fin r → ℂ))
    (hu : ∀ w ∈ O, IsUnit (Q ∘L fderiv ℂ (fderiv ℂ f) w ∘L P))
    (hr : ∀ w ∈ O, Module.finrank ℂ (LinearMap.range (fderiv ℂ (fderiv ℂ f) w : E →ₗ[ℂ] (E →L[ℂ] ℂ))) = r)
    {q l : E} (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, q + τ • l ∈ O) (hl : fderiv ℂ (fderiv ℂ f) q l = 0) :
    fderiv ℂ f (q + l) = fderiv ℂ f q := by
  have d1 := differentiableOn_fderiv hO hf
  have d2 := differentiableOn_fderiv hO d1
  have d3 := differentiableOn_fderiv hO d2
  have hp : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => q + τ • l) l τ := fun τ => by
    simpa using ((hasDerivAt_id τ).smul_const l).const_add q
  have hφ0 := seg_zero (H := fderiv ℂ (fderiv ℂ f)) (T := fderiv ℂ (fderiv ℂ (fderiv ℂ f))) (A := Afam f P Q)
    (fun w hw => (d2.differentiableAt (hO.mem_nhds hw)).hasFDerivAt) d3.continuousOn
    (fun w hw => (differentiableAt_Afam hO hf P Q hw (hu w hw)).continuousAt.continuousWithinAt)
    (fun w hw => third_eq hO hf P Q hu hr hw l) hseg hl
  have hψ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => fderiv ℂ f (q + τ • l)) 0 τ := fun τ hτ => by
    have h1 := (d1.differentiableAt (hO.mem_nhds (hseg τ hτ))).hasFDerivAt
    have h2 := (h1.restrictScalars ℝ).comp_hasDerivAt τ (hp τ)
    exact h2.congr_deriv (hφ0 τ hτ)
  have h1 := constant_of_has_deriv_right_zero (fun τ hτ => (hψ τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hψ τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt) 1 (by simp)
  simpa using h1

/-- the rank of the matrix of a bilinear form is the rank of the map `E → E*` -/
theorem rank_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (H : (ι → ℂ) →L[ℂ] ((ι → ℂ) →L[ℂ] ℂ)) :
    Module.finrank ℂ (LinearMap.range (H : (ι → ℂ) →ₗ[ℂ] ((ι → ℂ) →L[ℂ] ℂ))) =
      (Matrix.of fun α β : ι => H (Pi.single α 1) (Pi.single β 1)).rank := by
  set M := Matrix.of fun α β : ι => H (Pi.single α 1) (Pi.single β 1)
  let Φ : ((ι → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun L β => L (Pi.single β 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : Function.Injective Φ := fun L L' h => by
    exact ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun α => LinearMap.ext_ring (congrFun h α))
  have h1 : Φ ∘ₗ (H : (ι → ℂ) →ₗ[ℂ] ((ι → ℂ) →L[ℂ] ℂ)) = M.transpose.mulVecLin := by
    refine LinearMap.pi_ext' fun α => LinearMap.ext_ring ?_
    funext β
    simp [Φ, M]
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin, ← h1, LinearMap.range_comp]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Φ hΦ _))

omit [FiniteDimensional ℂ E] in
/-- partial derivatives of a holomorphic family are restrictions of the total derivative -/
theorem fderiv_partial {g : ℂ → E → ℂ} {W : Set (ℂ × E)} (hW : IsOpen W)
    (hg : DifferentiableOn ℂ (fun w : ℂ × E => g w.1 w.2) W) {s : ℂ} {q : E} (h : (s, q) ∈ W) :
    fderiv ℂ (g s) q = fderiv ℂ (fun w : ℂ × E => g w.1 w.2) (s, q) ∘L ContinuousLinearMap.inr ℂ ℂ E :=
  ((hg.differentiableAt (hW.mem_nhds h)).hasFDerivAt.comp q (hasFDerivAt_prodMk_right s q)).fderiv

/-- the same for the second derivatives -/
theorem fderiv_partial2 {g : ℂ → E → ℂ} {W : Set (ℂ × E)} (hW : IsOpen W)
    (hg : DifferentiableOn ℂ (fun w : ℂ × E => g w.1 w.2) W) {s : ℂ} {q : E} (h : (s, q) ∈ W) :
    fderiv ℂ (fderiv ℂ (g s)) q = ((ContinuousLinearMap.compL ℂ E (ℂ × E) ℂ).flip (ContinuousLinearMap.inr ℂ ℂ E)) ∘L
      fderiv ℂ (fderiv ℂ (fun w : ℂ × E => g w.1 w.2)) (s, q) ∘L ContinuousLinearMap.inr ℂ ℂ E := by
  have h1 : fderiv ℂ (g s) =ᶠ[𝓝 q] fun q' => (ContinuousLinearMap.compL ℂ E (ℂ × E) ℂ).flip
      (ContinuousLinearMap.inr ℂ ℂ E) (fderiv ℂ (fun w : ℂ × E => g w.1 w.2) (s, q')) := by
    have h2 : ∀ᶠ q' in 𝓝 q, (s, q') ∈ W :=
      (by fun_prop : Continuous fun q' : E => (s, q')).continuousAt.eventually (hW.mem_nhds h)
    filter_upwards [h2] with q' hq'
    exact fderiv_partial hW hg hq'
  have h3 := ((differentiableOn_fderiv hW hg).differentiableAt (hW.mem_nhds h)).hasFDerivAt.comp q
    (hasFDerivAt_prodMk_right s q)
  rw [h1.fderiv_eq]
  exact (((ContinuousLinearMap.compL ℂ E (ℂ × E) ℂ).flip (ContinuousLinearMap.inr ℂ ℂ E)).hasFDerivAt.comp q h3).fderiv

/-- **`S3.GaussLinearFibre`**, word for word -/
theorem gaussLinearFibre :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : ℂ → (ι → ℂ) → ℂ) (W : Set (ℂ × (ι → ℂ))) (r : ℕ),
      IsOpen W → DifferentiableOn ℂ (fun w : ℂ × (ι → ℂ) => g w.1 w.2) W →
      (∀ w ∈ W, (Matrix.of fun α β : ι =>
        fderiv ℂ (fun q => fderiv ℂ (g w.1) q (Pi.single β 1)) w.2 (Pi.single α 1)).rank = r) →
      ∀ w₀ ∈ W, ∃ δ > 0, ∀ (s : ℂ) (q : ι → ℂ), ‖s - w₀.1‖ < δ → ‖q - w₀.2‖ < δ →
        ∀ lam : ι → ℂ, (∀ β, fderiv ℂ (fun q' => fderiv ℂ (g s) q' β) q lam = 0) → ‖lam‖ < δ →
          ∀ β, fderiv ℂ (g s) (q + lam) β = fderiv ℂ (g s) q β := by
  intro ι _ _ g W r hW hg hrank w₀ hw₀
  -- slices
  have hslice : ∀ s : ℂ, IsOpen {q | (s, q) ∈ W} := fun s =>
    hW.preimage (by fun_prop : Continuous fun q : ι → ℂ => (s, q))
  have hgs : ∀ s : ℂ, DifferentiableOn ℂ (g s) {q | (s, q) ∈ W} := fun s q hq =>
    ((hg.differentiableAt (hW.mem_nhds hq)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_right s q)).differentiableAt.differentiableWithinAt
  have hentry : ∀ s q, (s, q) ∈ W → ∀ u v : ι → ℂ,
      fderiv ℂ (fun q' => fderiv ℂ (g s) q' v) q u = fderiv ℂ (fderiv ℂ (g s)) q u v := fun s q h u v => by
    have h1 := (((differentiableOn_fderiv (hslice s) (hgs s)).differentiableAt
      ((hslice s).mem_nhds h)).hasFDerivAt.clm_apply (hasFDerivAt_const v q)).fderiv
    rw [h1]
    simp
  have hr : ∀ s q, (s, q) ∈ W → Module.finrank ℂ (LinearMap.range
      (fderiv ℂ (fderiv ℂ (g s)) q : (ι → ℂ) →ₗ[ℂ] ((ι → ℂ) →L[ℂ] ℂ))) = r := fun s q h => by
    rw [rank_matrix, ← hrank (s, q) h]
    congr 1
    ext α β
    exact (hentry s q h _ _).symm
  obtain ⟨P, Q, hPQ⟩ := exists_PQ _ (hr w₀.1 w₀.2 hw₀)
  -- the unit condition is open
  let S : ℂ × (ι → ℂ) → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) := fun w =>
    Q ∘L (((ContinuousLinearMap.compL ℂ (ι → ℂ) (ℂ × (ι → ℂ)) ℂ).flip (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ))) ∘L
      fderiv ℂ (fderiv ℂ (fun w : ℂ × (ι → ℂ) => g w.1 w.2)) w ∘L ContinuousLinearMap.inr ℂ ℂ (ι → ℂ)) ∘L P
  have hSc : ContinuousAt S w₀ := by
    have h1 := ((differentiableOn_fderiv hW (differentiableOn_fderiv hW hg)).differentiableAt
      (hW.mem_nhds hw₀)).continuousAt
    exact continuousAt_const.clm_comp ((continuousAt_const.clm_comp
      (h1.clm_comp continuousAt_const)).clm_comp continuousAt_const)
  have hSeq : ∀ s q, (s, q) ∈ W → S (s, q) = Q ∘L fderiv ℂ (fderiv ℂ (g s)) q ∘L P := fun s q h => by
    simp only [S]
    rw [fderiv_partial2 hW hg h]
  have hS0 : S w₀ = 1 := by rw [← hPQ]; exact hSeq w₀.1 w₀.2 hw₀
  have hev : ∀ᶠ w in 𝓝 w₀, w ∈ W ∧ IsUnit (S w) :=
    (hW.eventually_mem hw₀).and (hSc.eventually (by
      rw [hS0]; exact Units.isOpen.mem_nhds isUnit_one))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ε / 2, by positivity, fun s q hs hq lam hlam hlamδ β => ?_⟩
  have hin : ∀ q' ∈ ball w₀.2 ε, (s, q') ∈ ball w₀ ε := fun q' hq' => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [dist_eq_norm]; linarith, hq'⟩
  have hsub : ball w₀.2 ε ⊆ {q | (s, q) ∈ W} := fun q' hq' => (hball _ (hin q' hq')).1
  have hq' : q ∈ ball w₀.2 ε := by rw [mem_ball, dist_eq_norm]; linarith
  refine DFunLike.congr_fun (fibre_const isOpen_ball ((hgs s).mono hsub) P Q
    (fun w hw => ?_) (fun w hw => hr s w (hsub hw)) (fun τ hτ => ?_) ?_) β
  · rw [← hSeq s w (hsub hw)]
    exact (hball _ (hin w hw)).2
  · rw [mem_ball, dist_eq_norm]
    have h1 := norm_add_le (q - w₀.2) (τ • lam)
    rw [sub_add_eq_add_sub, norm_smul, Real.norm_of_nonneg hτ.1] at h1
    nlinarith [norm_nonneg lam, hτ.2]
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [← hentry s q (hsub hq') lam v]
    exact hlam v

end AlgBranch

end S45

end Circle
