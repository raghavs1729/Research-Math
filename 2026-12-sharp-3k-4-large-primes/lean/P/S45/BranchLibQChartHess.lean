import P.S45.BranchLibQBase
import P.S45.BranchLibQChartSecondGen
import P.S45.BranchLibQChartNormalGen

/-!
# B3.7 `hessianIdentities`, first steps (w2-a6.tex Lemma `w2-central`(c))

* `fderiv_p_sep`: along `E`, `∂_q p_i(t, v')` depends only on list `i` of `v'` (product structure);
* `d2G_sep`: hence `d²G_i(w, q) = d²G_i(restr_i w, q)` for `w, q ∈ E` (second-order product structure; uses
  `HolFDeriv` for the differentiability of `v' ↦ ∂p_i(t, v')`).
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- the slice of the box at fixed `t` -/
def slice (G : FocalChart m₁ m₂ m₃) (t : ℂ) : Set (Idx m₁ m₂ m₃ → ℂ) := {v' | (t, v') ∈ box G}

theorem isOpen_slice (t : ℂ) : IsOpen (slice G t) :=
  (isOpen_box G).preimage (Continuous.prodMk continuous_const continuous_id)

theorem differentiableOn_pi_slice (hG : IsFocalChart T Rsp G) (t : ℂ) (i : Fin 3) :
    DifferentiableOn ℂ (fun w => G.p t w i) (slice G t) := fun v' hv' =>
  ((differentiableAt_pi.1 (differentiableAt_p hG hv')) i).differentiableWithinAt

/-- `∂_q p_i` sees only list `i`, along `E` -/
theorem fderiv_p_sep (hG : IsFocalChart T Rsp G) (hsep : Sep G) {t : ℂ} {v' v'' : Idx m₁ m₂ m₃ → ℂ}
    (h' : v' ∈ slice G t) (h'' : v'' ∈ slice G t) (hv' : v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hv'' : v'' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {i : Fin 3} (hag : ∀ a, listOf a = i → v' a = v'' a)
    {q : Idx m₁ m₂ m₃ → ℂ} (hq : q ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    fderiv ℂ (fun w => G.p t w i) v' q = fderiv ℂ (fun w => G.p t w i) v'' q := by
  have hline : ∀ u : Idx m₁ m₂ m₃ → ℂ, HasDerivAt (fun s : ℂ => u + s • q) q 0 := fun u => by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const q).const_add u
    rw [one_smul] at h; exact h
  have hd : ∀ u ∈ slice G t, HasDerivAt (fun s : ℂ => G.p t (u + s • q) i) (fderiv ℂ (fun w => G.p t w i) u q) 0 :=
    fun u hu => by
      have h1 : HasFDerivAt (fun w => G.p t w i) (fderiv ℂ (fun w => G.p t w i) u) (u + (0 : ℂ) • q) := by
        rw [zero_smul, add_zero]
        exact ((differentiableOn_pi_slice hG t i u hu).differentiableAt ((isOpen_slice t).mem_nhds hu)).hasFDerivAt
      exact h1.comp_hasDerivAt (0 : ℂ) (hline u)
  have heq : (fun s : ℂ => G.p t (v' + s • q) i) = fun s => G.p t (v'' + s • q) i := by
    funext s
    exact hsep t _ _ i (Submodule.add_mem _ hv' (Submodule.smul_mem _ s hq))
      (Submodule.add_mem _ hv'' (Submodule.smul_mem _ s hq)) (fun a ha => by simp [hag a ha])
  have h1 := hd v' h'
  rw [heq] at h1
  exact h1.unique (hd v'' h'')

/-- **second-order product structure** -/
theorem d2G_sep (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) (hsep : Sep G) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}
    (hvs : v ∈ slice G t) (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (i : Fin 3)
    {w q : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hq : q ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    G.d2G t v i w q = G.d2G t v i (restr i w) q := by
  set F := fun v' => fderiv ℂ (fun w => G.p t w i) v'
  have hF : DifferentiableAt ℂ F v :=
    (differentiableOn_fderiv hHol (isOpen_slice t) (differentiableOn_pi_slice hG t i) v hvs).differentiableAt
      ((isOpen_slice t).mem_nhds hvs)
  have hdir : ∀ u : Idx m₁ m₂ m₃ → ℂ, HasDerivAt (fun s : ℂ => F (v + s • u) q) (fderiv ℂ F v u q) 0 := fun u => by
    have hl : HasDerivAt (fun s : ℂ => v + s • u) u 0 := by
      have h := ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add v
      rw [one_smul] at h; exact h
    have h1 : HasFDerivAt F (fderiv ℂ F v) (v + (0 : ℂ) • u) := by rw [zero_smul, add_zero]; exact hF.hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℂ) hl
    exact (ContinuousLinearMap.apply ℂ ℂ q).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h2
  have hcont : ∀ u : Idx m₁ m₂ m₃ → ℂ, ∀ᶠ s in 𝓝 (0 : ℂ), v + s • u ∈ slice G t := fun u => by
    have hc : Continuous fun s : ℂ => v + s • u := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : v + (0 : ℂ) • u ∈ slice G t := by rw [zero_smul, add_zero]; exact hvs
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_slice t).mem_nhds h0)
  have heq : (fun s : ℂ => F (v + s • w) q) =ᶠ[𝓝 0] fun s => F (v + s • restr i w) q := by
    filter_upwards [hcont w, hcont (restr i w)] with s h1 h2
    exact fderiv_p_sep hG hsep h1 h2 (Submodule.add_mem _ hv (Submodule.smul_mem _ s hw))
      (Submodule.add_mem _ hv (Submodule.smul_mem _ s (restr_mem hw i))) (fun a ha => by simp [restr, ha]) hq
  have := (hdir w).unique ((hdir (restr i w)).congr_of_eventuallyEq heq)
  show -(fderiv ℂ F v w q) = -(fderiv ℂ F v (restr i w) q)
  rw [this]

end S3Q

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

theorem hasDerivAt_line (u w : Idx m₁ m₂ m₃ → ℂ) : HasDerivAt (fun s : ℂ => u + s • w) w 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u
  rw [one_smul] at h; exact h

/-- **derivative of a kernel section along the graph** (w2-a6 eq. (w2-dsec)): for `g ∈ K` and `w ∈ E` there is a
holomorphic section through `g` along `s ↦ v + s w` whose derivative is `A_g z` modulo `K`, `z = tg w` -/
theorem GoodPt.dsec (Q : GoodPt G T t v) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hpt : G.Pt t v)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hz : G.nu t v (tg G t v w) = 0)
    {g : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) :
    ∃ (J : Finset (Idx m₁ m₂ m₃)) (e g' : Idx m₁ m₂ m₃ → ℂ),
      g = kv T hn J (t, v) (pu G (t, v)) e ∧
      HasDerivAt (fun s : ℂ => kv T hn J (t, v + s • w) (pu G (t, v + s • w)) e) g' 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), kv T hn J (t, v + s • w) (pu G (t, v + s • w)) e ∈ G.Kker T t (v + s • w)) ∧
      g' - Q.A g (tg G t v w) ∈ G.Kker T t v := by
  have hA := alt3_tauExp T t
  have hv := hpt.2.2.1
  obtain ⟨J, -, hδ, hr⟩ := exists_block hn hG hpt
  obtain ⟨e, rfl⟩ := exists_kv T hn (z := (t, v)) hv Q.ht hδ ((mem_Kker_iff G T t v _).1 hg)
  have hline2 : HasDerivAt (fun s : ℂ => (t, v + s • w)) ((0 : ℂ), w) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_line v w)
  have hp := differentiableAt_pu hG (pt_mem_box G hpt)
  have hpl : HasDerivAt (fun s : ℂ => pu G (t, v + s • w)) (fderiv ℂ (pu G) (t, v) ((0 : ℂ), w)) 0 := by
    have h1 : HasFDerivAt (pu G) (fderiv ℂ (pu G) (t, v)) (t, v + (0 : ℂ) • w) := by
      rw [zero_smul, add_zero]; exact hp.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℂ) hline2
  obtain ⟨kd, hkd⟩ : ∃ kd, HasDerivAt (fun s : ℂ => kv T hn J (t, v + s • w) (pu G (t, v + s • w)) e) kd 0 := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ => ((t, v + s • w), pu G (t, v + s • w))) 0 :=
      hline2.differentiableAt.prodMk hpl.differentiableAt
    have h2 := (contDiffAt_kv T hn J 1 e ((t, v + (0 : ℂ) • w), pu G (t, v + (0 : ℂ) • w))).differentiableAt
      one_ne_zero
    exact ⟨_, (DifferentiableAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) =>
      kv T hn J x.1 x.2 e) (f := fun s : ℂ => ((t, v + s • w), pu G (t, v + s • w))) (0 : ℂ) h2 h1).hasDerivAt⟩
  have hc : ContinuousAt (fun s : ℂ => (t, v + s • w)) 0 := hline2.continuousAt
  have hr' : ∀ᶠ z' in 𝓝 (t, v + (0 : ℂ) • w), z'.1 ≠ 0 → z'.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z'.1 (z'.2 + z'.1 • eOf (pu G z'))).rank = J.card ∧
        ((Mt T hn z' (pu G z')).submatrix (jv J) (jv J)).det ≠ 0 := by rw [zero_smul, add_zero]; exact hr
  have hker : ∀ᶠ s in 𝓝 (0 : ℂ), kv T hn J (t, v + s • w) (pu G (t, v + s • w)) e ∈ G.Kker T t (v + s • w) := by
    filter_upwards [hc.eventually hr'] with s hs
    have hE : v + s • w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
      Submodule.add_mem _ hv (Submodule.smul_mem _ _ hw)
    obtain ⟨h1, h2⟩ := hs Q.ht hE
    exact (mem_Kker_iff G T t _ _).2 (kv_ker T hn (z := (t, v + s • w)) hE Q.ht h1 h2 e)
  refine ⟨J, e, kd, rfl, hkd, hker, (Q.rad _).1 fun q => ?_⟩
  -- differentiate `τ(y(s), g(s), q) = 0`
  have hy : HasDerivAt (fun s : ℂ => G.y t (v + s • w)) (tg G t v w) 0 := by
    have h1 := hasFDerivAt_y (differentiableAt_p hG (pt_mem_box G hpt))
    exact h1.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_line v w) (by rw [zero_smul, add_zero])
  have hB := hasDerivAt_bilin ((tri (T.tauExp t)).compr₂ (LinearMap.applyₗ q)) hy hkd
  have hzero : (fun s : ℂ => (tri (T.tauExp t)).compr₂ (LinearMap.applyₗ q) (G.y t (v + s • w))
      (kv T hn J (t, v + s • w) (pu G (t, v + s • w)) e)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hker] with s hs
    simp only [LinearMap.compr₂_apply, LinearMap.applyₗ_apply_apply]
    rw [(mem_Kker_iff G T t _ _).1 hs]; rfl
  have hder := hB.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hzero)
  simp only [LinearMap.compr₂_apply, LinearMap.applyₗ_apply_apply, zero_smul, add_zero] at hder
  -- `τ(z, g, q) = t θ(g, q, z) = −t ω(A_g z, q)`
  set g := kv T hn J (t, v) (pu G (t, v)) e
  have h1 : tri (T.tauExp t) (tg G t v w) g q = -(t * G.ωth T t v Q.ρ₀ (Q.A g (tg G t v w)) q) := by
    have := Q.hA g hg (tg G t v w) q
    rw [theta_eq, hz] at this
    have h3 : det3 (G.nu t v g) 0 (G.nu t v q) = 0 := by simp [det3]
    rw [h3, mul_zero, sub_zero] at this
    rw [this, hA.cyc', hA.h23]
    field_simp [Q.ht]
  rw [Q.ωth_sub_left, Q.ωth_eq kd q]
  rw [h1] at hder
  field_simp [Q.ht]
  linear_combination hder

end S3Q

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

/-- the functional `c ↦ det(a, b, c)` -/
def crossL (a b : Fin 3 → ℂ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  (a 1 * b 2 - a 2 * b 1) • ContinuousLinearMap.proj 0 + (a 2 * b 0 - a 0 * b 2) • ContinuousLinearMap.proj 1 +
    (a 0 * b 1 - a 1 * b 0) • ContinuousLinearMap.proj 2

theorem crossL_apply (a b c : Fin 3 → ℂ) : crossL a b c = det3 a b c := by
  simp [crossL, det3]; ring

theorem differentiableAt_crossL {a b : ℂ → Fin 3 → ℂ} {s : ℂ} (ha : DifferentiableAt ℂ a s)
    (hb : DifferentiableAt ℂ b s) : DifferentiableAt ℂ (fun s => crossL (a s) (b s)) s := by
  have hc : ∀ i, DifferentiableAt ℂ (fun s => a s i) s := fun i => differentiableAt_pi.1 ha i
  have hd : ∀ i, DifferentiableAt ℂ (fun s => b s i) s := fun i => differentiableAt_pi.1 hb i
  unfold crossL
  exact ((((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))).smul_const _).add
    ((((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))).smul_const _) |>.add
    ((((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))).smul_const _)

/-- `ν` along the line `v + s w` -/
theorem nu_line_eq (w : Idx m₁ m₂ m₃ → ℂ) (s : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) :
    G.nu t (v + s • w) x i = listSum i x + t * -(fderiv ℂ (fun u => G.p t u i) (v + s • w) (FocalChart.projL i x)) :=
  rfl

theorem differentiableAt_nu_line (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) (hvs : v ∈ slice G t)
    (w : Idx m₁ m₂ m₃ → ℂ) {X : ℂ → Idx m₁ m₂ m₃ → ℂ} (hX : DifferentiableAt ℂ X 0) (i : Fin 3) :
    DifferentiableAt ℂ (fun s => G.nu t (v + s • w) (X s) i) 0 := by
  set F := fun v' => fderiv ℂ (fun u => G.p t u i) v'
  have hF : DifferentiableAt ℂ F v :=
    (differentiableOn_fderiv hHol (isOpen_slice t) (differentiableOn_pi_slice hG t i) v hvs).differentiableAt
      ((isOpen_slice t).mem_nhds hvs)
  have hFl : DifferentiableAt ℂ (fun s : ℂ => F (v + s • w)) 0 :=
    (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_line v w) (by rw [zero_smul, add_zero])).differentiableAt
  have hls : DifferentiableAt ℂ (fun s => listSum i (X s)) 0 :=
    (LinearMap.toContinuousLinearMap (listSum i : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)).differentiableAt.comp _ hX
  have hpr : DifferentiableAt ℂ (fun s => FocalChart.projL i (X s)) 0 := by
    rw [differentiableAt_pi]
    intro a
    simp only [FocalChart.projL]
    split_ifs
    · exact ((differentiableAt_pi.1 hX) a).sub (hls.const_mul _)
    · exact differentiableAt_const _
  simp only [nu_line_eq]
  exact hls.add ((hFl.clm_apply hpr).neg.const_mul t)

theorem hasDerivAt_nu_line_const (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) (hvs : v ∈ slice G t)
    (w p : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) :
    HasDerivAt (fun s : ℂ => G.nu t (v + s • w) p i) (t * G.d2G t v i w (FocalChart.projL i p)) 0 := by
  set F := fun v' => fderiv ℂ (fun u => G.p t u i) v'
  have hF : DifferentiableAt ℂ F v :=
    (differentiableOn_fderiv hHol (isOpen_slice t) (differentiableOn_pi_slice hG t i) v hvs).differentiableAt
      ((isOpen_slice t).mem_nhds hvs)
  have hFl : HasDerivAt (fun s : ℂ => F (v + s • w)) (fderiv ℂ F v w) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_line v w) (by rw [zero_smul, add_zero])
  have h2 := ((ContinuousLinearMap.apply ℂ ℂ (FocalChart.projL i p)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hFl).neg.const_mul t
  show HasDerivAt (fun s : ℂ => listSum i p + t * -(F (v + s • w) (FocalChart.projL i p))) _ 0
  have e : t * G.d2G t v i w (FocalChart.projL i p) = 0 + t * -(fderiv ℂ F v w (FocalChart.projL i p)) := by
    rw [zero_add]; rfl
  rw [e]
  exact (hasDerivAt_const _ _).add h2

end S3Q

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

/-- **B3.7 (2), the Hessian identity, at a good point**, given a `ρ` along the line `v + s w`, differentiable at `v`,
with the determinant relation at the nearby points -/
theorem GoodPt.hess2 (Q : GoodPt G T t v) (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G)
    (hsep : Sep G) (hpt : G.Pt t v) {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (ρf : (Idx m₁ m₂ m₃ → ℂ) → ℂ) (hρd : DifferentiableAt ℂ ρf v) (hρv : ρf v = Q.ρ₀)
    (hρev : ∀ᶠ s in 𝓝 (0 : ℂ), DetRel G T t (v + s • w) (ρf (v + s • w)))
    {h l : Idx m₁ m₂ m₃ → ℂ} (hh : h ∈ G.Kker T t v) (hl : l ∈ G.Kker T t v) {p : Idx m₁ m₂ m₃ → ℂ}
    (hp : G.nu t v p = 0) :
    G.ωth T t v Q.ρ₀ (Q.A h (Q.A l (tg G t v w)) - Q.A l (Q.A h (tg G t v w))) p =
      det3 (G.nu t v h) (G.nu t v l) (fun i => Q.ρ₀ * G.d2G t v i w (FocalChart.projL i p)) := by
  have hA := alt3_tauExp T t
  have hvs : v ∈ slice G t := pt_mem_box G hpt
  have hz : G.nu t v (tg G t v w) = 0 :=
    nu_tg hn hsep (differentiableAt_p hG hvs) hpt.2.2.1 hw
  set z := tg G t v w
  obtain ⟨Jh, eh, h', hEh, hhd, hhK, hh'⟩ := Q.dsec hn hG hpt hw hz hh
  obtain ⟨Jl, el, l', hEl, hld, hlK, hl'⟩ := Q.dsec hn hG hpt hw hz hl
  set hs := fun s : ℂ => kv T hn Jh (t, v + s • w) (pu G (t, v + s • w)) eh
  set ls := fun s : ℂ => kv T hn Jl (t, v + s • w) (pu G (t, v + s • w)) el
  have hs0 : hs 0 = h := by simp only [hs, zero_smul, add_zero]; exact hEh.symm
  have ls0 : ls 0 = l := by simp only [ls, zero_smul, add_zero]; exact hEl.symm
  set a := fun s : ℂ => fun i => G.nu t (v + s • w) (hs s) i
  set b := fun s : ℂ => fun i => G.nu t (v + s • w) (ls s) i
  set c := fun s : ℂ => fun i => G.nu t (v + s • w) p i
  have ha : DifferentiableAt ℂ a 0 := differentiableAt_pi.2 fun i =>
    differentiableAt_nu_line hHol hG hvs w hhd.differentiableAt i
  have hb : DifferentiableAt ℂ b 0 := differentiableAt_pi.2 fun i =>
    differentiableAt_nu_line hHol hG hvs w hld.differentiableAt i
  have hc : HasDerivAt c (fun i => t * G.d2G t v i w (FocalChart.projL i p)) 0 :=
    hasDerivAt_pi.2 fun i => hasDerivAt_nu_line_const hHol hG hvs w p i
  have hc0 : c 0 = 0 := by
    funext i; simp only [c, zero_smul, add_zero]; exact congrFun hp i
  have ha0 : a 0 = G.nu t v h := by funext i; simp only [a, zero_smul, add_zero, hs0]
  have hb0 : b 0 = G.nu t v l := by funext i; simp only [b, zero_smul, add_zero, ls0]
  obtain ⟨L', hL⟩ : ∃ L', HasDerivAt (fun s => crossL (a s) (b s)) L' 0 :=
    ⟨_, (differentiableAt_crossL ha hb).hasDerivAt⟩
  have hLc := hL.clm_apply hc
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', HasDerivAt (fun s : ℂ => ρf (v + s • w)) ρ' 0 :=
    ⟨_, hρd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_line v w) (by rw [zero_smul, add_zero])⟩
  have hτ := hasDerivAt_bilin ((tri (T.tauExp t)).compr₂ (LinearMap.applyₗ p)) hhd hld
  simp only [LinearMap.compr₂_apply, LinearMap.applyₗ_apply_apply] at hτ
  have hΦ := hτ.sub (hρ'.mul hLc)
  have hzero : (fun s => tri (T.tauExp t) (hs s) (ls s) p - ρf (v + s • w) * crossL (a s) (b s) (c s))
      =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hρev, hhK, hlK] with s hs1 hs2 hs3
    have := hs1 p (hs s) hs2 (ls s) hs3
    rw [tau3_eq_tri, det3_eq, ← hA.cyc] at this
    rw [crossL_apply, this]
    show ρf (v + s • w) * det3 (G.nu t (v + s • w) p) (G.nu t (v + s • w) (hs s)) (G.nu t (v + s • w) (ls s)) -
      ρf (v + s • w) * det3 (G.nu t (v + s • w) (hs s)) (G.nu t (v + s • w) (ls s)) (G.nu t (v + s • w) p) = 0
    rw [det3_cyc (G.nu t (v + s • w) p)]; ring
  have hder := hΦ.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hzero)
  have hX0 : crossL (a 0) (b 0) (c 0) = 0 := by rw [hc0, map_zero]
  have hρ0 : ρf (v + (0 : ℂ) • w) = Q.ρ₀ := by rw [zero_smul, add_zero, hρv]
  rw [hX0, mul_zero, zero_add, hc0, map_zero, zero_add, hρ0, ha0, hb0, hs0, ls0, crossL_apply] at hder
  -- the two section terms
  have hsub1 : ∀ x y q, G.theta T t v Q.ρ₀ (x - y) l q = G.theta T t v Q.ρ₀ x l q - G.theta T t v Q.ρ₀ y l q :=
    fun x y q => by rw [sub_eq_add_neg, theta_add1, show -y = (-1 : ℂ) • y by simp, theta_smul1]; ring
  have hsub2 : ∀ x y q, G.theta T t v Q.ρ₀ h (x - y) q = G.theta T t v Q.ρ₀ h x q - G.theta T t v Q.ρ₀ h y q :=
    fun x y q => by rw [sub_eq_add_neg, theta_add2, show -y = (-1 : ℂ) • y by simp, theta_smul2]; ring
  have hτθ : ∀ x y, tri (T.tauExp t) x y p = t * G.theta T t v Q.ρ₀ x y p := fun x y => by
    rw [theta_eq, hp]
    have : det3 (G.nu t v x) (G.nu t v y) 0 = 0 := by simp [det3]
    rw [this, mul_zero, sub_zero]; field_simp [Q.ht]
  have e1 : G.theta T t v Q.ρ₀ h' l p = -G.ωth T t v Q.ρ₀ (Q.A l (Q.A h z)) p := by
    have h0 : G.theta T t v Q.ρ₀ (h' - Q.A h z) l p = 0 := Q.iii _ hh' l hl p
    rw [hsub1, sub_eq_zero] at h0
    rw [h0, Q.hA l hl, theta_swap12]
  have e2 : G.theta T t v Q.ρ₀ h l' p = G.ωth T t v Q.ρ₀ (Q.A h (Q.A l z)) p := by
    have h0 : G.theta T t v Q.ρ₀ h (l' - Q.A l z) p = 0 := Q.iii h hh _ hl' p
    rw [hsub2, sub_eq_zero] at h0
    rw [h0, Q.hA h hh]
  rw [hτθ, hτθ, e1, e2] at hder
  rw [Q.ωth_sub_left]
  have hdet : det3 (G.nu t v h) (G.nu t v l) (fun i => t * G.d2G t v i w (FocalChart.projL i p)) =
      t * det3 (G.nu t v h) (G.nu t v l) (fun i => G.d2G t v i w (FocalChart.projL i p)) := by
    simp only [det3]; ring
  have hdet' : det3 (G.nu t v h) (G.nu t v l) (fun i => Q.ρ₀ * G.d2G t v i w (FocalChart.projL i p)) =
      Q.ρ₀ * det3 (G.nu t v h) (G.nu t v l) (fun i => G.d2G t v i w (FocalChart.projL i p)) := by
    simp only [det3]; ring
  rw [hdet] at hder
  rw [hdet']
  have := mul_left_cancel₀ Q.ht (show t * (G.ωth T t v Q.ρ₀ (Q.A h (Q.A l z)) p -
      G.ωth T t v Q.ρ₀ (Q.A l (Q.A h z)) p) = t * (Q.ρ₀ * det3 (G.nu t v h) (G.nu t v l)
        (fun i => G.d2G t v i w (FocalChart.projL i p))) by linear_combination hder)
  exact this

end S3Q

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

theorem projL_mem_E (hn : Nonempty3 m₁ m₂ m₃) (i : Fin 3) (p : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i p ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  rw [mem_zeroSum_iff']
  intro l
  by_cases h : l = i
  · subst h
    simp only [FocalChart.projL]
    rw [Finset.sum_congr rfl fun a ha => by rw [if_pos (Finset.mem_filter.1 ha).2], Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have h1 : ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), (eVec l : Idx m₁ m₂ m₃ → ℂ) a = 1 := by
      have := congrFun (us_eVec hn l) l
      simp only [us, Pi.single_eq_same] at this
      exact this
    rw [h1, one_mul]
    show listSum l p - listSum l p = 0
    exact sub_self _
  · exact Finset.sum_eq_zero fun a ha => by
      simp only [FocalChart.projL, (Finset.mem_filter.1 ha).2, h, if_false]

end S3Q

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

theorem projL_tg (hn : Nonempty3 m₁ m₂ m₃) {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (i : Fin 3) : FocalChart.projL i (tg G t v w) = restr i w := by
  rw [tg, projL_add, projL_smul, projL_eOf hn, smul_zero, add_zero, projL_of_mem_E hw]

/-- **B3.7 (2) in form at a good point**, given a local `ρ` with the determinant relation -/
theorem GoodPt.hess2_planner (Q : GoodPt G T t v) (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G) (hsep : Sep G) (hpt : G.Pt t v) {ρ : ℂ} (hρ : DetRel G T t v ρ)
    (ρf : (Idx m₁ m₂ m₃ → ℂ) → ℂ) (hρd : DifferentiableAt ℂ ρf v) (hρv : ρf v = ρ)
    (hρloc : ∀ᶠ v' in 𝓝 v, v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → DetRel G T t v' (ρf v')) :
    ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, ∀ Ah Al,
      G.Represents T t v ρ h Ah → G.Represents T t v ρ l Al →
      ∀ z ∈ G.Ttan t v, ∀ p ∈ G.Ttan t v,
        G.ωth T t v ρ (Ah (Al z) - Al (Ah z)) p =
          FocalChart.det3 (G.nu t v h) (G.nu t v l) (fun i => G.Theta t v ρ i z p) := by
  obtain rfl : ρ = Q.ρ₀ := Q.rho_eq hρ
  intro h hh l hl Ah Al hAh hAl z hz p hp
  have hv := hpt.2.2.1
  have hvs : v ∈ slice G t := pt_mem_box G hpt
  obtain ⟨w, hw, rfl⟩ := (mem_Ttan_iff hn hsep Q.ht (differentiableAt_p hG hvs) hv z).1 hz
  have hρev : ∀ᶠ s in 𝓝 (0 : ℂ), DetRel G T t (v + s • w) (ρf (v + s • w)) := by
    have hc : Tendsto (fun s : ℂ => v + s • w) (𝓝 0) (𝓝 v) := by
      have := (hasDerivAt_line v w).continuousAt.tendsto
      simpa using this
    filter_upwards [hc.eventually hρloc] with s hs
    exact hs (Submodule.add_mem _ hv (Submodule.smul_mem _ s hw))
  have key := Q.hess2 hHol hn hG hsep hpt hw ρf hρd hρv hρev hh hl (p := p) hp
  -- any representing operators
  have hsub2 : ∀ g x y q, G.theta T t v Q.ρ₀ g (x - y) q = G.theta T t v Q.ρ₀ g x q - G.theta T t v Q.ρ₀ g y q :=
    fun g x y q => by rw [sub_eq_add_neg, theta_add2, show -y = (-1 : ℂ) • y by simp, theta_smul2]; ring
  have hrep : ∀ {g : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) {Ag : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] _},
      G.Represents T t v Q.ρ₀ g Ag → ∀ {g' : Idx m₁ m₂ m₃ → ℂ} (hg' : g' ∈ G.Kker T t v) {Ag' : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] _},
      G.Represents T t v Q.ρ₀ g' Ag' → ∀ x, G.ωth T t v Q.ρ₀ (Ag (Ag' x)) p = G.ωth T t v Q.ρ₀ (Q.A g (Q.A g' x)) p := by
    intro g hg Ag hAg g' hg' Ag' hAg' x
    have hk : Ag' x - Q.A g' x ∈ G.Kker T t v := (Q.rad _).1 fun q => by
      rw [Q.ωth_sub_left, hAg', Q.hA g' hg', sub_self]
    rw [hAg, Q.hA g hg, ← sub_eq_zero, ← hsub2, Q.iii g hg _ hk]
  rw [Q.ωth_sub_left, hrep hh hAh hl hAl, hrep hl hAl hh hAh, ← Q.ωth_sub_left, key, det3_eq]
  congr 1
  funext i
  rw [FocalChart.Theta, projL_tg hn hw, ← d2G_sep hHol hG hsep hvs hv i hw (projL_mem_E hn i p)]

end S3Q
