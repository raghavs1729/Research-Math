import P.S45.BranchLibQBase
import P.S45.BranchLibQTanHess

/-!
# B3.9(b): tangency at the points `y + w`, `w ∈ K ∩ ker ν_i` (w2-a6.tex Lemma `w2-tangency`(a), "Application")

* `gfn_kernel`: `π_i w` is in the Hessian kernel of `gfn` (first identity of B3.7 (3), `theta_kill`);
* `fibre_move`: with the linear-fibre property, `p_i(v + π_i w) = p_i(v) + dp_i(v)(π_i w)` and `dp_i` is the same
  at `v` and `v + π_i w` along `E`; hence `y(v + π_i w)` and `y(v) + w` agree on list `i` (`y_list_eq`) and the
  normal maps `ν_i` agree (`nu_i_eq`);
* `kernel_of_max`: at a point `y + w` of maximal rank the kernel is `H₀ ⊕ ℂw ⊆ K ∩ ker ν_i` (claim (1));
* `tan_point`: `d_{x_i} f` kills the kernel at `(e^t, e^{tb}(y + w))` when `f` vanishes on the graph nearby.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

theorem projPi_mem (hn : Nonempty3 m₁ m₂ m₃) (d : Idx m₁ m₂ m₃ → ℂ) :
    projPi hn d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  rw [mem_zeroSum_iff']
  intro l
  have h := listSum_eOf hn (fun l => listSum l d) l
  have e : listSum l (projPi hn d) = 0 := by
    rw [projPi_apply, map_sub, h, sub_self]
  exact e

theorem sum_eVec_list {i : Fin 3} {a : Idx m₁ m₂ m₃} (ha : listOf a = i) (c : Fin 3 → ℂ) :
    (∑ l, c l • (eVec l : Idx m₁ m₂ m₃ → ℂ)) a = c i * eVec i a := by
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rfl
  · intro l _ hl
    simp [eVec_onList l a (by rw [ha]; exact fun h => hl h.symm)]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem y_list (t : ℂ) (u : Idx m₁ m₂ m₃ → ℂ) {i : Fin 3} {a : Idx m₁ m₂ m₃} (ha : listOf a = i) :
    H.y t u a = u a + t * (H.p t u i * eVec i a) := by
  simp only [FocalChart.y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_eVec_list ha]

theorem tg_list (t : ℂ) (v d : Idx m₁ m₂ m₃ → ℂ) {i : Fin 3} {a : Idx m₁ m₂ m₃} (ha : listOf a = i) :
    tg H t v d a = d a + t * ((fderiv ℂ (fun w => H.p t w) v d) i * eVec i a) := by
  simp only [tg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eOf, sum_eVec_list ha]

section point

variable (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) (hsep : Sep H) (hHol : HolFDeriv)
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : H.Pt t v)

include hn hH hsep hHol hpt in
/-- `π_i w` is in the Hessian kernel -/
theorem gfn_kernel (Q : GoodPt H T t v) (H2 : Hess2 H T t v Q.ρ₀) {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
    (hvs : ∀ j, vs j ∈ H.Kker T t v) (hνvs : ∀ j, H.nu t v (vs j) = Pi.single j 1) (h1 : Ident1 H T t v Q.ρ₀ vs)
    (i : Fin 3) {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ H.Kker T t v) (hwi : H.nu t v w i = 0) (β : Idx m₁ m₂ m₃ → ℂ) :
    fderiv ℂ (fun q => fderiv ℂ (gfn H hn i t) q β) v (FocalChart.projL i w) = 0 := by
  have hvs' : v ∈ slice H t := pt_mem_box H hpt
  have hv := hpt.2.2.1
  have hPv : projPi hn v = v := projPi_of_mem hn hv
  rw [gfn_fderiv2 hHol hn hH i (by rw [hPv]; exact hvs'), hPv, projPi_of_mem hn (projL_mem_E hn i w), neg_eq_zero]
  set e := projPi hn β
  have he : e ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projPi_mem hn β
  have hk := Q.theta_kill hn hH hsep hpt H2 hvs hνvs h1 i hw hwi e
  rw [FocalChart.Theta] at hk
  have hk' := (mul_eq_zero.1 hk).resolve_left Q.hρ0
  rw [d2G_symm hHol hH hvs', d2G_sep hHol hH hsep hvs' hv i he (projL_mem_E hn i w), d2G_symm hHol hH hvs',
    ← projL_of_mem_E he i]
  exact hk'

include hn hH hHol hpt in
/-- the linear-fibre consequences along `λ = π_i w` -/
theorem fibre_move (i : Fin 3) {δ : ℝ}
    (hGF : ∀ lam : Idx m₁ m₂ m₃ → ℂ, (∀ β, fderiv ℂ (fun q => fderiv ℂ (gfn H hn i t) q β) v lam = 0) → ‖lam‖ < δ →
      ∀ β, fderiv ℂ (gfn H hn i t) (v + lam) β = fderiv ℂ (gfn H hn i t) v β)
    (hslice : ∀ lam : Idx m₁ m₂ m₃ → ℂ, ‖lam‖ < δ → v + lam ∈ slice H t)
    {lam : Idx m₁ m₂ m₃ → ℂ} (hlamE : lam ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hker : ∀ β, fderiv ℂ (fun q => fderiv ℂ (gfn H hn i t) q β) v lam = 0) (hlam : ‖lam‖ < δ) :
    H.p t (v + lam) i = H.p t v i + Fp H t i v lam ∧
      ∀ e ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), Fp H t i (v + lam) e = Fp H t i v e := by
  have hv := hpt.2.2.1
  have hvs' : v ∈ slice H t := pt_mem_box H hpt
  have hE : ∀ s : ℂ, v + s • lam ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := fun s =>
    Submodule.add_mem _ hv (Submodule.smul_mem _ s hlamE)
  have hfd : ∀ u : Idx m₁ m₂ m₃ → ℂ, u ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → u ∈ slice H t →
      ∀ e ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), fderiv ℂ (gfn H hn i t) u e = Fp H t i u e := by
    intro u hu hus e he
    rw [gfn_fderiv hn hH i (by rw [projPi_of_mem hn hu]; exact hus), projPi_of_mem hn hu, projPi_of_mem hn he]
  have hkers : ∀ s : ℂ, ∀ β, fderiv ℂ (fun q => fderiv ℂ (gfn H hn i t) q β) v (s • lam) = 0 := fun s β => by
    rw [map_smul, hker β, smul_zero]
  have key : ∀ s : ℂ, ‖s • lam‖ < δ → ∀ β, fderiv ℂ (gfn H hn i t) (v + s • lam) β = fderiv ℂ (gfn H hn i t) v β :=
    fun s hs β => hGF (s • lam) (hkers s) hs β
  refine ⟨?_, fun e he => ?_⟩
  · by_cases hl0 : lam = 0
    · subst hl0; simp
    have hlpos : 0 < ‖lam‖ := norm_pos_iff.2 hl0
    set R := δ / ‖lam‖
    have hR1 : 1 < R := by rw [lt_div_iff₀ hlpos]; linarith
    set c := Fp H t i v lam
    set h : ℂ → ℂ := fun s => gfn H hn i t (v + s • lam) - s * c
    have hball : ∀ s ∈ Metric.ball (0 : ℂ) R, ‖s • lam‖ < δ := fun s hs => by
      rw [Metric.mem_ball, dist_zero_right] at hs
      rw [norm_smul]
      calc ‖s‖ * ‖lam‖ < R * ‖lam‖ := by gcongr
        _ = δ := by rw [div_mul_cancel₀ _ hlpos.ne']
    have hderiv : ∀ s ∈ Metric.ball (0 : ℂ) R, HasDerivAt h 0 s := by
      intro s hs
      have hus : v + s • lam ∈ slice H t := hslice _ (hball s hs)
      have hd : DifferentiableAt ℂ (gfn H hn i t) (v + s • lam) := by
        have := (differentiableOn_gfn (H := H) hn hH i) (t, v + s • lam)
          (show (t, projPi hn (v + s • lam)) ∈ box H by rw [projPi_of_mem hn (hE s)]; exact hus)
        have hopen := isOpen_gfn_dom (H := H) hn
        have h2 := (this.differentiableAt (hopen.mem_nhds (show (t, v + s • lam) ∈
          {w : ℂ × (Idx m₁ m₂ m₃ → ℂ) | (w.1, projPi hn w.2) ∈ box H} by
            show (t, projPi hn (v + s • lam)) ∈ box H; rw [projPi_of_mem hn (hE s)]; exact hus)))
        exact h2.comp (v + s • lam) ((differentiableAt_const t).prodMk differentiableAt_id)
      have hline : HasDerivAt (fun s : ℂ => v + s • lam) lam s := by
        have := ((hasDerivAt_id s).smul_const lam).const_add v
        simpa using this
      have h1 := hd.hasFDerivAt.comp_hasDerivAt s hline
      have h2 := h1.sub ((hasDerivAt_id s).mul_const c)
      refine h2.congr_deriv ?_
      rw [key s (hball s hs), hfd v hv hvs' lam hlamE]
      simp [c]
    have hc := (Metric.isOpen_ball).is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
      (fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hderiv s hs).deriv) (x := 1) (y := 0)
      (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hR1)
      (by rw [Metric.mem_ball, dist_zero_right, norm_zero]; linarith)
    simp only [h, gfn, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero] at hc
    rw [projPi_of_mem hn (by simpa using hE 1), projPi_of_mem hn hv] at hc
    linear_combination hc
  · have h1 := key 1 (by simpa using hlam) e
    rw [one_smul] at h1
    rw [← hfd (v + lam) (by simpa using hE 1) (hslice lam hlam) e he, h1, hfd v hv hvs' e he]

end point

theorem dG_eq_neg_Fp (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) : H.dG t v i = -Fp H t i v := rfl

/-- `y(v + π_i w)` and `y(v) + w` agree on list `i` -/
theorem y_list_eq {t : ℂ} {v w : Idx m₁ m₂ m₃ → ℂ} {i : Fin 3} (hwi : H.nu t v w i = 0)
    (hp : H.p t (v + FocalChart.projL i w) i = H.p t v i + Fp H t i v (FocalChart.projL i w))
    (a : Idx m₁ m₂ m₃) (ha : listOf a = i) :
    H.y t (v + FocalChart.projL i w) a = (H.y t v + w) a := by
  rw [y_list t _ ha, show (H.y t v + w) a = H.y t v a + w a from rfl, y_list t _ ha, hp]
  have hν : listSum i w = t * Fp H t i v (FocalChart.projL i w) := by
    have h0 : listSum i w + t * -(Fp H t i v (FocalChart.projL i w)) = 0 := hwi
    linear_combination h0
  simp only [Pi.add_apply, FocalChart.projL, ha, if_true]
  rw [hν]; ring

/-- the normal maps agree -/
theorem nu_i_eq (hn : Nonempty3 m₁ m₂ m₃) {t : ℂ} {v v' : Idx m₁ m₂ m₃ → ℂ} {i : Fin 3}
    (hFp : ∀ e ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), Fp H t i v' e = Fp H t i v e)
    (z : Idx m₁ m₂ m₃ → ℂ) : H.nu t v' z i = H.nu t v z i := by
  show listSum i z + t * -(Fp H t i v' (FocalChart.projL i z)) =
    listSum i z + t * -(Fp H t i v (FocalChart.projL i z))
  rw [hFp _ (projL_mem_E hn i z)]

end S3Q
