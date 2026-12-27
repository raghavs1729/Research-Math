import P.S45.BranchLibQBase
import P.S45.BranchLibQTanPoint

/-!
# B3.9(b): the kernel at a maximal-rank point `y + w`, and tangency there

* `kernel_of_max`: if `w ∈ K ∩ ker ν_i` and `L_t(y + w)` has rank `2r = 2k + 2` (claim (1)), then
  `ker L_t(y + w) = H₀ ⊕ ℂw ⊆ K ∩ ker ν_i`;
* `tan_point`: if moreover `y(v + π_i w)` and `y + w` agree on list `i` with the same `dp_i` along `E`, and `f`
  (in `z` and list `i`) vanishes on the graph near `v + π_i w`, then `d_{x_i} f` kills every kernel vector at
  `(e^t, e^{tb}(y + w))` of the form `e^{tb} k`, `k ∈ K ∩ ker ν_i`.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

set_option maxHeartbeats 800000 in
theorem kernel_of_max (hH : IsFocalChart T Rsp H) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : H.Pt t v)
    (Q : GoodPt H T t v) (hc1 : twoR T = twoK T + 2) {i : Fin 3} {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ H.Kker T t v) (hwi : H.nu t v w i = 0)
    (hrk : (T.Lt t (H.y t v + w)).rank = twoR T) {k : Idx m₁ m₂ m₃ → ℂ}
    (hk : T.Lt t (H.y t v + w) *ᵥ k = 0) : k ∈ H.Kker T t v ∧ H.nu t v k i = 0 := by
  classical
  have hA := alt3_tauExp T t
  set y := H.y t v
  set Ks := LinearMap.ker (T.Lt t y).mulVecLin
  set Kx := LinearMap.ker (T.Lt t (y + w)).mulVecLin
  set νL := nuL_Q H t v
  set H0 := Ks ⊓ LinearMap.ker νL
  have memKs : ∀ h, h ∈ Ks ↔ h ∈ H.Kker T t v := fun h => by
    simp only [Ks, LinearMap.mem_ker, Matrix.mulVecLin_apply, FocalChart.Kker, Set.mem_setOf_eq]
    exact Iff.rfl
  have memKx : ∀ h, tri (T.tauExp t) (y + w) h = 0 → h ∈ Kx := fun h hh => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (tri_eq_zero_iff T t (y + w) h).1 hh
  -- `τ(w, h, ·) = 0` for `h ∈ K` with `ν h = 0`, and for `h ∈ K` when `ν w = 0`
  have hwh : ∀ h ∈ H.Kker T t v, (H.nu t v h = 0 ∨ H.nu t v w = 0) → tri (T.tauExp t) w h = 0 := by
    intro h hh hor
    refine LinearMap.ext fun c => ?_
    have e : tri (T.tauExp t) c w h = tri (T.tauExp t) w h c := by rw [hA.h12 w c h, hA.h23 w h c, neg_neg]
    rw [LinearMap.zero_apply, ← e, ← tau3_eq_tri, Q.rel c w hw h hh, det3_eq]
    rcases hor with h0 | h0 <;> rw [h0] <;> simp [det3]
  have hfK : finrank ℂ Ks = Fintype.card (Idx m₁ m₂ m₃) - twoK T := finrank_Kker hH hpt
  have hfx : finrank ℂ Kx = Fintype.card (Idx m₁ m₂ m₃) - twoR T := by
    have := finrank_ker_Lt (T := T) t (y + w); rw [hrk] at this
    show finrank ℂ (LinearMap.ker (T.Lt t (y + w)).mulVecLin) = _; omega
  have hcard := finrank_ker_Lt (T := T) t (y + w)
  -- `finrank H₀ + 3 = finrank K`
  have hf0 : finrank ℂ H0 + 3 = finrank ℂ Ks := by
    set f := νL.domRestrict Ks
    have hsurj : Function.Surjective f := fun c => by
      obtain ⟨h, hh, hc⟩ := Q.hi c
      exact ⟨⟨h, (memKs h).2 hh⟩, hc⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h1
    have hmap : (LinearMap.ker f).map Ks.subtype = H0 := by
      ext h
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, H0, Submodule.mem_inf, f,
        LinearMap.domRestrict_apply]
      constructor
      · rintro ⟨⟨h', hh'⟩, h2, rfl⟩; exact ⟨hh', h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h, h1⟩, h2, rfl⟩
    have h2 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ks.subtype Ks.injective_subtype (LinearMap.ker f))
    rw [hmap] at h2
    omega
  have hH0x : H0 ≤ Kx := fun h hh => memKx h (by
    rw [map_add, LinearMap.add_apply, (mem_Kker_iff H T t v h).1 ((memKs h).1 hh.1),
      hwh h ((memKs h).1 hh.1) (Or.inl hh.2), add_zero])
  have hwx : w ∈ Kx := memKx w (by
    rw [map_add, LinearMap.add_apply, (mem_Kker_iff H T t v w).1 hw, zero_add]
    exact LinearMap.ext fun c => hA.self12 w c)
  have hwH0 : w ∉ H0 := by
    intro hw0
    have hle : Ks ≤ Kx := fun h hh => memKx h (by
      rw [map_add, LinearMap.add_apply, (mem_Kker_iff H T t v h).1 ((memKs h).1 hh),
        hwh h ((memKs h).1 hh) (Or.inr hw0.2), add_zero])
    have := Submodule.finrank_mono hle
    omega
  have hw0 : w ≠ 0 := fun h => hwH0 (h ▸ H0.zero_mem)
  set N := H0 ⊔ Submodule.span ℂ {w}
  have hfN : finrank ℂ N = finrank ℂ H0 + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq H0 (Submodule.span ℂ {w})
    have h2 : H0 ⊓ Submodule.span ℂ {w} = ⊥ := by
      rw [eq_bot_iff]
      intro h ⟨hh0, hhw⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hhw
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [hc] using H0.smul_mem c⁻¹ hh0) hwH0
    rw [h2, finrank_bot, finrank_span_singleton hw0] at h1
    omega
  have hNx : N ≤ Kx := sup_le hH0x (Submodule.span_le.2 (Set.singleton_subset_iff.2 hwx))
  have hNeq : N = Kx := Submodule.eq_of_le_of_finrank_le hNx (by rw [hfN, hfx]; omega)
  have hkN : k ∈ N := by
    rw [hNeq, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hk
  have hsub : N ≤ Ks ⊓ LinearMap.ker ((LinearMap.proj i).comp νL) := by
    refine sup_le (fun h hh => ⟨hh.1, ?_⟩) (Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨(memKs w).2 hw, ?_⟩))
    · show (LinearMap.proj i ∘ₗ νL) h = 0
      rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hh.2]; rfl
    · show νL w i = 0; exact hwi
  have := hsub hkN
  exact ⟨(memKs k).1 this.1, this.2⟩


/-- the graph-evaluation of a polynomial at `(e^t, e^{tb} q)` -/
def Fev (T : Trio m₁ m₂ m₃) (t : ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (q : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  evalZX (Complex.exp t, fun a => Complex.exp (t * (T.startOf a : ℂ)) * q a) f

theorem differentiable_Fev (t : ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Differentiable ℂ (Fev T t f) := by
  have hm : Differentiable ℂ (fun q : Idx m₁ m₂ m₃ → ℂ =>
      (fun o : ZX m₁ m₂ m₃ => Option.elim o (Complex.exp t) (fun a => Complex.exp (t * (T.startOf a : ℂ)) * q a))) := by
    rw [differentiable_pi]
    intro o
    rcases o with _ | a
    · exact differentiable_const _
    · exact (differentiable_apply a).const_mul _
  exact (differentiable_eval f).comp hm

set_option maxHeartbeats 800000 in
/-- **tangency at `y + w`** -/
theorem tan_point (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) {t : ℂ} {v w : Idx m₁ m₂ m₃ → ℂ}
    {i : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList i f) (hwi : H.nu t v w i = 0)
    (hv'E : v + FocalChart.projL i w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hv's : v + FocalChart.projL i w ∈ slice H t)
    (hp : H.p t (v + FocalChart.projL i w) i = H.p t v i + Fp H t i v (FocalChart.projL i w))
    (hFp : ∀ e ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), Fp H t i (v + FocalChart.projL i w) e = Fp H t i v e)
    {r : ℝ} (hr : 0 < r)
    (hvan : ∀ v'' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v'' - (v + FocalChart.projL i w)‖ < r →
      Fev T t f (H.y t v'') = 0)
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : H.nu t v k i = 0) :
    tanSum f i (Complex.exp t, fun a => Complex.exp (t * (T.startOf a : ℂ)) * (H.y t v + w) a)
      (fun a => Complex.exp (t * (T.startOf a : ℂ)) * k a) = 0 := by
  classical
  set v' := v + FocalChart.projL i w
  set sh : Idx m₁ m₂ m₃ → ℂ := fun a => Complex.exp (t * (T.startOf a : ℂ))
  set x := H.y t v + w
  set d := FocalChart.projL i k
  have hdE : d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projL_mem_E hn i k
  have hpv' : DifferentiableAt ℂ (fun u => H.p t u) v' := differentiableAt_p hH hv's
  set τg := tg H t v' d
  -- (1) the tangency sum is a line derivative of `Fev`
  have h1 : HasDerivAt (fun s : ℂ => Fev T t f (x + s • k))
      (tanSum f i (Complex.exp t, fun a => sh a * x a) (fun a => sh a * k a)) 0 := by
    have h := hasDerivAt_eval_line f (fun o => Option.elim o (Complex.exp t) (fun a => sh a * x a))
      (fun o => Option.elim o 0 (fun a => sh a * k a))
    have e1 : (fun s : ℂ => eval ((fun o => Option.elim o (Complex.exp t) (fun a => sh a * x a)) +
        s • (fun o => Option.elim o 0 (fun a => sh a * k a))) f) = fun s => Fev T t f (x + s • k) := by
      funext s
      have hpt : ((fun o => Option.elim o (Complex.exp t) (fun a => sh a * x a)) +
          s • (fun o => Option.elim o 0 (fun a => sh a * k a)) : ZX m₁ m₂ m₃ → ℂ) =
          fun o => Option.elim o (Complex.exp t) (fun a => sh a * (x + s • k) a) := by
        funext o
        rcases o with _ | a
        · simp
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Option.elim]; ring
      simp only [Fev, evalZX]
      rw [hpt]
    rw [e1] at h
    refine h.congr_deriv ?_
    rw [Fintype.sum_option]
    simp only [Option.elim, mul_zero, zero_add]
    rw [tanSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => listOf a = i)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun a => ¬ listOf a = i) fun a ha => by
      rw [pderiv_eq_zero_of_onlyList hf (Finset.mem_filter.1 ha).2, map_zero, zero_mul], add_zero]
    rfl
  -- (2) the same function as along the tangent line of the graph at `v'`
  have hlist : ∀ s : ℂ, Fev T t f (x + s • k) = Fev T t f (H.y t v' + s • τg) := by
    intro s
    refine evalZX_congr_list hf _ fun a ha => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hx : x a = H.y t v' a := (y_list_eq hwi hp a ha).symm
    have hka : k a = τg a := by
      show k a = tg H t v' d a
      rw [tg_list t v' d ha, ← fderiv_comp_apply hpv' i d]
      show k a = d a + t * (Fp H t i v' d * eVec i a)
      rw [hFp d hdE]
      have hν : listSum i k = t * Fp H t i v d := by
        have h0 : listSum i k + t * -(Fp H t i v d) = 0 := hk
        linear_combination h0
      simp only [d, FocalChart.projL, ha, if_true]
      rw [hν]; ring
    rw [hx, hka]
  -- (3) derivative along the line equals derivative along the graph curve
  have hF := (differentiable_Fev (T := T) t f (H.y t v')).hasFDerivAt
  have hline : HasDerivAt (fun s : ℂ => H.y t v' + s • τg) τg 0 := hasDerivAt_line _ _
  have h2 := hF.comp_hasDerivAt_of_eq (0 : ℂ) hline (by simp)
  have hcurve : HasDerivAt (fun s : ℂ => H.y t (v' + s • d)) τg 0 := by
    have := (hasFDerivAt_y hpv').comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_line v' d) (by simp)
    exact this
  have h3 := hF.comp_hasDerivAt_of_eq (0 : ℂ) hcurve (by simp)
  have hzero : (fun s : ℂ => Fev T t f (H.y t (v' + s • d))) =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : Tendsto (fun s : ℂ => v' + s • d) (𝓝 0) (𝓝 v') := by
      have := (hasDerivAt_line v' d).continuousAt.tendsto; simpa using this
    have hball : ∀ᶠ u in 𝓝 v', ‖u - v'‖ < r := by
      have := Metric.ball_mem_nhds v' hr
      filter_upwards [this] with u hu; rwa [Metric.mem_ball, dist_eq_norm] at hu
    filter_upwards [hc.eventually hball] with s hs
    exact hvan _ (Submodule.add_mem _ hv'E (Submodule.smul_mem _ s hdE)) hs
  have h4 := h3.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hzero)
  have h5 : HasDerivAt (fun s : ℂ => Fev T t f (x + s • k)) (fderiv ℂ (Fev T t f) (H.y t v') τg) 0 := by
    have : (fun s : ℂ => Fev T t f (x + s • k)) = fun s => Fev T t f (H.y t v' + s • τg) := funext hlist
    rw [this]; exact h2
  rw [h1.unique h5]
  exact h4

end S3Q
