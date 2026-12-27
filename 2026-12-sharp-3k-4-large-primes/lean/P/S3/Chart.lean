import P.S3.PhiZero
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The implicit function of the focal chart (B3.1 steps B, E)

* `piE y = y − e(u(y))`: the projection on `E` along the `e_l`; `y = piE y + t e(u(y)/t)`;
* `gfun ((t, v), p) = p + Φ(t, piE v, t p)`: the fixed-point form of the three representative
  equations;
* `exists_implicit`: at a base point `v₀ ∈ E` where the `J`-block is nonsingular and `Φ(0,·,0) = F`
  on `E`, mathlib's implicit function theorem gives `ψ(t, v)` near `(0, v₀)` with `gfun = 0`, and an
  open neighbourhood `U` of `((0,v₀), −F(v₀))` on which the `J`-block stays nonsingular, `∂_p gfun` is
  invertible and every zero of `gfun` lies on the graph of `ψ`.
-/

open Matrix MvPolynomial Circle Fuchs Filter Topology

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

/-- the list sums as a linear map -/
def uL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)

/-- `p ↦ e p` as a linear map -/
def eOfL : (Fin 3 → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) where
  toFun := eOf
  map_add' := eOf_add
  map_smul' := eOf_smul

/-- projection on `E` along the `e_l` -/
def piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.id - eOfL ∘ₗ uL)

theorem piE_apply (y : Idx m₁ m₂ m₃ → ℂ) : piE y = y - eOf (fun l => listSum l y) := rfl

theorem uL_apply (y : Idx m₁ m₂ m₃ → ℂ) : uL y = fun l => listSum l y := rfl

theorem listSum_eOf' (hn : Nonempty3 m₁ m₂ m₃) (p : Fin 3 → ℂ) (l : Fin 3) : listSum l (eOf p : Idx m₁ m₂ m₃ → ℂ) = p l :=
  listSum_eOf hn p l

theorem piE_mem (hn : Nonempty3 m₁ m₂ m₃) (y : Idx m₁ m₂ m₃ → ℂ) : piE y ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
  intro l
  rw [piE_apply, map_sub, listSum_eOf' hn, sub_self]

theorem piE_of_mem {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    piE v = v := by
  have : (fun l => listSum l v) = 0 := funext fun l => (Submodule.mem_iInf _).mp hv l
  rw [piE_apply, this]; simp [eOf]

theorem eq_piE_add {t : ℂ} (ht : t ≠ 0) (y : Idx m₁ m₂ m₃ → ℂ) :
    y = piE y + t • eOf (t⁻¹ • fun l => listSum l y) := by
  rw [← eOf_smul, smul_smul, mul_inv_cancel₀ ht, one_smul, piE_apply, sub_add_cancel]

/-! ### polynomial functions are smooth -/

theorem contDiff_eval {σ : Type*} [Fintype σ] (n : WithTop ℕ∞) (q : MvPolynomial σ ℂ) :
    ContDiff ℂ n (fun x : σ → ℂ => eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (contDiff_apply (𝕜 := ℂ) (F' := fun _ : σ => ℂ) i)

theorem contDiffAt_F (Rsp : SeparatedResponse m₁ m₂ m₃) (n : WithTop ℕ∞) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : ∀ l, eval v (Rsp.den l) ≠ 0) : ContDiffAt ℂ n (fun w l => Rsp.F l w) v := by
  rw [contDiffAt_pi]
  intro l
  exact ((contDiff_eval n _).contDiffAt).div ((contDiff_eval n _).contDiffAt) (hv l)

/-! ### the fixed-point map -/

variable {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J)

/-- `gfun ((t, v), p) = p + Φ(t, piE v, t p)` -/
def gfun (y : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ)) : Fin 3 → ℂ :=
  y.2 + Phi T hn y.1.1 (piE y.1.2) (y.1.1 • y.2) hJ

/-- the point of `(t, v, s)`-space attached to `y` -/
def tvs (y : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ)) : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) :=
  (y.1.1, piE y.1.2, y.1.1 • y.2)

theorem contDiff_tvs (n : WithTop ℕ∞) : ContDiff ℂ n (tvs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  unfold tvs
  refine (contDiff_fst.comp contDiff_fst).prodMk ((piE.contDiff.comp (contDiff_snd.comp contDiff_fst)).prodMk ?_)
  exact (contDiff_fst.comp contDiff_fst).smul contDiff_snd

theorem contDiffAt_gfun (n : WithTop ℕ∞) {y : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ)}
    (hy : (blkA J (Nm T hn y.1.1 (piE y.1.2) (y.1.1 • y.2))).det ≠ 0) :
    ContDiffAt ℂ n (gfun T hn hJ) y := by
  have h := ContDiffAt.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
    Phi T hn x.1 x.2.1 x.2.2 hJ) y (contDiffAt_Phi T hn hJ n (tvs y) hy) (contDiff_tvs n).contDiffAt
  exact contDiffAt_snd.add h

theorem continuous_det_tvs : Continuous (fun y : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) =>
    (blkA J (Nm T hn y.1.1 (piE y.1.2) (y.1.1 • y.2))).det) := by
  have h := Continuous.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
    (blkA J (Nm T hn x.1 x.2.1 x.2.2)).det) (continuous_blkA_det T hn J)
    (contDiff_tvs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 0).continuous
  exact h

/-- **the implicit function** -/
theorem exists_implicit (Fv : (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ) {v₀ : Idx m₁ m₂ m₃ → ℂ}
    (hv₀ : v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hA₀ : (blkA J (Nm T hn 0 v₀ 0)).det ≠ 0) (hΦ₀ : Phi T hn 0 v₀ 0 hJ = Fv v₀) :
    ∃ (ψ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ) (U : Set ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ))),
      IsOpen U ∧ (((0 : ℂ), v₀), -Fv v₀) ∈ U ∧
      (∀ y ∈ U, (blkA J (Nm T hn y.1.1 (piE y.1.2) (y.1.1 • y.2))).det ≠ 0) ∧
      (∀ y ∈ U, ((fderiv ℂ (gfun T hn hJ) y).comp
        (ContinuousLinearMap.inr ℂ (ℂ × (Idx m₁ m₂ m₃ → ℂ)) (Fin 3 → ℂ))).IsInvertible) ∧
      (∀ y ∈ U, gfun T hn hJ y = 0 → ψ y.1 = y.2) ∧
      ψ ((0 : ℂ), v₀) = -Fv v₀ ∧
      ∀ᶠ z in 𝓝 ((0 : ℂ), v₀), (z, ψ z) ∈ U ∧ gfun T hn hJ (z, ψ z) = 0 ∧ DifferentiableAt ℂ ψ z := by
  set u₀ : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) := (((0 : ℂ), v₀), -Fv v₀)
  have hA₀' : (blkA J (Nm T hn u₀.1.1 (piE u₀.1.2) (u₀.1.1 • u₀.2))).det ≠ 0 := by
    simpa [u₀, piE_of_mem hv₀] using hA₀
  have hcd : ContDiffAt ℂ 2 (gfun T hn hJ) u₀ := contDiffAt_gfun T hn hJ 2 hA₀'
  have hcd1 : ContDiffAt ℂ 1 (gfun T hn hJ) u₀ := hcd.of_le (by norm_num)
  have hg0 : gfun T hn hJ u₀ = 0 := by
    simp [gfun, u₀, piE_of_mem hv₀, hΦ₀]
  -- the partial derivative in `p` at the base point is the identity
  set inr := ContinuousLinearMap.inr ℂ (ℂ × (Idx m₁ m₂ m₃ → ℂ)) (Fin 3 → ℂ)
  have hline : (fun p => gfun T hn hJ (((0 : ℂ), v₀), p)) = fun p => p + Fv v₀ := by
    funext p; simp [gfun, piE_of_mem hv₀, hΦ₀]
  have hder : (fderiv ℂ (gfun T hn hJ) u₀).comp inr = ContinuousLinearMap.id ℂ _ := by
    have h1 : HasFDerivAt (fun p => gfun T hn hJ (((0 : ℂ), v₀), p))
        ((fderiv ℂ (gfun T hn hJ) u₀).comp inr) (-Fv v₀) :=
      (hcd1.differentiableAt one_ne_zero).hasFDerivAt.comp (-Fv v₀)
        (hasFDerivAt_prodMk_right ((0 : ℂ), v₀) (-Fv v₀))
    rw [hline] at h1
    exact h1.unique ((hasFDerivAt_id _).add_const _)
  have hinv : ((fderiv ℂ (gfun T hn hJ) u₀).comp inr).IsInvertible := by
    rw [hder]; exact ⟨ContinuousLinearEquiv.refl ℂ _, rfl⟩
  set ψ := hcd1.implicitFunction one_ne_zero hinv
  refine ⟨ψ, ?_⟩
  -- the open set
  have hev : ∀ᶠ y in 𝓝 u₀, (blkA J (Nm T hn y.1.1 (piE y.1.2) (y.1.1 • y.2))).det ≠ 0 ∧
      ((fderiv ℂ (gfun T hn hJ) y).comp inr).IsInvertible ∧
      (gfun T hn hJ y = gfun T hn hJ u₀ ↔ ψ y.1 = y.2) := by
    refine ((continuous_det_tvs T hn).continuousAt.eventually_ne hA₀').and
      (Eventually.and ?_ (hcd1.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv))
    -- invertibility is open
    have hc : ContinuousAt (fun y => (fderiv ℂ (gfun T hn hJ) y).comp inr) u₀ := by
      have h2 : ContinuousAt (fderiv ℂ (gfun T hn hJ)) u₀ :=
        (hcd.fderiv_right (m := 0) (by norm_num)).continuousAt
      exact h2.clm_comp continuousAt_const
    have ho := ContinuousLinearEquiv.isOpen (𝕜 := ℂ) (E := Fin 3 → ℂ) (F := Fin 3 → ℂ)
    obtain ⟨e, he⟩ := hinv
    have hmem : (fderiv ℂ (gfun T hn hJ) u₀).comp inr ∈ Set.range
        ((↑) : ((Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ)) → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) := ⟨e, he⟩
    filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds hmem)] with y hy
    obtain ⟨e', he'⟩ := hy
    exact ⟨e', he'⟩
  obtain ⟨U, hUP, hUo, hu₀U⟩ := eventually_nhds_iff.mp hev
  refine ⟨U, hUo, hu₀U, fun y hy => (hUP y hy).1, fun y hy => (hUP y hy).2.1,
    fun y hy h => (hUP y hy).2.2.mp (by rw [h, hg0]), ?_, ?_⟩
  · exact hcd1.implicitFunction_apply_self one_ne_zero hinv
  · have hψ0 : ψ ((0 : ℂ), v₀) = -Fv v₀ := hcd1.implicitFunction_apply_self one_ne_zero hinv
    have hcψ : ContDiffAt ℂ 1 ψ ((0 : ℂ), v₀) := hcd1.contDiffAt_implicitFunction one_ne_zero hinv
    have hmapU : ∀ᶠ z in 𝓝 ((0 : ℂ), v₀), (z, ψ z) ∈ U := by
      have : ContinuousAt (fun z => (z, ψ z)) ((0 : ℂ), v₀) :=
        continuousAt_id.prodMk hcψ.continuousAt
      have hU' : U ∈ 𝓝 (((0 : ℂ), v₀), ψ ((0 : ℂ), v₀)) := by
        rw [hψ0]; exact hUo.mem_nhds hu₀U
      exact this.preimage_mem_nhds hU'
    filter_upwards [hmapU, hcd1.eventually_apply_implicitFunction one_ne_zero hinv,
      hcψ.eventually (by simp)] with z hz1 hz2 hz3
    exact ⟨hz1, by rw [hz2, hg0], hz3.differentiableAt one_ne_zero⟩

end S3
