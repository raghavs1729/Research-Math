import P.S45.BranchLibChain
import P.S45.Chart4Inputs

/-!
# S45/BranchLibDeriv — derivative compatibility of branches: `BranchDeriv`, corrected form, proved

**Statement finding.** `BranchDeriv m₁ m₂ m₃ Dx` (`Chart4Inputs`) is stated for an arbitrary family `Dx` of
derivations of `K̄`; it is false as soon as `Idx` is nonempty: for `Dx = 0` and `r = x_a` (in every family), the
derivative compatibility `SpecDeriv` asks `∂_a (branch of x_a) = 0`, while it is `1`. The corrected form
`BranchDerivP` adds the hypothesis `PdExt Dx` (the `Dx a` extend `∂/∂x_a`), which every consumer has.

Proof of `branchDerivP`. For each `g = f₀ i` a polynomial `p_i` over `ℂ[z,x]` with `p_i(g) = 0`, `p_i'(g) ≠ 0`
(cleared minimal polynomial, separable in characteristic zero). The enlarged family is `f₀` followed by the
`w_i = p_i'(f₀ i)⁻¹`. Closure under `Dx a`: `Dx a (f₀ i) = −w_i Σ_o (∂_{z,x} p_i)(f₀ i) Dx a (x_o)` (chain rule
applied to `p_i(f₀ i) = 0`), `Dx a w_i = −w_i² Dx a (p_i'(f₀ i))`. Derivative compatibility for every
specialization of the enlarged family: the `x_a`-derivative of the branch of `P(z, x, f)` is
`Σ_j (∂_j P)(·) · (derivative of the branch of the j-th generator)` (chain rule along a line), and for each generator
the derivative of its branch is the value of `Dx a` of it: differentiate the relations `p_i(z, x, f₀ i) = 0` and
`p_i'(f₀ i) w_i = 1` at the point and compare with `Dx a` applied to the same relations; the coefficient in front of
the unknown difference is the value of `p_i'(f₀ i)`, nonzero because its inverse lies in the family.
-/

open MvPolynomial Topology

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Rp" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- **derivative compatibility, corrected form** (`BranchDeriv` under `PdExt Dx`) -/
def BranchDerivP (m₁ m₂ m₃ : ℕ) : Prop :=
  ∀ Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃), PdExt Dx → BranchDeriv m₁ m₂ m₃ Dx

theorem gco_eq (o : ZX m₁ m₂ m₃) : (gco o : 𝕂) = algebraMap Rp 𝕂 (X o) := by
  rw [IsScalarTower.algebraMap_apply Rp (Kzx m₁ m₂ m₃) 𝕂]; rfl

theorem aeval_gco (c : Rp) : aeval (gco : ZX m₁ m₂ m₃ → 𝕂) c = algebraMap Rp 𝕂 c := by
  have : (aeval (gco : ZX m₁ m₂ m₃ → 𝕂) : Rp →ₐ[ℂ] 𝕂) = IsScalarTower.toAlgHom ℂ Rp 𝕂 := by
    ext o; simp [gco_eq]
  rw [this]; rfl

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃}

theorem evK_rename_inl (f : Fin k → 𝕂) (c : Rp) : evK f (rename Sum.inl c) = algebraMap Rp 𝕂 c := by
  rw [evK, aeval_rename, Sum.elim_comp_inl, aeval_gco]

theorem poly_mem (f : Fin k → 𝕂) (c : Rp) : algebraMap Rp 𝕂 c ∈ specAlg f := by
  rw [← evK_rename_inl f c]; exact evK_mem f _

theorem evK_toMv (f : Fin k → 𝕂) (p : Polynomial Rp) (j : Fin k) :
    evK f (toMv p j) = Polynomial.aeval (f j) p := by
  rw [evK, aeval_toMv, Sum.elim_comp_inl, Sum.elim_inr, Polynomial.aeval_def]
  congr 1
  exact RingHom.ext fun c => aeval_gco c

theorem dx_gco {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) (o : ZX m₁ m₂ m₃) :
    Dx a (gco o) = algebraMap Rp 𝕂 (pderiv (some a) (X o)) := by
  have h := hDx a (X o)
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
  rw [gco_eq]; exact h

/-- a polynomial with a simple root at `y` -/
theorem exists_sep (y : 𝕂) : ∃ p : Polynomial Rp, Polynomial.aeval y p = 0 ∧
    Polynomial.aeval y (Polynomial.derivative p) ≠ 0 := by
  have hint : IsIntegral (Kzx m₁ m₂ m₃) y := Algebra.IsIntegral.isIntegral y
  have hsep := (minpoly.irreducible hint).separable
  obtain ⟨b, hb, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Rp) (minpoly (Kzx m₁ m₂ m₃) y)
  set p := IsLocalization.integerNormalization (nonZeroDivisors Rp) (minpoly (Kzx m₁ m₂ m₃) y)
  have hp' : p.map (algebraMap Rp (Kzx m₁ m₂ m₃)) =
      Polynomial.C (algebraMap Rp (Kzx m₁ m₂ m₃) b) * minpoly (Kzx m₁ m₂ m₃) y := by
    rw [hp, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hb0 : algebraMap Rp 𝕂 b ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply Rp (Kzx m₁ m₂ m₃) 𝕂]
    exact (map_ne_zero _).2 fun h => nonZeroDivisors.ne_zero hb
      (IsFractionRing.injective Rp (Kzx m₁ m₂ m₃) (h.trans (map_zero _).symm))
  have hC : Polynomial.aeval y (Polynomial.C (algebraMap Rp (Kzx m₁ m₂ m₃) b)) = algebraMap Rp 𝕂 b := by
    rw [Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
  refine ⟨p, ?_, ?_⟩
  · rw [← Polynomial.aeval_map_algebraMap (Kzx m₁ m₂ m₃), hp', map_mul, minpoly.aeval, mul_zero]
  · rw [← Polynomial.aeval_map_algebraMap (Kzx m₁ m₂ m₃), ← Polynomial.derivative_map, hp',
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, map_mul, hC]
    exact mul_ne_zero hb0 (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _))

/-! ### The analytic side: derivatives of branches of polynomial expressions -/

namespace SpecD

variable (Sp : Spec f)

/-- the point `(q, F(q))` -/
def pt (q : ZX m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ ⊕ Fin k → ℂ := Sum.elim q fun i => Sp.F i q

/-- the derivatives of the coordinates of `pt` in direction `x_a` -/
def dpt (a : Idx m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ ⊕ Fin k → ℂ :=
  Sum.elim (Pi.single (some a) 1) fun i => pdx a (Sp.F i) p

theorem fn_eq {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) (P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin k) ℂ) :
    Sp.fn (evK f P) (evK_mem f P) =ᶠ[𝓝 p] fun q => eval (pt Sp q) P := by
  filter_upwards [Sp.isOpen.mem_nhds hp] with q hq
  simp only [Spec.fn, dif_pos hq]
  exact Sp.val_evK hq P (evK_mem f P)

theorem differentiableAt_pt {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) : DifferentiableAt ℂ (pt Sp) p := by
  refine differentiableAt_pi.2 fun j => ?_
  rcases j with o | i
  · exact differentiableAt_apply o p
  · exact (Sp.diff i).differentiableAt (Sp.isOpen.mem_nhds hp)

theorem differentiableAt_fn {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) (P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin k) ℂ) :
    DifferentiableAt ℂ (Sp.fn (evK f P) (evK_mem f P)) p := by
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (fn_eq Sp hp P)
  exact (((AlgBranch.contDiff_eval P (n := 1)).differentiable one_ne_zero) _).comp p (differentiableAt_pt Sp hp)

theorem pdx_fn {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) (a : Idx m₁ m₂ m₃) (P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin k) ℂ) :
    pdx a (Sp.fn (evK f P) (evK_mem f P)) p = ∑ j, eval (pt Sp p) (pderiv j P) * dpt Sp a p j := by
  set e : ZX m₁ m₂ m₃ → ℂ := Pi.single (some a) 1
  set ℓ : ℂ → ZX m₁ m₂ m₃ → ℂ := fun s => p + s • e
  have hℓ : ∀ s, HasDerivAt ℓ e s := fun s => by
    have := ((hasDerivAt_id s).smul_const e).const_add p
    simp only [id, one_smul] at this
    exact this
  have hℓ0 : ℓ 0 = p := by simp [ℓ]
  have hg := (fn_eq Sp hp P)
  have hgd : DifferentiableAt ℂ (fun q => eval (pt Sp q) P) p :=
    (((AlgBranch.contDiff_eval P (n := 1)).differentiable one_ne_zero) _).comp p (differentiableAt_pt Sp hp)
  rw [pdx, hg.fderiv_eq]
  have h1 : HasDerivAt (fun s => eval (pt Sp (ℓ s)) P) (fderiv ℂ (fun q => eval (pt Sp q) P) p e) 0 :=
    hgd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hℓ 0) hℓ0.symm
  have hy : ∀ j, HasDerivAt (fun s => pt Sp (ℓ s) j) (dpt Sp a p j) 0 := fun j => by
    rcases j with o | i
    · exact hasDerivAt_pi.1 (hℓ 0) o
    · exact ((Sp.diff i).differentiableAt (Sp.isOpen.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hℓ 0) hℓ0.symm
  have h2 := hasDerivAt_eval P (y := fun s => pt Sp (ℓ s)) hy
  rw [hℓ0] at h2
  exact h1.unique h2

end SpecD

/-! ### The enlarged family -/

theorem castAdd_ne_natAdd {n : ℕ} (i i' : Fin n) : Fin.castAdd n i ≠ Fin.natAdd n i' := fun h => by
  have := congrArg Fin.val h; simp at this; omega

theorem sum_inr_toMv {A : Type*} [AddCommMonoid A] (j : Fin k) (p : Polynomial Rp) (g : MvPolynomial
    (ZX m₁ m₂ m₃ ⊕ Fin k) ℂ → Fin k → A) (hg : ∀ j', g 0 j' = 0) :
    ∑ j', g (pderiv (Sum.inr j') (toMv p j)) j' = g (toMv (Polynomial.derivative p) j) j := by
  classical
  rw [Finset.sum_eq_single j (fun j' _ hj => by rw [pderiv_toMv, ite_eq_right_iff.2 (fun h => absurd h hj), hg]) (by simp), pderiv_toMv, if_pos rfl]

/-- **derivative compatibility, corrected form, proved** -/
theorem branchDerivP : BranchDerivP m₁ m₂ m₃ := by
  classical
  intro Dx hDx k₀ f₀
  choose p hp0 hp1 using fun i => exists_sep (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (f₀ i)
  set u : Fin k₀ → 𝕂 := fun i => Polynomial.aeval (f₀ i) (Polynomial.derivative (p i))
  set f : Fin (k₀ + k₀) → 𝕂 := Fin.append f₀ fun i => (u i)⁻¹
  have hfc : ∀ i, f (Fin.castAdd k₀ i) = f₀ i := fun i => Fin.append_left _ _ i
  have hfn : ∀ i, f (Fin.natAdd k₀ i) = (u i)⁻¹ := fun i => Fin.append_right _ _ i
  set Pc : Fin k₀ → MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin (k₀ + k₀)) ℂ := fun i => toMv (p i) (Fin.castAdd k₀ i)
  set Uc : Fin k₀ → MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin (k₀ + k₀)) ℂ :=
    fun i => toMv (Polynomial.derivative (p i)) (Fin.castAdd k₀ i)
  set Pw : Fin k₀ → MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin (k₀ + k₀)) ℂ := fun i => Uc i * X (Sum.inr (Fin.natAdd k₀ i)) - 1
  have hPc : ∀ i, evK f (Pc i) = 0 := fun i => by simp only [Pc, evK_toMv, hfc]; exact hp0 i
  have hUc : ∀ i, evK f (Uc i) = u i := fun i => by simp only [Uc, evK_toMv, hfc]; rfl
  have hPw : ∀ i, evK f (Pw i) = 0 := fun i => by
    simp only [Pw, map_sub, map_mul, hUc, evK, aeval_X, Sum.elim_inr, hfn, map_one]
    rw [mul_inv_cancel₀ (hp1 i), sub_self]
  have hgen : ∀ j, Sum.elim gco f j ∈ specAlg f := fun j => by
    rcases j with o | i
    · exact gco_mem f o
    · exact f_mem f i
  -- the chain rule in `K̄`
  have hch : ∀ a P, Dx a (evK f P) = ∑ j, evK f (pderiv j P) * Dx a (Sum.elim gco f j) := fun a P =>
    deriv_aeval (Dx a) _ P
  have hgco : ∀ a o, Dx a (gco o) ∈ specAlg f := fun a o => by rw [dx_gco hDx]; exact poly_mem f _
  -- derivatives of the generators lie in the subalgebra
  have hdc : ∀ a i, Dx a (f₀ i) =
      -(u i)⁻¹ * ∑ o, evK f (pderiv (Sum.inl o) (Pc i)) * Dx a (gco o) := fun a i => by
    have h := hch a (Pc i)
    rw [hPc, map_zero, Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [sum_inr_toMv (Fin.castAdd k₀ i) (p i) (fun Q j' => evK f Q * Dx a (f j')) (by simp), hfc] at h
    have h2 : evK f (Uc i) * Dx a (f₀ i) = -∑ o, evK f (pderiv (Sum.inl o) (Pc i)) * Dx a (gco o) :=
      eq_neg_of_add_eq_zero_right h.symm
    rw [hUc] at h2
    calc Dx a (f₀ i) = (u i)⁻¹ * (u i * Dx a (f₀ i)) := by rw [← mul_assoc, inv_mul_cancel₀ (hp1 i), one_mul]
      _ = _ := by rw [h2]; ring
  have hmc : ∀ a i, Dx a (f₀ i) ∈ specAlg f := fun a i => by
    rw [hdc]
    refine mul_mem (neg_mem ?_) (Subalgebra.sum_mem _ fun o _ => mul_mem (evK_mem f _) (hgco a o))
    rw [← hfn]; exact f_mem f _
  have hdu : ∀ a i, Dx a (u i) ∈ specAlg f := fun a i => by
    rw [← hUc, hch, Fintype.sum_sum_type]
    refine add_mem (Subalgebra.sum_mem _ fun o _ => mul_mem (evK_mem f _) (hgco a o)) ?_
    simp only [Sum.elim_inr]
    rw [sum_inr_toMv (Fin.castAdd k₀ i) _ (fun Q j' => evK f Q * Dx a (f j')) (by simp), hfc]
    exact mul_mem (evK_mem f _) (hmc a i)
  have hmn : ∀ a i, Dx a ((u i)⁻¹) ∈ specAlg f := fun a i => by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    refine mul_mem (neg_mem (pow_mem ?_ 2)) (hdu a i)
    rw [← hfn]; exact f_mem f _
  have hdgen : ∀ a j, Dx a (Sum.elim gco f j) ∈ specAlg f := fun a j => by
    rcases j with o | j
    · exact hgco a o
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Sum.elim_inr, hfc]; exact hmc a i
      · simp only [Sum.elim_inr, hfn]; exact hmn a i
  have hcl : DxClosed f Dx := by
    intro a r hr
    obtain ⟨P, rfl⟩ := hr
    change Dx a (evK f P) ∈ specAlg f
    rw [hch]
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (evK_mem f _) (hdgen a j)
  refine ⟨k₀ + k₀, f, ?_, hcl, fun U hU hne => ?_⟩
  · rintro _ ⟨P, rfl⟩
    refine ⟨rename (Sum.map id (Fin.castAdd k₀)) P, ?_⟩
    show evK f _ = evK f₀ P
    have : Sum.elim gco f ∘ Sum.map id (Fin.castAdd k₀) = Sum.elim gco f₀ := by
      funext j
      rcases j with o | i
      · rfl
      · exact hfc i
    rw [evK, evK, aeval_rename, this]
  obtain ⟨Sp, hSp⟩ := exists_spec f hU hne
  refine ⟨Sp, hSp, ?_⟩
  -- derivative compatibility for every specialization
  have hval_poly : ∀ q (hq : q ∈ Sp.V) (c : Rp), Sp.val hq (algebraMap Rp 𝕂 c) (poly_mem f c) = eval q c := by
    intro q hq c
    rw [Sp.val_congr hq (evK_rename_inl f c).symm _ (evK_mem f _), Sp.val_evK]
    show eval (Sum.elim q _) (rename Sum.inl c) = _
    rw [eval_rename, Sum.elim_comp_inl]
  have hvalgen : ∀ q (hq : q ∈ Sp.V) a o,
      Sp.val hq (Dx a (gco o)) (hgco a o) = (Pi.single (some a) 1 : ZX m₁ m₂ m₃ → ℂ) o := by
    intro q hq a o
    rw [Sp.val_congr hq (dx_gco hDx a o) _ (poly_mem f _), hval_poly, pderiv_X]
    by_cases h : o = some a
    · subst h; simp
    · simp [h]
  -- the basic identity: for a relation `P`, the differences `δ` satisfy a linear equation
  have hrel : ∀ q (hq : q ∈ Sp.V) a (P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin (k₀ + k₀)) ℂ), evK f P = 0 →
      ∑ j', eval (SpecD.pt Sp q) (pderiv (Sum.inr j') P) *
        (pdx a (Sp.F j') q - Sp.val hq (Dx a (f j')) (hdgen a (Sum.inr j'))) = 0 := by
    intro q hq a P hP
    have h1 : pdx a (Sp.fn (evK f P) (evK_mem f P)) q = 0 := by
      have : Sp.fn (evK f P) (evK_mem f P) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [Sp.isOpen.mem_nhds hq] with q' hq'
        simp only [Spec.fn, dif_pos hq']
        rw [Sp.val_congr hq' hP _ (zero_mem _), Sp.val_zero]
      rw [pdx, this.fderiv_eq, fderiv_const_apply]; rfl
    rw [SpecD.pdx_fn Sp hq a P, Fintype.sum_sum_type] at h1
    have hmem : ∑ j, evK f (pderiv j P) * Dx a (Sum.elim gco f j) ∈ specAlg f :=
      Subalgebra.sum_mem _ fun j _ => mul_mem (evK_mem f _) (hdgen a j)
    have h0 : ∑ j, evK f (pderiv j P) * Dx a (Sum.elim gco f j) = 0 := by rw [← hch, hP, map_zero]
    have h2 := Sp.val_congr hq h0 hmem (zero_mem _)
    rw [Sp.val_zero,
      Sp.val_sum hq _ _ (fun j => mul_mem (evK_mem f _) (hdgen a j)), Fintype.sum_sum_type] at h2
    simp only [Sp.val_mul hq _ _ (evK_mem f _) (hdgen a _), Sp.val_evK] at h2
    have e1 : ∀ o, eval (SpecD.pt Sp q) (pderiv (Sum.inl o) P) * SpecD.dpt Sp a q (Sum.inl o) =
        Sp.ev q (pderiv (Sum.inl o) P) * Sp.val hq (Dx a (Sum.elim gco f (Sum.inl o))) (hdgen a (Sum.inl o)) :=
      fun o => by
        simp only [SpecD.dpt, Sum.elim_inl]
        rw [Sp.val_congr hq rfl _ (hgco a o), hvalgen q hq a o]
        rfl
    simp only [e1] at h1
    have e2 : ∀ j' : Fin (k₀ + k₀), Sp.ev q (pderiv (Sum.inr j') P) *
        Sp.val hq (Dx a (Sum.elim gco f (Sum.inr j'))) (hdgen a (Sum.inr j')) =
        eval (SpecD.pt Sp q) (pderiv (Sum.inr j') P) * Sp.val hq (Dx a (f j')) (hdgen a (Sum.inr j')) := fun j' => rfl
    simp only [e2] at h2
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e3 : ∀ j' : Fin (k₀ + k₀), SpecD.dpt Sp a q (Sum.inr j') = pdx a (Sp.F j') q := fun j' => rfl
    simp only [e3] at h1
    linear_combination h1 - h2
  have hval_u : ∀ q (hq : q ∈ Sp.V) i, eval (SpecD.pt Sp q) (Uc i) ≠ 0 := by
    intro q hq i
    have h1 := Sp.val_evK hq (Uc i) (evK_mem f _)
    have h2 := Sp.val_ne_zero_of_inv hq (u i) (by rw [← hUc]; exact evK_mem f _) (hp1 i)
      (by rw [← hfn]; exact f_mem f _)
    rw [Sp.val_congr hq (hUc i) _ (by rw [← hUc]; exact evK_mem f _)] at h1
    rw [h1] at h2
    exact h2
  have hδc : ∀ q (hq : q ∈ Sp.V) a i, pdx a (Sp.F (Fin.castAdd k₀ i)) q =
      Sp.val hq (Dx a (f (Fin.castAdd k₀ i))) (hdgen a (Sum.inr _)) := by
    intro q hq a i
    have h := hrel q hq a (Pc i) (hPc i)
    rw [sum_inr_toMv (Fin.castAdd k₀ i) (p i) (fun Q j' => eval (SpecD.pt Sp q) Q *
      (pdx a (Sp.F j') q - Sp.val hq (Dx a (f j')) (hdgen a (Sum.inr j')))) (by simp)] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (hval_u q hq i))
  have hpd : ∀ i i', pderiv (Sum.inr (Fin.natAdd k₀ i')) (Pw i) = if i' = i then Uc i else 0 := by
    intro i i'
    simp only [Pw, map_sub, pderiv_mul, pderiv_one, sub_zero, Uc, pderiv_toMv,
      if_neg (castAdd_ne_natAdd i i').symm, zero_mul, zero_add]
    by_cases h : i' = i
    · subst h; rw [pderiv_X_self, mul_one, if_pos rfl]
    · rw [pderiv_X_of_ne (by simpa using Ne.symm h), mul_zero, if_neg h]
  have hδn : ∀ q (hq : q ∈ Sp.V) a i, pdx a (Sp.F (Fin.natAdd k₀ i)) q =
      Sp.val hq (Dx a (f (Fin.natAdd k₀ i))) (hdgen a (Sum.inr _)) := by
    intro q hq a i
    have h := hrel q hq a (Pw i) (hPw i)
    rw [Fin.sum_univ_add, Finset.sum_eq_zero (fun i' _ => by rw [hδc q hq a i', sub_self, mul_zero]), zero_add,
      Finset.sum_eq_single i (fun i' _ hi => by rw [hpd, if_neg hi, map_zero, zero_mul]) (by simp), hpd,
      if_pos rfl] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (hval_u q hq i))
  have hδ : ∀ q (hq : q ∈ Sp.V) a j, SpecD.dpt Sp a q j = Sp.val hq (Dx a (Sum.elim gco f j)) (hdgen a j) := by
    intro q hq a j
    rcases j with o | j
    · exact (hvalgen q hq a o).symm
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · exact hδc q hq a i
      · exact hδn q hq a i
  intro r hr
  obtain ⟨P, hPr⟩ := (AlgHom.mem_range _).1 hr
  subst hPr
  refine ⟨fun q hq => (SpecD.differentiableAt_fn Sp hq P).differentiableWithinAt, fun a hdr q hq => ?_⟩
  have hmem : ∑ j, evK f (pderiv j P) * Dx a (Sum.elim gco f j) ∈ specAlg f :=
    Subalgebra.sum_mem _ fun j _ => mul_mem (evK_mem f _) (hdgen a j)
  rw [SpecD.pdx_fn Sp hq a P, Sp.val_congr hq (hch a P) hdr hmem,
    Sp.val_sum hq _ _ (fun j => mul_mem (evK_mem f _) (hdgen a j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Sp.val_mul hq _ _ (evK_mem f _) (hdgen a j), Sp.val_evK, hδ q hq a j]
  rfl

end BranchLib

end S45

end Circle

namespace Circle

namespace S45

namespace BranchLib

/-- **the statement finding, checked**: `BranchDeriv` fails for `Dx = 0` as soon as `Idx` is nonempty -/
theorem not_branchDeriv_zero {m₁ m₂ m₃ : ℕ} (a : Idx m₁ m₂ m₃) : ¬ BranchDeriv m₁ m₂ m₃ (fun _ => 0) := by
  intro h
  obtain ⟨k, f, -, -, hS⟩ := h 0 Fin.elim0
  obtain ⟨Sp, -, hSD⟩ := hS Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨p, hp⟩ := Sp.nonempty
  have h1 := (hSD _ (gco_mem f (some a))).2 a (zero_mem _) p hp
  have h2 : Sp.fn (gco (some a)) (gco_mem f (some a)) =ᶠ[𝓝 p] fun q => q (some a) := by
    filter_upwards [Sp.isOpen.mem_nhds hp] with q hq
    simp only [Spec.fn, dif_pos hq]
    exact Sp.val_gco hq _ _
  rw [Sp.val_congr hp (Derivation.zero_apply _) _ (zero_mem _), Sp.val_zero, pdx, h2.fderiv_eq] at h1
  have h3 : fderiv ℂ (fun q : ZX m₁ m₂ m₃ → ℂ => q (some a)) p = ContinuousLinearMap.proj (some a) :=
    (hasFDerivAt_apply (some a) p).fderiv
  rw [h3] at h1
  simp at h1

end BranchLib

end S45

end Circle
