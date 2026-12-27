import P.S45.PoleOrder
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# S45/PolePoint — a simple point of `D = 0` in the `x_a`-direction; B4.9 "pole order ≤ 2" unconditionally

`exists_simple_point`: for `D ∈ ℂ[z,x]` irreducible and involving `x_a` there is `ξ ∈ K̄` with
`D(z, x_{≠a}, ξ) = 0`, `∂_a D(z, x_{≠a}, ξ) ≠ 0`, and `r(z, x_{≠a}, ξ) ≠ 0` whenever `D ∤ r`. Write
`D ∈ R[X]`, `R = ℂ[z, x_{≠a}]`, `X = x_a`; `D` is primitive (irreducible of positive degree), so it is irreducible
over `Frac R` (Gauss), hence separable; take a root `ξ` in `K̄`; a polynomial vanishing at `ξ` is divisible by `D`
over `Frac R`, hence over `R` (Gauss again).

`pole_order_le_two`: for `D` irreducible involving `x`, every extension `v` of the `D`-adic order and `f ≠ 0`,
`v(D² ∂_u ∂_w log f) ≤ 1`: the poles of `∂_u ∂_w log f` along `D` have order at most two (the first step of
B4.9, w2-a7.tex l.406–408).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable (m₁ m₂ m₃) in
/-- the other variables -/
abbrev Oth (a : Idx m₁ m₂ m₃) := {o : ZX m₁ m₂ m₃ // o ≠ some a}

variable (m₁ m₂ m₃) in
/-- `ℂ[z,x] ≅ ℂ[z, x_{≠a}][x_a]` -/
def eqA (a : Idx m₁ m₂ m₃) :
    MvPolynomial (ZX m₁ m₂ m₃) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) :=
  (renameEquiv ℂ (Equiv.optionSubtypeNe (some a)).symm).trans
    (optionEquivLeft ℂ (Oth m₁ m₂ m₃ a))

theorem eqA_X_a (a : Idx m₁ m₂ m₃) : eqA m₁ m₂ m₃ a (X (some a)) = Polynomial.X := by
  simp [eqA]

theorem eqA_X_ne {a : Idx m₁ m₂ m₃} {o : ZX m₁ m₂ m₃} (h : o ≠ some a) :
    eqA m₁ m₂ m₃ a (X o) = Polynomial.C (X ⟨o, h⟩) := by
  simp [eqA, Equiv.optionSubtypeNe_symm_of_ne h]

theorem eqA_C (a : Idx m₁ m₂ m₃) (c : ℂ) : eqA m₁ m₂ m₃ a (C c) = Polynomial.C (C c) := by
  simp [eqA]

variable (m₁ m₂ m₃) in
/-- evaluation of the other variables at `z̄, x̄` -/
def phiR (a : Idx m₁ m₂ m₃) : MvPolynomial (Oth m₁ m₂ m₃ a) ℂ →+* 𝕂 :=
  eval₂Hom (algebraMap ℂ 𝕂) fun o => Option.elim o.1 (zBar m₁ m₂ m₃) xBar

theorem phiR_eq (a : Idx m₁ m₂ m₃) :
    phiR m₁ m₂ m₃ a = pb.comp (rename (Subtype.val : Oth m₁ m₂ m₃ a → ZX m₁ m₂ m₃)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
  · simp only [phiR, coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, pb_C]
  · obtain ⟨o, ho⟩ := o
    cases o with
    | none => simp only [phiR, coe_eval₂Hom, eval₂_X, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]; rfl
    | some b => simp only [phiR, coe_eval₂Hom, eval₂_X, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]; rfl

theorem phiR_injective (a : Idx m₁ m₂ m₃) : Function.Injective (phiR m₁ m₂ m₃ a) := by
  rw [phiR_eq]
  exact pb_injective.comp (rename_injective _ Subtype.val_injective)

/-- evaluation at `x_a = ξ` through `ℂ[z, x_{≠a}][x_a]` -/
theorem evxi_eq (a : Idx m₁ m₂ m₃) (ξ : 𝕂) (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    evxi m₁ m₂ m₃ a ξ r = (eqA m₁ m₂ m₃ a r).eval₂ (phiR m₁ m₂ m₃ a) ξ := by
  have : evxi m₁ m₂ m₃ a ξ =
      (Polynomial.eval₂RingHom (phiR m₁ m₂ m₃ a) ξ).comp
        ((eqA m₁ m₂ m₃ a : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* Polynomial (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · show evxi m₁ m₂ m₃ a ξ (C c) = Polynomial.eval₂ (phiR m₁ m₂ m₃ a) ξ (eqA m₁ m₂ m₃ a (C c))
      rw [eqA_C, Polynomial.eval₂_C]; simp [evxi, phiR]
    · show evxi m₁ m₂ m₃ a ξ (X o) = Polynomial.eval₂ (phiR m₁ m₂ m₃ a) ξ (eqA m₁ m₂ m₃ a (X o))
      by_cases h : o = some a
      · rw [h, eqA_X_a, Polynomial.eval₂_X]; simp [evxi]
      · rw [eqA_X_ne h, Polynomial.eval₂_C]
        cases o with
        | none => simp [evxi, phiR]
        | some b =>
          have hb : b ≠ a := fun hb => h (by rw [hb])
          simp [evxi, phiR, hb]
  rw [this]; rfl

/-- `∂/∂x_a` is the derivative in `X` -/
theorem eqA_pderiv (a : Idx m₁ m₂ m₃) (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    eqA m₁ m₂ m₃ a (pderiv (some a) r) = Polynomial.derivative (eqA m₁ m₂ m₃ a r) := by
  classical
  induction r using MvPolynomial.induction_on with
  | C c => rw [pderiv_C, map_zero, eqA_C, Polynomial.derivative_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.derivative_add]
  | mul_X p o hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp, map_mul,
      Polynomial.derivative_mul]
    by_cases h : o = some a
    · rw [h, pderiv_X_self, map_one, eqA_X_a, Polynomial.derivative_X]; ring
    · rw [pderiv_X_of_ne h, map_zero, eqA_X_ne h, Polynomial.derivative_C]; ring

/-- `D` involving `x_a` has `∂_a D ≠ 0` -/
theorem pderiv_ne_zero_of_mem_vars {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {a : Idx m₁ m₂ m₃}
    (ha : some a ∈ D.vars) : pderiv (some a) D ≠ 0 := by
  classical
  obtain ⟨m, hm, hma⟩ := (mem_vars_iff_mem_support (some a)).1 ha
  have hm1 : 1 ≤ m (some a) := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hma)
  intro h0
  set m' : ZX m₁ m₂ m₃ →₀ ℕ := m - Finsupp.single (some a) 1 with hm'
  have h1 : (pderiv (some a) D).coeff m' = 0 := by rw [h0]; simp
  rw [coeff_pderiv] at h1
  have e : m' + Finsupp.single (some a) 1 = m := by
    ext o
    by_cases ho : o = some a
    · subst ho; simp [m']; omega
    · simp [m', Ne.symm ho]
  have e1 : m' (some a) + 1 = m (some a) := by simp [m']; omega
  rw [e] at h1
  have e2 : ((m' (some a) : ℕ) : ℂ) + 1 ≠ 0 := by
    have : ((m' (some a) : ℕ) : ℂ) + 1 = ((m' (some a) + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  exact (mem_support_iff.1 hm) ((mul_eq_zero.1 h1).resolve_right e2)

variable (m₁ m₂ m₃) in
/-- `Frac ℂ[z, x_{≠a}] → K̄` -/
def psiA (a : Idx m₁ m₂ m₃) : FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) →+* 𝕂 := IsFractionRing.lift (phiR_injective a)

theorem psiA_alg (a : Idx m₁ m₂ m₃) (x : MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) :
    psiA m₁ m₂ m₃ a (algebraMap _ (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ)) x) =
      phiR m₁ m₂ m₃ a x :=
  IsFractionRing.lift_algebraMap (phiR_injective a) x

/-- **a simple point** of `D = 0` in the `x_a`-direction -/
theorem exists_simple_point {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D)
    {a : Idx m₁ m₂ m₃} (ha : some a ∈ D.vars) :
    ∃ ξ : 𝕂, evxi m₁ m₂ m₃ a ξ D = 0 ∧ evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0 ∧
      ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0 := by
  classical
  have hPirr : Irreducible (eqA m₁ m₂ m₃ a D) :=
    (MulEquiv.irreducible_iff (eqA m₁ m₂ m₃ a).toRingEquiv.toMulEquiv).2 hD
  have hPdeg : (eqA m₁ m₂ m₃ a D).natDegree ≠ 0 := by
    intro h0
    have h1 : Polynomial.derivative (eqA m₁ m₂ m₃ a D) = 0 := Polynomial.derivative_of_natDegree_zero h0
    rw [← eqA_pderiv] at h1
    exact pderiv_ne_zero_of_mem_vars ha ((eqA m₁ m₂ m₃ a).injective (h1.trans (map_zero _).symm))
  have hPprim : (eqA m₁ m₂ m₃ a D).IsPrimitive := hPirr.isPrimitive hPdeg
  have hPL : Irreducible ((eqA m₁ m₂ m₃ a D).map (algebraMap (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ)))) :=
    (hPprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ))).1 hPirr
  have hev : ∀ (Q : Polynomial (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ)) (ξ : 𝕂),
      Q.eval₂ (phiR m₁ m₂ m₃ a) ξ = (Q.map (algebraMap (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ)))).eval₂ (psiA m₁ m₂ m₃ a) ξ := by
    intro Q ξ
    rw [Polynomial.eval₂_map]
    congr 1
    exact (RingHom.ext fun x => psiA_alg a x).symm
  have hdeg : ((eqA m₁ m₂ m₃ a D).map (algebraMap (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ)))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ)))]
    exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hPdeg))
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_eval₂_eq_zero (psiA m₁ m₂ m₃ a) ((eqA m₁ m₂ m₃ a D).map (algebraMap (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ)))) hdeg
  refine ⟨ξ, ?_, ?_, ?_⟩
  · rw [evxi_eq, hev]; exact hξ
  · rw [evxi_eq, eqA_pderiv, hev, ← Polynomial.derivative_map]
    exact hPL.separable.eval₂_derivative_ne_zero (psiA m₁ m₂ m₃ a) hξ
  · intro r hr h0
    rw [evxi_eq, hev] at h0
    apply hr
    have hPLdvd : (eqA m₁ m₂ m₃ a D).map (algebraMap (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ))) ∣ (eqA m₁ m₂ m₃ a r).map (algebraMap (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ) (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ))) := by
      by_contra hnd
      have _ : IsPrincipalIdealRing (Polynomial (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ))) :=
        EuclideanDomain.instIsPrincipalIdealRing
          (R := Polynomial (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ)))
      obtain ⟨u', v', huv⟩ := (Irreducible.coprime_iff_not_dvd hPL).2 hnd
      have := congrArg (Polynomial.eval₂ (psiA m₁ m₂ m₃ a) ξ) huv
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hξ, h0, mul_zero,
        mul_zero, add_zero, Polynomial.eval₂_one] at this
      exact zero_ne_one this
    have hdvd : eqA m₁ m₂ m₃ a D ∣ eqA m₁ m₂ m₃ a r := (hPprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (MvPolynomial (Oth m₁ m₂ m₃ a) ℂ))).2 hPLdvd
    have := map_dvd (eqA m₁ m₂ m₃ a).symm hdvd
    rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at this

/-- **B4.9, first piece**: the poles of `∂_u ∂_w log f` along an irreducible `D` involving `x` have order
at most two: `v(D² ∂_u ∂_w log f) ≤ 1` for every extension `v` of the `D`-adic order -/
theorem pole_order_le_two (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (hDx : PdExt Dx)
    {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D) (hDx' : ∃ a, some a ∈ D.vars)
    (v : Valuation 𝕂 Γq) (hv : IsPadicExt D v) {f : 𝕂} (hf : f ≠ 0) (u w : Idx m₁ m₂ m₃) :
    v (polyBar D ^ 2 * Dx u (Dx w f / f)) ≤ 1 := by
  obtain ⟨a, ha⟩ := hDx'
  obtain ⟨ξ, h1, h2, h3⟩ := exists_simple_point hD ha
  exact pole_order_le_two_of Dx hDx hD a ξ h1 h2 h3 v hv hf u w

/-- the product `M = ∏_{s∈Δ} ∂_u ∂_w log S_s` has a pole of order at most `2|Δ|` along `D` -/
theorem prod_pole_order_le (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (hDx : PdExt Dx)
    {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D) (hDx' : ∃ a, some a ∈ D.vars)
    (v : Valuation 𝕂 Γq) (hv : IsPadicExt D v) {ι : Type*} (Δ : Finset ι) (S : ι → 𝕂)
    (hS : ∀ s ∈ Δ, S s ≠ 0) (u w : Idx m₁ m₂ m₃) :
    v (polyBar D ^ (2 * Δ.card) * ∏ s ∈ Δ, Dx u (Dx w (S s) / S s)) ≤ 1 := by
  rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
  exact Finset.prod_le_one fun s hs => pole_order_le_two Dx hDx hD hDx' v hv (hS s hs) u w

end S45

end Circle
