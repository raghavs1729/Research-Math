import P.LibBundle.PuiseuxField
import P.S45.DistPuiseuxOne
import P.S45.Galois
import P.Curve.ConjEq
import P.Curve.DerivExt
import P.Poly.FracDerivation

/-!
# LibBundle/PuiseuxOne — `Circle.S45.PuiseuxAtOne`, proved

Embedding `ι : K̄ → Pfin L ⊆ HahnSeries ℚ L` over `ℂ(z,x)`, `z ↦ 1 + t`, `x_b ↦ x_b ∈ L = \overline{ℂ(x)}`
(the Puiseux field is algebraically closed, `isAlgClosed_Pfin`). `w` = order valuation pulled back: it extends
the `(z − 1)`-adic order (part (i)). The coefficientwise extension `dH δ_a` of `∂/∂x_a` agrees with `Dx a` on
`K̄` (uniqueness of derivations on the separable algebraic extension), so `w(∂_a f/f) ≤ 1`
(`valH_logDer_le`). Every other extension `v` is conjugate to `w` (`valuationConjugacy_eq`), and `Dx` commutes
with the conjugation (`pd_galois`).
-/

open HahnSeries Polynomial

noncomputable section

namespace LibBundle

open Circle

variable (m₁ m₂ m₃ : ℕ)

/-- `ℂ[x]` -/
abbrev Rx := MvPolynomial (Idx m₁ m₂ m₃) ℂ
/-- `L = \overline{ℂ(x)}` -/
abbrev Lx := AlgebraicClosure (FractionRing (Rx m₁ m₂ m₃))

/-- `x_b ∈ L` -/
def xL (b : Idx m₁ m₂ m₃) : Lx m₁ m₂ m₃ :=
  algebraMap (FractionRing (Rx m₁ m₂ m₃)) _ (algebraMap (Rx m₁ m₂ m₃) _ (MvPolynomial.X b))

/-- the polynomial part: `ℂ[z,x] → ℂ[x][t] → L((t))`, `z ↦ 1 + t` -/
def χ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* Polynomial (Rx m₁ m₂ m₃) :=
  (Polynomial.compRingHom (X + 1)).comp
    (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toAlgHom.toRingHom

theorem χ_apply (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    χ m₁ m₂ m₃ r = (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃) r).comp (X + 1) := rfl


/-- `ℂ[z,x] → L((t))` -/
def φ₀ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* LaurentSeries (Lx m₁ m₂ m₃) :=
  (HahnSeries.ofPowerSeries ℤ (Lx m₁ m₂ m₃)).comp ((Polynomial.coeToPowerSeries.ringHom).comp
    ((Polynomial.mapRingHom (algebraMap (Rx m₁ m₂ m₃) (Lx m₁ m₂ m₃))).comp (χ m₁ m₂ m₃)))

theorem φ₀_apply (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    φ₀ m₁ m₂ m₃ r = HahnSeries.ofPowerSeries ℤ (Lx m₁ m₂ m₃)
      ((((MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃) r).comp (X + 1)).map
        (algebraMap (Rx m₁ m₂ m₃) (Lx m₁ m₂ m₃)) : Polynomial (Lx m₁ m₂ m₃)) :
          PowerSeries (Lx m₁ m₂ m₃)) := rfl

theorem rx_lx_injective : Function.Injective (algebraMap (Rx m₁ m₂ m₃) (Lx m₁ m₂ m₃)) := by
  rw [IsScalarTower.algebraMap_eq (Rx m₁ m₂ m₃) (FractionRing (Rx m₁ m₂ m₃))]
  exact (algebraMap (FractionRing (Rx m₁ m₂ m₃)) _).injective.comp (IsFractionRing.injective _ _)

theorem χ_injective : Function.Injective (χ m₁ m₂ m₃) := by
  intro a b h
  apply (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).injective
  have h' : (Polynomial.taylor 1) ((MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)) a) =
      (Polynomial.taylor 1) ((MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)) b) := by
    simpa [χ_apply, Polynomial.taylor_apply] using h
  exact Polynomial.taylor_injective 1 h'

theorem φ₀_injective : Function.Injective (φ₀ m₁ m₂ m₃) := by
  intro a b h
  simp only [φ₀, RingHom.comp_apply] at h
  exact χ_injective m₁ m₂ m₃ (Polynomial.map_injective _ (rx_lx_injective m₁ m₂ m₃)
    (Polynomial.coe_injective (Lx m₁ m₂ m₃) (HahnSeries.ofPowerSeries_injective h)))

theorem φ₀_X_none : φ₀ m₁ m₂ m₃ (MvPolynomial.X none) = 1 + single 1 1 := by
  rw [φ₀_apply, MvPolynomial.optionEquivLeft_X_none, Polynomial.X_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one,
    map_add, HahnSeries.ofPowerSeries_X, RingHom.map_one, add_comm]

theorem φ₀_X_some (b : Idx m₁ m₂ m₃) :
    φ₀ m₁ m₂ m₃ (MvPolynomial.X (some b)) = single 0 (xL m₁ m₂ m₃ b) := by
  rw [φ₀_apply, MvPolynomial.optionEquivLeft_X_some, Polynomial.C_comp, Polynomial.map_C,
    Polynomial.coe_C, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  rw [xL, ← IsScalarTower.algebraMap_apply]

theorem algebraMap_C_lx (c : ℂ) :
    algebraMap (Rx m₁ m₂ m₃) (Lx m₁ m₂ m₃) (MvPolynomial.C c) = algebraMap ℂ (Lx m₁ m₂ m₃) c := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem φ₀_C (c : ℂ) : φ₀ m₁ m₂ m₃ (MvPolynomial.C c) = single 0 (algebraMap ℂ (Lx m₁ m₂ m₃) c) := by
  rw [φ₀_apply, MvPolynomial.optionEquivLeft_C, Polynomial.C_comp, Polynomial.map_C,
    Polynomial.coe_C, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  rw [algebraMap_C_lx]

/-! ### orders -/

theorem order_ψ {L : Type*} [Field L] {e : ℕ} (he : 0 < e) {h : LaurentSeries L} (hh : h ≠ 0) :
    (ψ L e he h).order = divE e h.order := by
  have hψ : ψ L e he h ≠ 0 := fun h0 =>
    hh ((map_eq_zero_iff _ (embDomain_injective (f := ⟨⟨divE e, divE_inj he⟩, divE_le he _ _⟩))).mp h0)
  have hc : (ψ L e he h).coeff (divE e h.order) = h.coeff h.order := by
    show (embDomain ⟨⟨divE e, divE_inj he⟩, divE_le he _ _⟩ h).coeff
      ((⟨⟨divE e, divE_inj he⟩, divE_le he _ _⟩ : ℤ ↪o ℚ) h.order) = _
    rw [embDomain_coeff]
  have hne : h.coeff h.order ≠ 0 := fun h0 => hh (coeff_order_eq_zero.mp h0)
  refine le_antisymm (order_le_of_coeff_ne_zero (by rw [hc]; exact hne)) ?_
  by_contra hlt
  push Not at hlt
  have h1 : (ψ L e he h).coeff (ψ L e he h).order ≠ 0 := fun h0 => hψ (coeff_order_eq_zero.mp h0)
  apply h1
  set f : ℤ ↪o ℚ := ⟨⟨divE e, divE_inj he⟩, divE_le he _ _⟩
  show (embDomain f h).coeff (ψ L e he h).order = 0
  by_cases hr : (ψ L e he h).order ∈ Set.range f
  · obtain ⟨k, hk⟩ := hr
    rw [← hk, embDomain_coeff]
    apply coeff_eq_zero_of_lt_order
    have : f k < f h.order := by rw [hk]; exact hlt
    exact f.lt_iff_lt.mp this
  · exact embDomain_of_notMem_range hr

theorem φ₀_P : φ₀ m₁ m₂ m₃ (MvPolynomial.X none - 1) = single 1 1 := by
  rw [map_sub, φ₀_X_none, RingHom.map_one, add_sub_cancel_left]

theorem φ₀_order_of_not_dvd {r : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hr : ¬ (MvPolynomial.X none - 1) ∣ r) : φ₀ m₁ m₂ m₃ r ≠ 0 ∧ (φ₀ m₁ m₂ m₃ r).order = 0 := by
  set p := MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃) r with hp
  have hev : p.eval 1 ≠ 0 := by
    intro h0
    apply hr
    have hdvd : (X - Polynomial.C 1 : Polynomial (Rx m₁ m₂ m₃)) ∣ p := Polynomial.dvd_iff_isRoot.mpr h0
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm q, ?_⟩
    apply (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, ← hp, hq]
    congr 1
    rw [map_sub, MvPolynomial.optionEquivLeft_X_none]
    simp
  have h0 : (φ₀ m₁ m₂ m₃ r).coeff 0 = algebraMap (Rx m₁ m₂ m₃) (Lx m₁ m₂ m₃) (p.eval 1) := by
    rw [φ₀_apply, PowerSeries.coeff_coe, if_neg (lt_irrefl 0)]
    simp only [Int.natAbs_zero, Polynomial.coeff_coe, Polynomial.coeff_map]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp [← hp]
  have hc0 : (φ₀ m₁ m₂ m₃ r).coeff 0 ≠ 0 := by
    rw [h0]; exact fun h => hev ((map_eq_zero_iff _ (rx_lx_injective m₁ m₂ m₃)).mp h)
  have hne : φ₀ m₁ m₂ m₃ r ≠ 0 := fun h => hc0 (by rw [h]; rfl)
  refine ⟨hne, le_antisymm (order_le_of_coeff_ne_zero hc0) ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : (φ₀ m₁ m₂ m₃ r).coeff (φ₀ m₁ m₂ m₃ r).order ≠ 0 := fun h => hne (coeff_order_eq_zero.mp h)
  have hneg : ∀ k : ℤ, k < 0 → (φ₀ m₁ m₂ m₃ r).coeff k = 0 := fun k hk => by
    rw [φ₀_apply, PowerSeries.coeff_coe, if_pos hk]
  exact h1 (hneg _ hlt)

/-! ### the embedding of `K̄` -/

/-- `ℂ(z,x) → L((t))` -/
def ιK : Kzx m₁ m₂ m₃ →+* LaurentSeries (Lx m₁ m₂ m₃) :=
  IsFractionRing.lift (φ₀_injective m₁ m₂ m₃)

theorem ιK_algebraMap (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ιK m₁ m₂ m₃ (algebraMap _ _ r) = φ₀ m₁ m₂ m₃ r :=
  IsFractionRing.lift_algebraMap _ _

/-- `ℂ(z,x) → Pfin L` -/
def ιP : Kzx m₁ m₂ m₃ →+* Pfin (Lx m₁ m₂ m₃) :=
  ((ψ (Lx m₁ m₂ m₃) 1 one_pos).comp (ιK m₁ m₂ m₃)).codRestrict (Pfin (Lx m₁ m₂ m₃))
    (fun c => mem_Pfin_of_range _ one_pos _)

/-- `K̄ → Pfin L` over `ℂ(z,x)` -/
def ιbar : Kbar m₁ m₂ m₃ →+* Pfin (Lx m₁ m₂ m₃) :=
  letI : Algebra (Kzx m₁ m₂ m₃) (Pfin (Lx m₁ m₂ m₃)) := (ιP m₁ m₂ m₃).toAlgebra
  haveI := isAlgClosed_Pfin (Lx m₁ m₂ m₃)
  haveI : Module.IsTorsionFree (Kzx m₁ m₂ m₃) (Pfin (Lx m₁ m₂ m₃)) :=
    DivisionSemiring.to_moduleIsTorsionFree
  (IsAlgClosed.lift (R := Kzx m₁ m₂ m₃) (S := Kbar m₁ m₂ m₃) (M := Pfin (Lx m₁ m₂ m₃))).toRingHom

theorem ιbar_algebraMap (c : Kzx m₁ m₂ m₃) :
    ιbar m₁ m₂ m₃ (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) c) = ιP m₁ m₂ m₃ c := by
  letI : Algebra (Kzx m₁ m₂ m₃) (Pfin (Lx m₁ m₂ m₃)) := (ιP m₁ m₂ m₃).toAlgebra
  haveI := isAlgClosed_Pfin (Lx m₁ m₂ m₃)
  haveI : Module.IsTorsionFree (Kzx m₁ m₂ m₃) (Pfin (Lx m₁ m₂ m₃)) :=
    DivisionSemiring.to_moduleIsTorsionFree
  exact (IsAlgClosed.lift (R := Kzx m₁ m₂ m₃) (S := Kbar m₁ m₂ m₃)
    (M := Pfin (Lx m₁ m₂ m₃))).commutes c

/-- `K̄ → HahnSeries ℚ L` -/
def ι' : Kbar m₁ m₂ m₃ →+* HahnSeries ℚ (Lx m₁ m₂ m₃) :=
  (Pfin (Lx m₁ m₂ m₃)).subtype.comp (ιbar m₁ m₂ m₃)

theorem ι'_injective : Function.Injective (ι' m₁ m₂ m₃) := (ι' m₁ m₂ m₃).injective

theorem ι'_polyBar (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ι' m₁ m₂ m₃ (polyBar r) = ψ (Lx m₁ m₂ m₃) 1 one_pos (φ₀ m₁ m₂ m₃ r) := by
  simp only [ι', polyBar, RingHom.comp_apply, ιbar_algebraMap]
  show ψ (Lx m₁ m₂ m₃) 1 one_pos (ιK m₁ m₂ m₃ _) = _
  rw [ιK_algebraMap]

/-- the valuation `w` -/
def wv : Valuation (Kbar m₁ m₂ m₃) Γq := valH.comap (ι' m₁ m₂ m₃)

theorem wv_isPadic : IsPadicExt (MvPolynomial.X none - 1) (wv m₁ m₂ m₃) := by
  intro r n hr hdvd
  obtain ⟨hne, hord⟩ := φ₀_order_of_not_dvd m₁ m₂ m₃ hdvd
  show valH (ι' m₁ m₂ m₃ (polyBar _)) = _
  rw [ι'_polyBar, map_mul, map_pow, φ₀_P, map_mul, map_pow]
  have h1 : ψ (Lx m₁ m₂ m₃) 1 one_pos (single 1 1) = single 1 1 := by
    show embDomain _ (single (1 : ℤ) (1 : Lx m₁ m₂ m₃)) = _
    rw [embDomain_single]
    have : (divE 1 1 : ℚ) = 1 := by simp [divE_apply]
    exact congrArg (fun q => single q (1 : Lx m₁ m₂ m₃)) this
  have hψne : ψ (Lx m₁ m₂ m₃) 1 one_pos (φ₀ m₁ m₂ m₃ r) ≠ 0 := fun h0 =>
    hne ((map_eq_zero_iff _ (embDomain_injective
      (f := ⟨⟨divE 1, divE_inj one_pos⟩, divE_le one_pos _ _⟩))).mp h0)
  rw [h1, map_mul valH, map_pow valH, valH_apply_ne hψne, order_ψ one_pos hne, hord, valH_apply_ne (single_ne_zero one_ne_zero),
    order_single (one_ne_zero)]
  simp only [divE_apply, Int.cast_zero, mul_zero, neg_zero, ofAdd_zero, WithZero.coe_one, mul_one,
    expNeg]
  rw [← WithZero.coe_pow, ← ofAdd_nsmul]
  congr 2
  simp

/-! ### the derivations -/

/-- `∂/∂x_a` on `L = \overline{ℂ(x)}` -/
def δx (a : Idx m₁ m₂ m₃) : Derivation ℂ (Lx m₁ m₂ m₃) (Lx m₁ m₂ m₃) :=
  Classical.choose (CirclePlan.Curve.derivationExtension ℂ (FractionRing (Rx m₁ m₂ m₃)) (Lx m₁ m₂ m₃)
    (CirclePlan.Poly.Derivation.extendFrac (L := FractionRing (Rx m₁ m₂ m₃)) (MvPolynomial.pderiv a)))

theorem δx_algebraMap (a : Idx m₁ m₂ m₃) (r : Rx m₁ m₂ m₃) :
    δx m₁ m₂ m₃ a (algebraMap (Rx m₁ m₂ m₃) (Lx m₁ m₂ m₃) r) =
      algebraMap (Rx m₁ m₂ m₃) (Lx m₁ m₂ m₃) (MvPolynomial.pderiv a r) := by
  have h := Classical.choose_spec (CirclePlan.Curve.derivationExtension ℂ (FractionRing (Rx m₁ m₂ m₃))
    (Lx m₁ m₂ m₃)
    (CirclePlan.Poly.Derivation.extendFrac (L := FractionRing (Rx m₁ m₂ m₃)) (MvPolynomial.pderiv a)))
  rw [IsScalarTower.algebraMap_apply (Rx m₁ m₂ m₃) (FractionRing (Rx m₁ m₂ m₃)) (Lx m₁ m₂ m₃),
    IsScalarTower.algebraMap_apply (Rx m₁ m₂ m₃) (FractionRing (Rx m₁ m₂ m₃)) (Lx m₁ m₂ m₃)]
  rw [show δx m₁ m₂ m₃ a = Classical.choose _ from rfl, h,
    CirclePlan.Poly.Derivation.extendFrac_algebraMap]

theorem ψ1_single (q : ℤ) (c : Lx m₁ m₂ m₃) :
    ψ (Lx m₁ m₂ m₃) 1 one_pos (single q c) = single (q : ℚ) c := by
  show embDomain _ (single q c) = _
  rw [embDomain_single]
  have : (divE 1 q : ℚ) = q := by simp [divE_apply]
  exact congrArg (fun r => single r c) this

theorem polyBar_add (p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    polyBar (p + q) = polyBar p + polyBar q := by simp [polyBar]
theorem polyBar_mul (p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    polyBar (p * q) = polyBar p * polyBar q := by simp [polyBar]

variable {m₁ m₂ m₃}
variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the defect -/
def dd (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (a : Idx m₁ m₂ m₃)
    (f : Kbar m₁ m₂ m₃) : HahnSeries ℚ (Lx m₁ m₂ m₃) :=
  dH (δx m₁ m₂ m₃ a) (ι' m₁ m₂ m₃ f) - ι' m₁ m₂ m₃ (Dx a f)

theorem dd_add (a : Idx m₁ m₂ m₃) (f g : Kbar m₁ m₂ m₃) : dd Dx a (f + g) = dd Dx a f + dd Dx a g := by
  simp only [dd, map_add, dH_add]; ring

theorem dd_mul (a : Idx m₁ m₂ m₃) (f g : Kbar m₁ m₂ m₃) :
    dd Dx a (f * g) = ι' m₁ m₂ m₃ f * dd Dx a g + ι' m₁ m₂ m₃ g * dd Dx a f := by
  simp only [dd, map_mul, dH_mul, Derivation.leibniz, smul_eq_mul, map_add]; ring

theorem dd_polyBar (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    dd Dx a (polyBar r) = 0 := by
  have hPd : ∀ f, Dx a (polyBar f) = polyBar (MvPolynomial.pderiv (some a) f) := fun f => hDx a f
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [dd, hPd, MvPolynomial.pderiv_C, ι'_polyBar, φ₀_C, ψ1_single, dH_single,
      Derivation.map_algebraMap]
    simp [polyBar]
  | add p q hp hq => rw [polyBar_add, dd_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [polyBar_mul, dd_mul, hp, mul_zero, add_zero]
    suffices h : dd Dx a (polyBar (MvPolynomial.X i)) = 0 by rw [h, mul_zero]
    rw [dd, hPd, MvPolynomial.pderiv_X, ι'_polyBar, ι'_polyBar]
    rcases i with _ | b
    · rw [φ₀_X_none, map_add, RingHom.map_one, ψ1_single, dH_add, show (1 : HahnSeries ℚ (Lx m₁ m₂ m₃)) =
        single 0 1 from rfl, dH_single, dH_single, Derivation.map_one_eq_zero]
      simp [Pi.single_apply]
    · rw [φ₀_X_some, ψ1_single, dH_single]
      by_cases hab : a = b
      · subst hab
        have h1 : δx m₁ m₂ m₃ a (xL m₁ m₂ m₃ a) = 1 := by
          rw [xL, ← IsScalarTower.algebraMap_apply, δx_algebraMap, MvPolynomial.pderiv_X_self,
            map_one]
        rw [h1, Pi.single_eq_same, RingHom.map_one]
        simp
      · have h1 : δx m₁ m₂ m₃ a (xL m₁ m₂ m₃ b) = 0 := by
          rw [xL, ← IsScalarTower.algebraMap_apply, δx_algebraMap, MvPolynomial.pderiv_X,
            Pi.single_eq_of_ne' hab, map_zero]
        rw [h1, Pi.single_eq_of_ne' (fun h => hab (Option.some_injective _ h)), map_zero]
        simp

theorem dd_one (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) : dd Dx a 1 = 0 := by
  have := dd_polyBar hDx a 1
  simpa [polyBar] using this

theorem dd_Kzx (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) (c : Kzx m₁ m₂ m₃) :
    dd Dx a (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) c) = 0 := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
  have hG : polyBar g ≠ 0 := by
    intro h0
    have h1 := (map_eq_zero (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃))).1 h0
    exact nonZeroDivisors.ne_zero hg (IsFractionRing.injective _ (Kzx m₁ m₂ m₃) (by rw [h1, map_zero]))
  rw [map_div₀]
  change dd Dx a (polyBar f / polyBar g) = 0
  have h1 : dd Dx a (polyBar f / polyBar g * polyBar g) = 0 := by
    rw [div_mul_cancel₀ _ hG]; exact dd_polyBar hDx a f
  rw [dd_mul, dd_polyBar hDx a g, mul_zero, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left ((map_ne_zero_iff _ (ι'_injective m₁ m₂ m₃)).mpr hG)

theorem dd_pow (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) (y : Kbar m₁ m₂ m₃) (n : ℕ) :
    dd Dx a (y ^ (n + 1)) = ((n + 1 : ℕ) : HahnSeries ℚ (Lx m₁ m₂ m₃)) * ι' m₁ m₂ m₃ y ^ n * dd Dx a y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, dd_mul, ih, map_pow]
    push_cast
    ring

theorem dd_aeval (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) (y : Kbar m₁ m₂ m₃) (p : (Kzx m₁ m₂ m₃)[X]) :
    dd Dx a (aeval y p) = ι' m₁ m₂ m₃ (aeval y (derivative p)) * dd Dx a y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, dd_add, hp, hq, derivative_add, map_add, map_add]; ring
  | monomial n c =>
    rw [aeval_monomial, dd_mul, dd_Kzx hDx a, mul_zero, add_zero, derivative_monomial,
      aeval_monomial]
    rcases n with _ | n
    · simp [dd_one hDx a]
    · rw [dd_pow hDx a, map_mul, map_mul, map_pow]
      simp only [Nat.add_sub_cancel, map_mul, map_natCast]
      push_cast
      ring

theorem dd_eq_zero (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) (y : Kbar m₁ m₂ m₃) : dd Dx a y = 0 := by
  have hint : IsIntegral (Kzx m₁ m₂ m₃) y := Algebra.IsIntegral.isIntegral y
  have hsep : (minpoly (Kzx m₁ m₂ m₃) y).Separable := (minpoly.irreducible hint).separable
  have h0 := dd_aeval hDx a y (minpoly (Kzx m₁ m₂ m₃) y)
  rw [minpoly.aeval, show dd Dx a 0 = 0 by simpa [polyBar] using dd_polyBar hDx a 0] at h0
  have hne : aeval y (derivative (minpoly (Kzx m₁ m₂ m₃) y)) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  exact (mul_eq_zero.mp h0.symm).resolve_left ((map_ne_zero_iff _ (ι'_injective m₁ m₂ m₃)).mpr hne)

theorem ι'_Dx (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) (y : Kbar m₁ m₂ m₃) :
    ι' m₁ m₂ m₃ (Dx a y) = dH (δx m₁ m₂ m₃ a) (ι' m₁ m₂ m₃ y) :=
  (sub_eq_zero.mp (dd_eq_zero hDx a y)).symm

/-- `w(∂_a f / f) ≤ 1` -/
theorem wv_logDer (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) (f : Kbar m₁ m₂ m₃) (hf : f ≠ 0) :
    wv m₁ m₂ m₃ (Dx a f / f) ≤ 1 := by
  show valH (ι' m₁ m₂ m₃ (Dx a f / f)) ≤ 1
  rw [map_div₀, ι'_Dx hDx]
  exact valH_logDer_le _ _ ((map_ne_zero_iff _ (ι'_injective m₁ m₂ m₃)).mpr hf)

/-! ### every extension -/

theorem P_not_unit : ¬ IsUnit (MvPolynomial.X none - 1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  intro h
  have := h.map (MvPolynomial.eval (fun _ : ZX m₁ m₂ m₃ => (1 : ℂ)))
  simp at this

theorem padic_poly_eq {v₁ v₂ : Valuation (Kbar m₁ m₂ m₃) Γq}
    (h₁ : IsPadicExt (MvPolynomial.X none - 1) v₁) (h₂ : IsPadicExt (MvPolynomial.X none - 1) v₂)
    (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : v₁ (polyBar r) = v₂ (polyBar r) := by
  by_cases hr : r = 0
  · simp [hr, polyBar]
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor' hr P_not_unit
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  rw [h₁ b n hb0 hb, h₂ b n hb0 hb]

theorem padic_Kzx_eq {v₁ v₂ : Valuation (Kbar m₁ m₂ m₃) Γq}
    (h₁ : IsPadicExt (MvPolynomial.X none - 1) v₁) (h₂ : IsPadicExt (MvPolynomial.X none - 1) v₂)
    (c : Kzx m₁ m₂ m₃) :
    v₁ (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) c) = v₂ (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) c) := by
  obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
  rw [map_div₀, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (padic_poly_eq h₁ h₂ f) (padic_poly_eq h₁ h₂ g)

/-- **`PuiseuxAtOne`, proved** -/
theorem puiseuxAtOne (m₁ m₂ m₃ : ℕ) : Circle.S45.PuiseuxAtOne m₁ m₂ m₃ := by
  refine ⟨⟨wv m₁ m₂ m₃, wv_isPadic m₁ m₂ m₃⟩, fun v hv Dx hDx a f hf => ?_⟩
  have hvw := padic_Kzx_eq hv (wv_isPadic m₁ m₂ m₃)
  set π : Kzx m₁ m₂ m₃ := algebraMap _ _ (MvPolynomial.X none - 1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
  have hπ : v (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) π) = expNeg 1 := by
    have h := hv 1 1 one_ne_zero (fun hd => P_not_unit (isUnit_of_dvd_one hd))
    rw [pow_one, mul_one] at h
    exact h
  have hπ0 : v (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) π) ≠ 0 := by
    rw [hπ]; exact WithZero.coe_ne_zero
  have hπ1 : v (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) π) ≠ 1 := by
    rw [hπ, expNeg, ← WithZero.coe_one, Ne, WithZero.coe_inj, ← ofAdd_zero]
    intro h
    have := Multiplicative.ofAdd.injective h
    norm_num at this
  obtain ⟨σ, hσ⟩ := CirclePlan.Curve.valuationConjugacy_eq (Kzx m₁ m₂ m₃) v (wv m₁ m₂ m₃) hvw hπ0 hπ1
  have hf' : σ.symm f ≠ 0 := by
    intro h; apply hf; simpa using congrArg σ h
  have key : σ.symm (Dx a f / f) = Dx a (σ.symm f) / σ.symm f := by
    rw [map_div₀, Circle.S45.pd_galois hDx σ.symm a f]
  calc v (Dx a f / f) = v (σ (σ.symm (Dx a f / f))) := by rw [AlgEquiv.apply_symm_apply]
    _ = wv m₁ m₂ m₃ (σ.symm (Dx a f / f)) := hσ _
    _ = wv m₁ m₂ m₃ (Dx a (σ.symm f) / σ.symm f) := by rw [key]
    _ ≤ 1 := wv_logDer hDx a _ hf'

end LibBundle
