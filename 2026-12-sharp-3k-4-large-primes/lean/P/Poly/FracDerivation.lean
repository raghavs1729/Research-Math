import P.Circle.Generic
import Mathlib

/-!
# M8: derivations on the function field (quotient rule)

MISSING M8: "differentiate in direction `w`" is a `K`-derivation of the function field
`ℂ(x) = FractionRing (MvPolynomial σ ℂ)`; mathlib has `MvPolynomial.pderiv` but no extension of a
derivation to a fraction field. Here:

* `CirclePlan.Poly.Derivation.extendFrac D` — for a domain `A` with fraction field `L` and an
  `R`-derivation `D` of `A`, the unique extension to `L`, given by `D(a/s) = (D a · s − a · D s)/s²`;
* `extendFrac_algebraMap` — it extends `D`;
* `Circle.genPDeriv i` — `∂/∂x_i` on `GenField σ K`, with `genPDeriv_algebraMap`.
-/

namespace CirclePlan.Poly.Derivation

open IsLocalization

variable {R A L : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field L]
  [Algebra A L] [IsFractionRing A L] [Algebra R L] [IsScalarTower R A L]

/-- the quotient-rule expression for `D(a/s)` -/
noncomputable def quot (D : Derivation R A A) (a s : A) : L :=
  (algebraMap A L (D a) * algebraMap A L s - algebraMap A L a * algebraMap A L (D s)) /
    algebraMap A L s ^ 2

theorem quot_eq (D : Derivation R A A) {a s a' s' : A} (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap A L a / algebraMap A L s = algebraMap A L a' / algebraMap A L s') :
    quot (L := L) D a s = quot D a' s' := by
  have hinj := IsFractionRing.injective A L
  have hφs : algebraMap A L s ≠ 0 := (map_ne_zero_iff _ hinj).mpr hs
  have hφs' : algebraMap A L s' ≠ 0 := (map_ne_zero_iff _ hinj).mpr hs'
  rw [div_eq_div_iff hφs hφs'] at h
  have hA : a * s' = a' * s := hinj (by rw [map_mul, map_mul, h])
  have hD := congrArg (fun x => algebraMap A L (D x)) hA
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hD
  unfold quot
  rw [div_eq_div_iff (pow_ne_zero 2 hφs) (pow_ne_zero 2 hφs')]
  linear_combination (algebraMap A L s * algebraMap A L s') * hD -
    (algebraMap A L (D s) * algebraMap A L s' + algebraMap A L (D s') * algebraMap A L s) * h

theorem exists_div (z : L) : ∃ a s : A, s ≠ 0 ∧ z = algebraMap A L a / algebraMap A L s := by
  obtain ⟨⟨a, s⟩, rfl⟩ := mk'_surjective (nonZeroDivisors A) z
  exact ⟨a, s, nonZeroDivisors.ne_zero s.2, by show mk' L a s = _; rw [IsFractionRing.mk'_eq_div]⟩

/-- the extension as a function -/
noncomputable def fracFun (D : Derivation R A A) (z : L) : L :=
  quot D (exists_div (A := A) z).choose (exists_div (A := A) z).choose_spec.choose

theorem fracFun_div (D : Derivation R A A) {a s : A} (hs : s ≠ 0) :
    fracFun D (algebraMap A L a / algebraMap A L s) = quot D a s := by
  set z := algebraMap A L a / algebraMap A L s
  have h := (exists_div (A := A) z).choose_spec.choose_spec
  exact quot_eq D h.1 hs h.2.symm

/-- **Extension of a derivation to the fraction field.** -/
noncomputable def extendFrac (D : Derivation R A A) : Derivation R L L := by
  have hinj := IsFractionRing.injective A L
  have hne : ∀ {s : A}, s ≠ 0 → algebraMap A L s ≠ 0 := fun hs => (map_ne_zero_iff _ hinj).mpr hs
  refine Derivation.mk'
    { toFun := fracFun D
      map_add' := ?_
      map_smul' := ?_ } ?_
  · intro z w
    obtain ⟨a, s, hs, rfl⟩ := exists_div (A := A) z
    obtain ⟨b, t, ht, rfl⟩ := exists_div (A := A) w
    have hsum : algebraMap A L a / algebraMap A L s + algebraMap A L b / algebraMap A L t =
        algebraMap A L (a * t + b * s) / algebraMap A L (s * t) := by
      rw [map_add, map_mul, map_mul, map_mul]; field_simp [hne hs, hne ht]
    rw [hsum, fracFun_div D (mul_ne_zero hs ht), fracFun_div D hs, fracFun_div D ht]
    unfold quot
    simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul]
    field_simp [hne hs, hne ht]
    ring
  · intro r z
    obtain ⟨a, s, hs, rfl⟩ := exists_div (A := A) z
    have hsm : r • (algebraMap A L a / algebraMap A L s) =
        algebraMap A L (algebraMap R A r * a) / algebraMap A L s := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A L, map_mul, mul_div_assoc]
    simp only [RingHom.id_apply]
    rw [hsm, fracFun_div D hs, fracFun_div D hs, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R A L]
    have hDr : D (algebraMap R A r * a) = algebraMap R A r * D a := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    unfold quot
    rw [hDr]
    simp only [map_mul]
    field_simp [hne hs]
  · intro z w
    obtain ⟨a, s, hs, rfl⟩ := exists_div (A := A) z
    obtain ⟨b, t, ht, rfl⟩ := exists_div (A := A) w
    have hprod : algebraMap A L a / algebraMap A L s * (algebraMap A L b / algebraMap A L t) =
        algebraMap A L (a * b) / algebraMap A L (s * t) := by
      rw [map_mul, map_mul]; field_simp [hne hs, hne ht]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hprod, fracFun_div D (mul_ne_zero hs ht), fracFun_div D hs, fracFun_div D ht]
    unfold quot
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp [hne hs, hne ht]
    ring

theorem extendFrac_apply_div (D : Derivation R A A) {a s : A} (hs : s ≠ 0) :
    extendFrac (L := L) D (algebraMap A L a / algebraMap A L s) = quot D a s :=
  fracFun_div D hs

/-- `extendFrac D` extends `D`. -/
theorem extendFrac_algebraMap (D : Derivation R A A) (a : A) :
    extendFrac (L := L) D (algebraMap A L a) = algebraMap A L (D a) := by
  have h := extendFrac_apply_div (L := L) D (a := a) (s := 1) one_ne_zero
  rw [map_one, div_one] at h
  rw [h, quot]
  simp

end CirclePlan.Poly.Derivation

namespace Circle

open MvPolynomial

/-- `∂/∂x_i` on the function field `K(x)` -/
noncomputable def genPDeriv {σ K : Type*} [Field K] (i : σ) :
    Derivation K (GenField σ K) (GenField σ K) :=
  CirclePlan.Poly.Derivation.extendFrac (pderiv i)

theorem genPDeriv_algebraMap {σ K : Type*} [Field K] (i : σ) (p : MvPolynomial σ K) :
    genPDeriv i (algebraMap (MvPolynomial σ K) (GenField σ K) p) =
      algebraMap (MvPolynomial σ K) (GenField σ K) (pderiv i p) :=
  CirclePlan.Poly.Derivation.extendFrac_algebraMap _ p

end Circle
