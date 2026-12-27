import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# A valuation ring of `L(p)` extending a valuation ring of `L` ("Gauss extension", existence only)
-/

namespace CirclePlan.Curve

open MvPolynomial

universe u

/-- a polynomial with coefficients in `V` comes from a polynomial over `V` -/
private theorem exists_map_eq {L : Type u} [Field L] (V : ValuationSubring L) {ι : Type}
    (g : MvPolynomial ι L) (hg : ∀ β, g.coeff β ∈ V) :
    ∃ r : MvPolynomial ι V, MvPolynomial.map V.subtype r = g := by
  classical
  refine ⟨∑ m ∈ g.support, monomial m (⟨g.coeff m, hg m⟩ : V), ?_⟩
  rw [map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial]
  rfl

/-- a valuation ring of `L(p)` (generic `p`) extending `V`: polynomials with coefficients in `V` are in it, those
with moreover one unit coefficient are units of it, and a polynomial lies in it only if its coefficients are in `V` -/
theorem exists_generic_valuationSubring {L : Type u} [Field L] (V : ValuationSubring L) (ι : Type) :
    ∃ W : ValuationSubring (FractionRing (MvPolynomial ι L)),
      (∀ g : MvPolynomial ι L, (∀ β, g.coeff β ∈ V) →
        algebraMap (MvPolynomial ι L) (FractionRing (MvPolynomial ι L)) g ∈ W) ∧
      (∀ g : MvPolynomial ι L, (∀ β, g.coeff β ∈ V) → (∃ β, g.coeff β ∉ V.nonunits) →
        (algebraMap (MvPolynomial ι L) (FractionRing (MvPolynomial ι L)) g)⁻¹ ∈ W) ∧
      (∀ g : MvPolynomial ι L, algebraMap (MvPolynomial ι L) (FractionRing (MvPolynomial ι L)) g ∈ W →
        ∀ β, g.coeff β ∈ V) := by
  classical
  set K := FractionRing (MvPolynomial ι L) with hK
  set a : MvPolynomial ι L →+* K := algebraMap (MvPolynomial ι L) K with ha
  have ha_inj : Function.Injective a := IsFractionRing.injective _ _
  let J : Ideal (MvPolynomial ι V) := Ideal.map C (IsLocalRing.maximalIdeal V)
  have hJ : J = RingHom.ker (MvPolynomial.map (σ := ι) (IsLocalRing.residue V)) := by
    rw [MvPolynomial.ker_map, IsLocalRing.ker_residue]
  have : J.IsPrime := by rw [hJ]; exact RingHom.ker_isPrime _
  let φ : MvPolynomial ι V →+* K := a.comp (MvPolynomial.map V.subtype)
  have hφ_inj : Function.Injective φ :=
    ha_inj.comp (MvPolynomial.map_injective _ Subtype.val_injective)
  have hunit : ∀ y : J.primeCompl, IsUnit (φ y) := by
    rintro ⟨y, hy⟩
    refine IsUnit.mk0 _ fun h => hy ?_
    have : y = 0 := hφ_inj (by rw [h, map_zero])
    rw [this]; exact J.zero_mem
  let f :=
    IsLocalization.lift (M := J.primeCompl) (S := Localization.AtPrime J) (g := φ) hunit
  have hf : ∀ r, f (algebraMap _ _ r) = φ r := fun r => IsLocalization.lift_eq _ _
  obtain ⟨W, hle, hloc⟩ := (LocalSubring.range (R := Localization.AtPrime J) (S := K) f).exists_le_valuationSubring
  have hrange : ∀ x, f x ∈ W := fun x => hle ⟨x, rfl⟩
  -- (a)
  have key1 : ∀ r, φ r ∈ W := fun r => hf r ▸ hrange _
  -- (b)
  have key2 : ∀ r, r ∉ J → (φ r)⁻¹ ∈ W := by
    intro r hr
    have hu : IsUnit (algebraMap _ (Localization.AtPrime J) r) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ J r).mpr hr
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    have h1 : φ r * f y = 1 := by rw [← hf, ← map_mul, hy, map_one]
    have : (φ r)⁻¹ = f y := (eq_inv_of_mul_eq_one_right h1).symm
    rw [this]; exact hrange _
  -- (c)
  have key3 : ∀ r, r ∈ J → φ r ≠ 0 → (φ r)⁻¹ ∈ W → False := by
    intro r hr h0 hinv
    let x : (LocalSubring.range (R := Localization.AtPrime J) (S := K) f).toSubring := ⟨φ r, ⟨algebraMap _ _ r, hf r⟩⟩
    have hxu : IsUnit (Subring.inclusion hle x) :=
      isUnit_iff_exists_inv.mpr ⟨⟨(φ r)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
    have hxu' : IsUnit x := hloc.map_nonunit _ hxu
    obtain ⟨⟨_, y, rfl⟩, hy⟩ := isUnit_iff_exists_inv.mp hxu'
    have h1 : f (algebraMap _ _ r * y) = 1 := by
      rw [map_mul, hf]; exact congrArg Subtype.val hy
    have hm : algebraMap _ (Localization.AtPrime J) r * y ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime J) :=
      Ideal.mul_mem_right _ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ J r).mpr hr)
    have hu : IsUnit (1 - algebraMap _ (Localization.AtPrime J) r * y) :=
      by convert IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (R := Localization.AtPrime J) _ ((IsLocalRing.mem_maximalIdeal _).mp hm)
    have := hu.map f
    rw [map_sub, map_one, h1, sub_self] at this
    exact not_isUnit_zero this
  have memJ : ∀ r : MvPolynomial ι V, (∃ β, ((r.coeff β : V) : L) ∉ V.nonunits) → r ∉ J := by
    rintro r ⟨β, hβ⟩ hr
    have := MvPolynomial.mem_map_C_iff.mp hr β
    rw [ValuationSubring.valuation_lt_one_iff] at this
    exact hβ (V.mem_nonunits_iff.mpr this)
  have part1 : ∀ g : MvPolynomial ι L, (∀ β, g.coeff β ∈ V) → a g ∈ W := by
    intro g hg
    obtain ⟨r, rfl⟩ := exists_map_eq V g hg
    exact key1 r
  have part2 : ∀ g : MvPolynomial ι L, (∀ β, g.coeff β ∈ V) → (∃ β, g.coeff β ∉ V.nonunits) →
      (a g)⁻¹ ∈ W := by
    intro g hg ⟨β, hβ⟩
    obtain ⟨r, rfl⟩ := exists_map_eq V g hg
    refine key2 r (memJ r ⟨β, ?_⟩)
    rwa [MvPolynomial.coeff_map] at hβ
  refine ⟨W, part1, part2, ?_⟩
  intro g hgW
  by_cases hg0 : g = 0
  · intro β; rw [hg0]; simp
  have hne : g.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, MvPolynomial.support_eq_empty]; exact hg0
  obtain ⟨β₀, hβ₀, hmax⟩ := Finset.exists_max_image g.support (fun β => V.valuation (g.coeff β)) hne
  set c := g.coeff β₀ with hc
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.mp hβ₀
  have hvc : V.valuation c ≠ 0 := (V.valuation.ne_zero_iff).mpr hc0
  have hmax' : ∀ β, V.valuation (g.coeff β) ≤ V.valuation c := by
    intro β
    by_cases hβ : β ∈ g.support
    · exact hmax β hβ
    · rw [MvPolynomial.notMem_support_iff.mp hβ, map_zero]; simp
  have hg₀V : ∀ β, (C c⁻¹ * g).coeff β ∈ V := by
    intro β
    rw [coeff_C_mul, ← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax' β) (by simp)
  have hg₀u : ∃ β, (C c⁻¹ * g).coeff β ∉ V.nonunits := by
    refine ⟨β₀, ?_⟩
    rw [coeff_C_mul, ← hc, inv_mul_cancel₀ hc0, V.mem_nonunits_iff, map_one]
    exact lt_irrefl _
  have h1 := part2 _ hg₀V hg₀u
  have hCc : a (C c) ∈ W := by
    have hgne : a g ≠ 0 := fun h => hg0 (ha_inj (by rw [h, map_zero]))
    have hCne : a (C c⁻¹) ≠ 0 := fun h => by
      have := ha_inj (h.trans (map_zero a).symm)
      rw [map_eq_zero_iff _ (C_injective ι L)] at this
      exact inv_ne_zero hc0 this
    have : a (C c) = a g * (a (C c⁻¹ * g))⁻¹ := by
      have h2 : a (C c) * a (C c⁻¹) = 1 := by
        rw [← map_mul, ← C_mul, mul_inv_cancel₀ hc0, C_1, map_one]
      rw [map_mul, mul_inv, mul_comm (a (C c⁻¹))⁻¹, ← mul_assoc, mul_inv_cancel₀ hgne, one_mul]
      exact eq_inv_of_mul_eq_one_left h2
    rw [this]; exact W.mul_mem _ _ hgW h1
  have hcV : c ∈ V := by
    by_contra hcn
    have hnu : c⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr hcn)
    have hlt : V.valuation c⁻¹ < 1 := V.mem_nonunits_iff.mp hnu
    have hmem : c⁻¹ ∈ V := (V.valuation_le_one_iff _).mp hlt.le
    have hJmem : (C (⟨c⁻¹, hmem⟩ : V) : MvPolynomial ι V) ∈ J :=
      Ideal.mem_map_of_mem _ ((V.valuation_lt_one_iff _).mpr hlt)
    have hφ : φ (C (⟨c⁻¹, hmem⟩ : V)) = a (C c⁻¹) := by
      change a (MvPolynomial.map V.subtype (C (⟨c⁻¹, hmem⟩ : V))) = _
      rw [MvPolynomial.map_C]; rfl
    have h2 : a (C c) * a (C c⁻¹) = 1 := by
      rw [← map_mul, ← C_mul, mul_inv_cancel₀ hc0, C_1, map_one]
    refine key3 _ hJmem ?_ ?_
    · rw [hφ]; exact right_ne_zero_of_mul_eq_one h2
    · rw [hφ, ← eq_inv_of_mul_eq_one_left h2]; exact hCc
  intro β
  rw [← ValuationSubring.valuation_le_one_iff]
  exact (hmax' β).trans ((V.valuation_le_one_iff _).mpr hcV)

/-- a valuation ring extends along any field homomorphism -/
theorem exists_valuationSubring_extension {K Ω : Type*} [Field K] [Field Ω] (i : K →+* Ω)
    (W : ValuationSubring K) : ∃ W' : ValuationSubring Ω, ∀ x : K, i x ∈ W' ↔ x ∈ W := by
  obtain ⟨W', hle, hloc⟩ := (LocalSubring.range (i.comp W.subtype)).exists_le_valuationSubring
  refine ⟨W', fun x => ⟨fun hx' => ?_, fun hx => hle ⟨⟨x, hx⟩, rfl⟩⟩⟩
  by_contra hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx W.zero_mem
  have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hx
  have hmem : i x⁻¹ ∈ (LocalSubring.range (i.comp W.subtype)).toSubring := ⟨⟨x⁻¹, hinv⟩, rfl⟩
  have hu : IsUnit (Subring.inclusion hle ⟨i x⁻¹, hmem⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨i x, hx'⟩, Subtype.ext (by
      change i x⁻¹ * i x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one])⟩
  obtain ⟨⟨b, ⟨w, hw⟩, rfl⟩, e⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit _ hu)
  have e' : i x⁻¹ * i (w : K) = 1 := congrArg Subtype.val e
  rw [← map_mul, ← i.map_one] at e'
  have e'' : x⁻¹ * (w : K) = 1 := i.injective e'
  have : (w : K) = x := by
    rw [← mul_one x, ← e'', mul_inv_cancel_left₀ hx0]
  exact hx (this ▸ hw)

end CirclePlan.Curve

#print axioms CirclePlan.Curve.exists_generic_valuationSubring
#print axioms CirclePlan.Curve.exists_valuationSubring_extension
