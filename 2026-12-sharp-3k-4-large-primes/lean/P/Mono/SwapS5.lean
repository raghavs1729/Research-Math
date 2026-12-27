import P.Mono.SwapInertia
import P.Mono.LocalDVR
import P.Mono.RootsIndep

/-!
# Mono/SwapS5 — **B5.5g2** `GaloisHasSwap` from a simple zero of the discriminant

The section 5 form `Circle.S5c.GaloisHasSwap P` (S5/MonoContent) for `P ∈ ℂ[ξ][T]`, from a prime `π` of `ℂ[ξ]`
with
* `π ∤ lc(P)`, `Res(P, P') = π w`, `π ∤ w` (the discriminant vanishes simply along `π = 0`);
* at most one collision of roots of `P` mod `π`: `P` over the residue field `κ(π)` of `ℂ[ξ]_(π)` has at least
  `deg P − 1` distinct roots in an algebraic closure (the source's "simple tangency: one double root, the
  others simple", focalroots.md l.106–167).
Proof: `exists_swap_of_resultant` (Mono/SwapInertia) over the DVR `ℂ[ξ]_(π)` (Mono/LocalDVR) for the monic
`lc(P)⁻¹ P`, in the splitting field of `P` over `ℂ(ξ)`.
-/

open Polynomial IsLocalRing

noncomputable section

namespace Circle.Mono

open Circle Circle.S5 Circle.S5c CirclePlan.Mono

variable {m₁ m₂ m₃ : ℕ}

/-- **B5.5g2** (corrected input form): `GaloisHasSwap P` from a simple zero of the discriminant at a
prime `π` of `ℂ[ξ]` and at most one collision of roots mod `π` -/
theorem galoisHasSwap_of_simple (P : (Rξ m₁ m₂ m₃)[X]) (q : Rξ m₁ m₂ m₃) (hq0 : q ≠ 0)
    [(Ideal.span {q}).IsPrime] (hlc : ¬ q ∣ P.leadingCoeff) (w : Rξ m₁ m₂ m₃)
    (hres : resultant P (derivative P) = q * w) (hw : ¬ q ∣ w)
    (hmorse : P.natDegree ≤
      ((P.map (algebraMap (Rξ m₁ m₂ m₃) (Localization.AtPrime (Ideal.span {q})))).rootSet
        (AlgebraicClosure (ResidueField (Localization.AtPrime (Ideal.span {q}))))).ncard + 1) :
    GaloisHasSwap P := by
  classical
  have hq : Prime q := (Ideal.span_singleton_prime hq0).mp inferInstance
  have : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {q})) := isDVR_atPrime q hq
  have hle : (Ideal.span {q}).primeCompl ≤ nonZeroDivisors (Rξ m₁ m₂ m₃) := Ideal.primeCompl_le_nonZeroDivisors _
  let : Algebra (Localization.AtPrime (Ideal.span {q})) (Kξ m₁ m₂ m₃) := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime (Ideal.span {q})) (Kξ m₁ m₂ m₃) _ _ hle
  have : IsScalarTower (Rξ m₁ m₂ m₃) (Localization.AtPrime (Ideal.span {q})) (Kξ m₁ m₂ m₃) := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime (Ideal.span {q})) (Kξ m₁ m₂ m₃) _ _ hle
  have : IsFractionRing (Localization.AtPrime (Ideal.span {q})) (Kξ m₁ m₂ m₃) := IsFractionRing.isFractionRing_of_isLocalization _ (Localization.AtPrime (Ideal.span {q})) (Kξ m₁ m₂ m₃) hle
  have : IsScalarTower (Localization.AtPrime (Ideal.span {q})) (Kξ m₁ m₂ m₃) (redK P).SplittingField :=
    inferInstance
  have hAR : Function.Injective (algebraMap (Rξ m₁ m₂ m₃) (Localization.AtPrime (Ideal.span {q}))) :=
    IsLocalization.injective _ hle
  have hP0 : P ≠ 0 := fun h => hlc (by rw [h, leadingCoeff_zero]; exact dvd_zero q)
  set Rq := Localization.AtPrime (Ideal.span {q})
  set Pr : Rq[X] := P.map (algebraMap (Rξ m₁ m₂ m₃) Rq)
  have hcu : IsUnit (algebraMap (Rξ m₁ m₂ m₃) Rq P.leadingCoeff) := isUnit_algebraMap_of_not_dvd q hlc
  set u := hcu.unit
  set f : Rq[X] := C (↑u⁻¹ : Rq) * Pr
  have hPr_lc : Pr.leadingCoeff = ↑u := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hcu.ne_zero, IsUnit.unit_spec]
  have hPr_deg : Pr.natDegree = P.natDegree := natDegree_map_eq_of_injective hAR P
  have hm : f.Monic := by
    rw [Monic, leadingCoeff_C_mul_of_isUnit (Units.isUnit _), hPr_lc, Units.inv_mul]
  have hf_deg : f.natDegree = P.natDegree := by
    rw [natDegree_C_mul_of_isUnit (Units.isUnit _), hPr_deg]
  -- the polynomial over `L`
  have hw0 : w ≠ 0 := fun h => hw (h ▸ dvd_zero q)
  have hres0 : resultant P (derivative P) ≠ 0 := by rw [hres]; exact mul_ne_zero hq0 hw0
  have hsepK := separable_of_resultant P hP0 hres0
  have : IsGalois (Kξ m₁ m₂ m₃) (redK P).SplittingField := IsGalois.of_separable_splitting_field hsepK
  have htowL : ∀ a : Rξ m₁ m₂ m₃, algebraMap Rq (redK P).SplittingField (algebraMap _ Rq a) =
      algebraMap (Kξ m₁ m₂ m₃) (redK P).SplittingField (algebraMap _ (Kξ m₁ m₂ m₃) a) := fun a => by
    rw [IsScalarTower.algebraMap_apply Rq (Kξ m₁ m₂ m₃) (redK P).SplittingField,
      ← IsScalarTower.algebraMap_apply (Rξ m₁ m₂ m₃) Rq (Kξ m₁ m₂ m₃)]
  have hcL : algebraMap Rq (redK P).SplittingField (↑u⁻¹ : Rq) ≠ 0 :=
    ((Units.isUnit _).map _).ne_zero
  have hfL : f.map (algebraMap Rq (redK P).SplittingField) =
      C (algebraMap Rq (redK P).SplittingField (↑u⁻¹ : Rq)) *
        (redK P).map (algebraMap (Kξ m₁ m₂ m₃) (redK P).SplittingField) := by
    simp only [f, Pr, redK, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun a => by simp only [RingHom.coe_comp, Function.comp_apply, htowL]
  have hsplit : (f.map (algebraMap Rq (redK P).SplittingField)).Splits := by
    rw [hfL]; exact (SplittingField.splits _).C_mul _
  have hrootL : f.rootSet (redK P).SplittingField = (redK P).rootSet (redK P).SplittingField := by
    rw [rootSet_def, rootSet_def, aroots_def, aroots_def, hfL, roots_C_mul _ hcL]
  have hgen : Algebra.adjoin (Kξ m₁ m₂ m₃) (f.rootSet (redK P).SplittingField) = ⊤ := by
    rw [hrootL]; exact SplittingField.adjoin_rootSet _
  -- the resultant
  have hdisc : Irreducible (resultant f (derivative f)) := by
    have hd : derivative f = C (↑u⁻¹ : Rq) * derivative Pr := derivative_C_mul _ _
    have hdPr : derivative Pr = (derivative P).map (algebraMap _ Rq) := derivative_map P _
    have hdeg' : (derivative f).natDegree = (derivative P).natDegree := by
      rw [hd, natDegree_C_mul_of_isUnit (Units.isUnit _), hdPr, natDegree_map_eq_of_injective hAR]
    have e1 : resultant f (derivative f) =
        (↑u⁻¹ : Rq) ^ ((derivative P).natDegree + P.natDegree) *
          algebraMap _ Rq (resultant P (derivative P)) := by
      show resultant f (derivative f) f.natDegree (derivative f).natDegree = _
      rw [hf_deg, hdeg', hd, show f = C (↑u⁻¹ : Rq) * Pr from rfl, resultant_C_mul_left,
        resultant_C_mul_right, hdPr, show Pr = P.map (algebraMap _ Rq) from rfl, resultant_map_map,
        ← mul_assoc, ← pow_add]
    rw [e1, hres, map_mul, ← mul_assoc, mul_comm _ (algebraMap _ Rq q), mul_assoc,
      irreducible_mul_isUnit (IsUnit.mul ((Units.isUnit _).pow _) (isUnit_algebraMap_of_not_dvd q hw))]
    exact irreducible_algebraMap_atPrime q hq
  -- the collision condition over the residue field
  have hmorse' : f.natDegree ≤
      (f.rootSet (AlgebraicClosure (ResidueField Rq))).ncard + 1 := by
    have hc : algebraMap Rq (AlgebraicClosure (ResidueField Rq)) (↑u⁻¹ : Rq) ≠ 0 :=
      ((Units.isUnit _).map _).ne_zero
    rw [hf_deg, show f.rootSet (AlgebraicClosure (ResidueField Rq)) =
        Pr.rootSet (AlgebraicClosure (ResidueField Rq)) by
      rw [rootSet_def, rootSet_def, aroots_def, aroots_def, Polynomial.map_mul, map_C, roots_C_mul _ hc]]
    exact hmorse
  obtain ⟨σ, a, ha, b, hb, hab, hσa, hσb, hfix⟩ :=
    exists_swap_of_resultant (K := Kξ m₁ m₂ m₃) f hm hsplit hgen hdisc hmorse'
  rw [hrootL] at ha hb hfix
  -- the transposition in `galPerm P`
  refine ⟨Gal.galActionHom (redK P) (redK P).SplittingField
      (Gal.restrict (redK P) (redK P).SplittingField σ), ⟨_, rfl⟩,
    ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h), ?_⟩⟩
  refine Equiv.ext fun z => Subtype.ext ?_
  rw [Gal.galActionHom_restrict]
  by_cases hza : z = ⟨a, ha⟩
  · subst hza; rw [Equiv.swap_apply_left]; exact hσa
  by_cases hzb : z = ⟨b, hb⟩
  · subst hzb; rw [Equiv.swap_apply_right]; exact hσb
  rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  exact hfix z z.2 (fun h => hza (Subtype.ext h)) (fun h => hzb (Subtype.ext h))

/-- the section 5 input for `GaloisHasSwap`: a prime `q` of `ℂ[ξ]` along which the discriminant of `P`
vanishes simply, with at most one collision of roots mod `q` (the algebraic form of the source's simple
tangency) -/
def SimpleBranch (P : (Rξ m₁ m₂ m₃)[X]) : Prop :=
  ∃ (q w : Rξ m₁ m₂ m₃) (_ : (Ideal.span {q}).IsPrime), q ≠ 0 ∧ ¬ q ∣ P.leadingCoeff ∧
    resultant P (derivative P) = q * w ∧ ¬ q ∣ w ∧
    P.natDegree ≤
      ((P.map (algebraMap (Rξ m₁ m₂ m₃) (Localization.AtPrime (Ideal.span {q})))).rootSet
        (AlgebraicClosure (ResidueField (Localization.AtPrime (Ideal.span {q}))))).ncard + 1

theorem galoisHasSwap_of_simpleBranch (P : (Rξ m₁ m₂ m₃)[X]) (h : SimpleBranch P) : GaloisHasSwap P := by
  obtain ⟨q, w, _, hq0, hlc, hres, hw, hmorse⟩ := h
  exact galoisHasSwap_of_simple P q hq0 hlc w hres hw hmorse

/-- **B5.5** `roots_independent` (outline statement) from double transitivity and a simple branch of the
discriminant, for large primes -/
theorem roots_independent_of_simpleBranch (T : Trio m₁ m₂ m₃) (l : Fin 3)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) (hwa : T.A.mass < width T 1 f) (c₀ : ℝ)
    (hgal : ∀ (Q : ℕ), Q.Prime → f.totalDegree < Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      ∀ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P → P.coeff 0 ≠ 0 →
        GaloisTwoTransitive P ∧ SimpleBranch P) :
    ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
        let Xf := digitFamily lo hi (fun a u => ξ (a, u))
        let P := rootPoly Q f Xf
        let M := ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (hi a - lo a)
        ∀ R ⊆ nzRoots P, (R.card : ℤ) = M →
          ∀ Y : Idx m₁ m₂ m₃ → ℂ[X],
            (∀ a, listOf a ≠ l → Y a = 0) →
            (∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) →
            (∀ t ∈ R, (jacPoly Q f l Xf Y).eval t = 0) → ∀ a, Y a = 0 :=
  roots_independent_of_galois T l f hf hwa c₀ fun Q hQ hQf lo hi hW L P hP hP0 =>
    let h := hgal Q hQ hQf lo hi hW L P hP hP0
    ⟨h.1, galoisHasSwap_of_simpleBranch P h.2⟩

end Circle.Mono
