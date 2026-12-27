import P.Curve.GaloisFull
import P.S5.MonoContent
import P.S5.RootsIndep

/-!
# Mono/Join — **B5.5s**: a symmetric Galois group gives `MonodromyTransfer`

Joins the general theorem `CirclePlan.Curve.monodromyTransfer_of_fullGalois` (P/Curve/MonoTransfer) to the
section 5 form. `monodromyTransfer_of_galoisSymmetric` has the statement of the proposition of the same
name in S5/MonoStatements, verbatim, and is proved.
-/

open Polynomial

noncomputable section

namespace Circle.Mono

open Circle Circle.S5 Circle.S5c

variable {m₁ m₂ m₃ : ℕ}

/-- the full symmetric group on the roots is `n`-transitive for every `n` -/
theorem fullGalois_of_galoisSymmetric (P : (Rξ m₁ m₂ m₃)[X]) (hG : GaloisSymmetric P) :
    CirclePlan.Curve.FullGalois (redK P) := by
  apply CirclePlan.Curve.fullGalois_of_range_eq_top
  rw [MonoidHom.range_eq_top]
  intro π
  obtain ⟨g, hg⟩ := hG π
  obtain ⟨σ, hσ⟩ := Gal.restrict_surjective (redK P) (redK P).SplittingField g
  refine ⟨σ, Equiv.ext fun x => Subtype.ext ?_⟩
  rw [CirclePlan.Curve.resHom_apply, ← hg, ← hσ, Gal.galActionHom_restrict]

/-- a nonzero resultant with the derivative gives separability over `ℂ(ξ)` -/
theorem separable_of_resultant (P : (Rξ m₁ m₂ m₃)[X]) (hP : P ≠ 0)
    (hsep : resultant P (derivative P) ≠ 0) : (redK P).Separable := by
  set φ := algebraMap (Rξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃)
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have h1 : resultant (P.map φ) (derivative (P.map φ)) = φ (resultant P (derivative P)) := by
    have h := resultant_map_map P (derivative P) P.natDegree (derivative P).natDegree φ
    rw [derivative_map, natDegree_map_eq_of_injective hinj P,
      natDegree_map_eq_of_injective hinj (derivative P)]
    exact h
  by_contra hc
  have h2 := resultant_eq_zero_iff.mpr ⟨Or.inl ((Polynomial.map_ne_zero_iff hinj).mpr hP), hc⟩
  rw [h2] at h1
  exact hsep ((map_eq_zero_iff φ hinj).mp h1.symm)

/-- **B5.5s** (section 5 statement, verbatim): a symmetric Galois group of `𝒫̃` gives
`MonodromyTransfer` -/
theorem monodromyTransfer_of_galoisSymmetric (Q : ℕ) [Fact Q.Prime] (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0)
    (hsep : resultant P (derivative P) ≠ 0) (hG : GaloisSymmetric P) :
    MonodromyTransfer Q f lo hi := by
  intro ι _ E H1
  have key : ∀ ξ : Idx m₁ m₂ m₃ × ℤ → ℂ,
      nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))) =
        CirclePlan.Curve.nzRoots' ((genRoot Q lo hi f).map (MvPolynomial.eval ξ)) := fun ξ => by
    rw [← genSpec_genRoot, genSpec_apply]; rfl
  simp only [key, genSpec_apply] at H1 ⊢
  exact CirclePlan.Curve.monodromyTransfer_of_fullGalois _ P L hP hP0
    (separable_of_resultant P (fun h => hP0 (by rw [h, coeff_zero])) hsep)
    (fullGalois_of_galoisSymmetric P hG) ι E H1

end Circle.Mono
