import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.Integral

/-!
# Derivations with prescribed values on algebraically independent elements (B3.8)

`exists_derivation_of_algebraicIndependent`: over a field `k` of characteristic zero, algebraically independent
elements `x_i` of an extension field `F` and any `c_i ∈ F` have a derivation `∂ : F → F` over `k` with
`∂ x_i = c_i`. (Extend to a transcendence basis `B`; `F` is formally étale over `k[B]`, so derivations of
`k[B]` extend, by `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`.)
-/

open MvPolynomial TensorProduct

noncomputable section

namespace S3

variable {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]

/-- a formally étale extension of a polynomial ring extends derivations -/
theorem exists_derivation_of_formallyEtale {A : Type*} [CommRing A] [Algebra k A] [Algebra A F]
    [IsScalarTower k A F] [Algebra.FormallyEtale A F] (D : Derivation k A F) :
    ∃ D' : Derivation k F F, ∀ a, D' (algebraMap A F a) = D a := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A F
  let φ : F ⊗[A] Ω[A⁄k] →ₗ[F] F := LinearMap.liftBaseChange F D.liftKaehlerDifferential
  refine ⟨(φ ∘ₗ e.symm.toLinearMap).compDer (KaehlerDifferential.D k F), fun a => ?_⟩
  show φ (e.symm (KaehlerDifferential.D k F (algebraMap A F a))) = D a
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  show LinearMap.liftBaseChange F D.liftKaehlerDifferential (1 ⊗ₜ KaehlerDifferential.D k A a) = D a
  rw [LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]

theorem exists_derivation_of_transcendenceBasis {B : Set F}
    (hB : IsTranscendenceBasis k ((↑) : B → F)) (c : B → F) :
    ∃ D : Derivation k F F, ∀ b : B, D b = c b := by
  let A := MvPolynomial B k
  let f : A →ₐ[k] F := aeval ((↑) : B → F)
  have hf : Function.Injective f := hB.1
  letI : Algebra A F := f.toRingHom.toAlgebra
  have : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hfa : ∀ a, algebraMap A F a = f a := fun _ => rfl
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 hf
  letI := FractionRing.liftAlgebra A F
  let K := FractionRing A
  have : IsScalarTower A K F := FractionRing.isScalarTower_liftAlgebra A F
  have halgA : Algebra.IsAlgebraic A F := by
    have h1 := hB.isAlgebraic
    refine ⟨fun y => ?_⟩
    obtain ⟨p, hp, hpy⟩ := h1.isAlgebraic y
    -- transport along `A ≃ adjoin`
    let e : A ≃ₐ[k] Algebra.adjoin k (Set.range ((↑) : B → F)) := hB.1.aevalEquiv
    refine ⟨p.map e.symm.toRingEquiv.toRingHom, ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff e.symm.injective).2 hp
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [Polynomial.aeval_def] at hpy
      convert hpy using 2
      ext a
      show f (e.symm a) = (a : F)
      have := congrArg Subtype.val (e.apply_symm_apply a)
      rw [← this]
      exact (hB.1.algebraMap_aevalEquiv _).symm
  have halg : Algebra.IsAlgebraic K F := (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := K)).1 halgA
  have : CharZero K := charZero_of_injective_algebraMap (R := k) (A := K) (algebraMap k K).injective
  have : Algebra.IsSeparable K F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale K F := Algebra.FormallyEtale.of_isSeparable K F
  have : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale A F := Algebra.FormallyEtale.comp A K F
  obtain ⟨D, hD⟩ := exists_derivation_of_formallyEtale (k := k) (F := F) (A := A) (mkDerivation k c)
  refine ⟨D, fun b => ?_⟩
  have := hD (X b)
  rw [mkDerivation_X, hfa, show f (X b) = (b : F) from aeval_X _ _] at this
  exact this

/-- **derivations with prescribed values on algebraically independent elements** -/
theorem exists_derivation_of_algebraicIndependent {ι : Type*} {x : ι → F} (hx : AlgebraicIndependent k x)
    (c : ι → F) : ∃ D : Derivation k F F, ∀ i, D (x i) = c i := by
  classical
  obtain ⟨B, hxB, hB⟩ := exists_isTranscendenceBasis_superset hx.to_subtype_range
  obtain ⟨D, hD⟩ := exists_derivation_of_transcendenceBasis hB
    (fun b => if h : ∃ i, x i = b then c h.choose else 0)
  refine ⟨D, fun i => ?_⟩
  have h := hD ⟨x i, hxB ⟨i, rfl⟩⟩
  have hex : ∃ j, x j = x i := ⟨i, rfl⟩
  simp only [hex, dite_true] at h
  rw [h, hx.injective hex.choose_spec]

end S3
