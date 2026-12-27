import P.Curve.Library

/-!
# L1, step F1: a function field of one variable is finite over `ℂ(f)` for every transcendental `f`

`{z}` is a transcendence basis of `F/ℂ` (`F` finite over `ℂ(z)`); an algebraically independent `{f}` extends to a
transcendence basis, which has one element, so `F` is algebraic over `ℂ(f)`; then `F ⊇ ℂ(f)(z) ⊇ ℂ(f)` with
`F` finite over `ℂ(z) ⊆ ℂ(f)(z)` and `z` algebraic over `ℂ(f)`.
-/

open IntermediateField
open scoped algebraAdjoinAdjoin

namespace CirclePlan.Curve

universe u

variable {F : Type u} [Field F] [Algebra ℂ F]

theorem isTranscendenceBasis_single {z : F} (hz : Transcendental ℂ z) (hfin : FiniteDimensional ℂ⟮z⟯ F) :
    IsTranscendenceBasis ℂ (fun _ : Unit => z) := by
  have hind : AlgebraicIndependent ℂ (fun _ : Unit => z) := algebraicIndependent_unique_type_iff.mpr hz
  refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have hrange : Set.range (fun _ : Unit => z) = {z} := Set.range_const
  rw [hrange]
  have : Algebra.IsAlgebraic ℂ⟮z⟯ F := Algebra.IsAlgebraic.of_finite _ _
  exact (isAlgebraic_adjoin_iff_top (F := ℂ) (s := {z})).mp this

theorem isAlgebraic_adjoin_of_transcendental {z f : F} (hz : Transcendental ℂ z)
    (hfin : FiniteDimensional ℂ⟮z⟯ F) (hf : Transcendental ℂ f) : Algebra.IsAlgebraic ℂ⟮f⟯ F := by
  have hbz := isTranscendenceBasis_single hz hfin
  have hind : AlgebraicIndepOn ℂ id ({f} : Set F) :=
    algebraicIndependent_unique_type_iff.mpr hf
  obtain ⟨t, hft, ht⟩ := exists_isTranscendenceBasis_superset hind
  have hcard := hbz.lift_cardinalMk_eq ht
  simp only [Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one, Cardinal.lift_one] at hcard
  have h1 : Cardinal.mk t = 1 := by
    have := hcard.symm
    rwa [Cardinal.lift_eq_one] at this
  have hsub : Subsingleton t := (Cardinal.eq_one_iff_unique.mp h1).1
  have htf : t = {f} := by
    refine Set.Subsingleton.eq_singleton_of_mem ?_ (hft rfl)
    intro a ha b hb
    have := hsub.elim ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Subtype.val this
  subst htf
  have := ht.isAlgebraic_field
  rwa [Subtype.range_coe] at this

/-- **F1**: `F` is finite over `ℂ(f)` for every transcendental `f` -/
theorem finiteDimensional_of_transcendental {z f : F} (hz : Transcendental ℂ z)
    (hfin : FiniteDimensional ℂ⟮z⟯ F) (hf : Transcendental ℂ f) : FiniteDimensional ℂ⟮f⟯ F := by
  classical
  have halg := isAlgebraic_adjoin_of_transcendental hz hfin hf
  have hzi : IsIntegral ℂ⟮f⟯ z := (halg.isAlgebraic z).isIntegral
  let E : IntermediateField ℂ⟮f⟯ F := ℂ⟮f⟯⟮z⟯
  have hE : FiniteDimensional ℂ⟮f⟯ E := IntermediateField.adjoin.finiteDimensional hzi
  have hle : ℂ⟮z⟯ ≤ E.restrictScalars ℂ := by
    rw [adjoin_simple_le_iff]; exact mem_adjoin_simple_self ℂ⟮f⟯ z
  let b := Module.finBasis ℂ⟮z⟯ F
  have htop : Submodule.span E (Set.range b) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : b.repr x i • b i = (⟨(b.repr x i : F), hle (b.repr x i).2⟩ : E) • b i := by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hEF : FiniteDimensional E F :=
    ⟨⟨Finset.univ.image b, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact htop⟩⟩
  exact FiniteDimensional.trans ℂ⟮f⟯ E F

end CirclePlan.Curve
