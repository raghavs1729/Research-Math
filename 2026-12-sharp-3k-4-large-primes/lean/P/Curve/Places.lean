import P.Poly.CurveModel

/-!
# The curve hypothesis of B4.13 reduced to the fundamental equality

`FunctionFieldPlaces F Pt` is the smallest textbook input: points `Pt` with integer orders `ord_P` on `F^×`
(multiplicative, trivial on `ℂ^×`, finitely many nonzero values for each `f`), `F` finite over `ℂ(f)` for every
transcendental `f`, and the **fundamental equality** `Σ_{ord_P f > 0} ord_P f = [F : ℂ(f)]`
(the number of zeros of `f`, with multiplicity, is the degree of `f`).
References: Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Prop. 1.1.15 (`[F : K(x)] < ∞`),
Cor. 1.3.4 (finitely many zeros and poles), Thm. 1.4.11 (`deg (x)₀ = deg (x)_∞ = [F : K(x)]`); for compact
Riemann surfaces, Forster, *Lectures on Riemann Surfaces*, Thm. 4.24.

`toCurve` builds the named hypothesis `CurveFunctionField F Pt` of `P/Poly/CurveModel.lean` from it: the pole
count is the zero count of `f⁻¹` (`ℂ(f⁻¹) = ℂ(f)`), so `deg div f = 0`; a transcendental `f` has
`[F : ℂ(f)] ≥ 1` zeros, so `div f = 0` forces `f` algebraic, hence constant (`ℂ` is algebraically closed);
one simple zero gives `[F : ℂ(w)] = 1`, i.e. `F = ℂ(w)`.
-/

open IntermediateField Finset

namespace CirclePlan.Curve

/-- **Places of a function field of one variable over `ℂ`, with the fundamental equality** -/
structure FunctionFieldPlaces (F : Type*) [Field F] [Algebra ℂ F] (Pt : Type*) where
  ord : Pt → F → ℤ
  ord_mul : ∀ P (f g : F), f ≠ 0 → g ≠ 0 → ord P (f * g) = ord P f + ord P g
  ord_algebraMap : ∀ P (c : ℂ), c ≠ 0 → ord P (algebraMap ℂ F c) = 0
  finite_support : ∀ f : F, f ≠ 0 → (Function.support fun P => ord P f).Finite
  finiteDimensional : ∀ f : F, Transcendental ℂ f → FiniteDimensional ℂ⟮f⟯ F
  deg_zeros : ∀ f : F, Transcendental ℂ f → ∀ s : Finset Pt, (∀ P, ord P f ≠ 0 → P ∈ s) →
    ∑ P ∈ s.filter (fun P => 0 < ord P f), ord P f = Module.finrank ℂ⟮f⟯ F

namespace FunctionFieldPlaces

variable {F Pt : Type*} [Field F] [Algebra ℂ F] (H : FunctionFieldPlaces F Pt)

theorem ord_one (P : Pt) : H.ord P 1 = 0 := by simpa using H.ord_algebraMap P 1 one_ne_zero

theorem ord_inv (P : Pt) {f : F} (hf : f ≠ 0) : H.ord P f⁻¹ = -H.ord P f := by
  have h := H.ord_mul P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ord_one] at h
  omega

/-- an element algebraic over `ℂ` is a constant -/
theorem eq_algebraMap_of_not_transcendental {f : F} (hf : ¬ Transcendental ℂ f) :
    ∃ c : ℂ, f = algebraMap ℂ F c := by
  have hint : IsIntegral ℂ f := (not_not.mp hf).isIntegral
  have : Algebra.IsAlgebraic ℂ ℂ⟮f⟯ := isAlgebraic_adjoin_simple hint
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic ℂ⟮f⟯
  have hmem : f ∈ (⊥ : IntermediateField ℂ F) := hbot ▸ mem_adjoin_simple_self ℂ f
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  exact ⟨c, hc.symm⟩

theorem ord_eq_zero_of_not_transcendental {f : F} (hf0 : f ≠ 0) (hf : ¬ Transcendental ℂ f) (P : Pt) :
    H.ord P f = 0 := by
  obtain ⟨c, rfl⟩ := eq_algebraMap_of_not_transcendental hf
  exact H.ord_algebraMap P c (fun h => hf0 (by rw [h, map_zero]))

theorem adjoin_inv (f : F) : ℂ⟮f⁻¹⟯ = ℂ⟮f⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self ℂ f)
  · rw [adjoin_simple_le_iff]
    have := inv_mem (mem_adjoin_simple_self ℂ f⁻¹)
    rwa [inv_inv] at this

/-- the pole count: `Σ_{ord_P f < 0} (−ord_P f) = [F : ℂ(f)]` -/
theorem deg_poles {f : F} (hf : Transcendental ℂ f) (s : Finset Pt) (hs : ∀ P, H.ord P f ≠ 0 → P ∈ s) :
    ∑ P ∈ s.filter (fun P => H.ord P f < 0), -H.ord P f = Module.finrank ℂ⟮f⟯ F := by
  have hf0 : f ≠ 0 := fun h => hf (h ▸ isAlgebraic_zero)
  have hfi : Transcendental ℂ f⁻¹ := fun h => hf (by simpa using h.inv)
  have h := H.deg_zeros f⁻¹ hfi s (fun P hP => hs P (by rw [H.ord_inv P hf0] at hP; omega))
  rw [adjoin_inv] at h
  rw [← h]
  refine sum_congr ?_ fun P _ => (H.ord_inv P hf0).symm
  ext P; simp [mem_filter, H.ord_inv P hf0]

open Classical in
/-- the divisor of `f` (zero for `f = 0`) -/
noncomputable def divisor (f : F) : Pt →₀ ℤ :=
  if hf : f = 0 then 0 else Finsupp.ofSupportFinite (fun P => H.ord P f) (H.finite_support f hf)

theorem divisor_apply {f : F} (hf : f ≠ 0) (P : Pt) : H.divisor f P = H.ord P f := by
  simp [divisor, hf, Finsupp.ofSupportFinite_coe]

theorem mem_support_divisor {f : F} (hf : f ≠ 0) {P : Pt} : P ∈ (H.divisor f).support ↔ H.ord P f ≠ 0 := by
  rw [Finsupp.mem_support_iff, H.divisor_apply hf]

theorem sum_divisor {f : F} (hf : f ≠ 0) :
    (H.divisor f).sum (fun _ n => n) = ∑ P ∈ (H.divisor f).support, H.ord P f :=
  sum_congr rfl fun P _ => H.divisor_apply hf P

/-- the named hypothesis of B4.13, from the fundamental equality -/
noncomputable def toCurve : CirclePlan.Poly.CurveFunctionField F Pt where
  divisor := H.divisor
  divisor_mul f g hf hg := by
    ext P
    rw [add_apply, H.divisor_apply (mul_ne_zero hf hg), H.divisor_apply hf, H.divisor_apply hg,
      H.ord_mul P f g hf hg]
  divisor_algebraMap c hc := by
    ext P
    rw [H.divisor_apply ((map_ne_zero _).mpr hc), H.ord_algebraMap P c hc, zero_apply]
  deg_divisor f hf := by
    rw [H.sum_divisor hf]
    by_cases ht : Transcendental ℂ f
    · have hs : ∀ P, H.ord P f ≠ 0 → P ∈ (H.divisor f).support := fun P hP => (H.mem_support_divisor hf).mpr hP
      have hz := H.deg_zeros f ht _ hs
      have hp := H.deg_poles ht _ hs
      rw [← sum_filter_add_sum_filter_not _ (fun P => 0 < H.ord P f)]
      have hneg : ∑ P ∈ (H.divisor f).support.filter (fun P => ¬ 0 < H.ord P f), H.ord P f =
          ∑ P ∈ (H.divisor f).support.filter (fun P => H.ord P f < 0), H.ord P f := by
        symm; apply sum_subset
        · intro P hP; simp only [mem_filter] at hP ⊢; exact ⟨hP.1, by have := hP.2; omega⟩
        · intro P hP hP'
          simp only [mem_filter, not_and, not_lt] at hP hP'
          have h2 := hP' hP.1
          have h1 := hP.2
          omega
      rw [hneg, hz]
      have : ∑ P ∈ (H.divisor f).support.filter (fun P => H.ord P f < 0), H.ord P f =
          -(Module.finrank ℂ⟮f⟯ F : ℤ) := by
        rw [← hp, ← sum_neg_distrib]; simp
      rw [this]; ring
    · exact sum_eq_zero fun P _ => H.ord_eq_zero_of_not_transcendental hf ht P
  eq_algebraMap_of_divisor_eq_zero f hf h0 := by
    by_cases ht : Transcendental ℂ f
    · exfalso
      have : FiniteDimensional ℂ⟮f⟯ F := H.finiteDimensional f ht
      have hz := H.deg_zeros f ht ∅ (fun P hP => by
        have := congrArg (· P) h0; simp only [H.divisor_apply hf, zero_apply] at this
        exact absurd this hP)
      simp only [filter_empty, sum_empty] at hz
      have := Module.finrank_pos (R := ℂ⟮f⟯) (M := F)
      omega
    · exact eq_algebraMap_of_not_transcendental ht
  adjoin_eq_top_of_divisor w P₀ P₁ hP hw := by
    classical
    have hB : (Finsupp.single P₀ 1 - Finsupp.single P₁ 1 : Pt →₀ ℤ) ≠ 0 := by
      intro h; have := congrArg (· P₀) h; simp [hP] at this
    have hw0 : w ≠ 0 := by
      rintro rfl; apply hB; rw [← hw]; simp [divisor]
    have ht : Transcendental ℂ w := by
      intro ht; apply hB; rw [← hw]; ext P
      rw [H.divisor_apply hw0, H.ord_eq_zero_of_not_transcendental hw0 (not_not.mpr ht), zero_apply]
    have hord : ∀ P, H.ord P w = (Finsupp.single P₀ 1 - Finsupp.single P₁ 1 : Pt →₀ ℤ) P := fun P => by
      rw [← H.divisor_apply hw0, hw]
    have hz := H.deg_zeros w ht {P₀, P₁} (fun P hP => by
      rw [hord] at hP
      by_contra hP'
      simp only [mem_insert, mem_singleton, not_or] at hP'
      simp [Ne.symm hP'.1, Ne.symm hP'.2] at hP)
    have hfil : ({P₀, P₁} : Finset Pt).filter (fun P => 0 < H.ord P w) = {P₀} := by
      ext P
      simp only [mem_filter, mem_insert, mem_singleton, hord]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · subst h; simp [hP] at h'
      · rintro rfl; simp [hP]
    rw [hfil, sum_singleton, hord] at hz
    simp [hP] at hz
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast hz.symm)

end FunctionFieldPlaces

end CirclePlan.Curve
