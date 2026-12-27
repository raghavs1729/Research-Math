import P.Mono.PointDVR
import P.Mono.SwapS5

/-!
# Mono/SwapPoint — **B5.5g2** `GaloisHasSwap` from a simple tangency at one point

The source's transposition (w2-a89.tex, proof of the focal roots lemma, "Monodromy"): coefficients `ξ₀` where
`P_{ξ₀}` has a double root `t₀`, the other roots simple, the leading coefficient nonzero, and `P(t₀)` has
nonzero differential in the coefficients. Then `Gal(P̃ / ℂ(ξ))` contains a transposition
(`galoisHasSwap_of_point`). Proof: `exists_swap_of_value` (Mono/SwapInertia) over the DVR of the order of
vanishing at `ξ₀` (Mono/PointDVR), with `t = t₀`: `P(t₀)` is a uniformizer (order one at `ξ₀`), `P'(t₀)` lies
in the maximal ideal, and the reduction of `P` is `P_{ξ₀}` (at most one collision).
-/

open Polynomial IsLocalRing

noncomputable section

namespace Circle.Mono

open Circle Circle.S5 Circle.S5c CirclePlan.Mono

variable {σ : Type*} (ξ₀ : σ → ℂ)

/-- the inclusion of `ℂ[σ]` into the valuation ring of the order valuation at `ξ₀` -/
def toVR : MvPolynomial σ ℂ →+* (VAt ξ₀).valuationSubring :=
  (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))).codRestrict
    (VAt ξ₀).valuationSubring.toSubring fun F => by
      show VAt ξ₀ _ ≤ 1
      rw [VAt_algebraMap]; exact vAt_le_one ξ₀ F

theorem toVR_coe (F : MvPolynomial σ ℂ) :
    ((toVR ξ₀ F : (VAt ξ₀).valuationSubring) : FractionRing (MvPolynomial σ ℂ)) =
      algebraMap _ _ F := rfl

theorem VAt_toVR (F : MvPolynomial σ ℂ) : VAt ξ₀ (toVR ξ₀ F : FractionRing (MvPolynomial σ ℂ)) = vAt ξ₀ F := by
  rw [toVR_coe, VAt_algebraMap]

theorem isUnit_toVR {F : MvPolynomial σ ℂ} (hF : MvPolynomial.eval ξ₀ F ≠ 0) : IsUnit (toVR ξ₀ F) :=
  (Valuation.valuationSubring.integers (VAt ξ₀)).isUnit_of_one' (by
    show VAt ξ₀ (toVR ξ₀ F : FractionRing (MvPolynomial σ ℂ)) = 1
    rw [VAt_toVR, vAt_eq_one_iff]; exact hF)

theorem toVR_mem_maximalIdeal {F : MvPolynomial σ ℂ} (hF : MvPolynomial.eval ξ₀ F = 0) :
    toVR ξ₀ F ∈ maximalIdeal (VAt ξ₀).valuationSubring := by
  rw [Valuation.mem_maximalIdeal_iff, VAt_toVR]; exact vAt_lt_one_of_eval_eq_zero ξ₀ F hF

theorem irreducible_toVR {F : MvPolynomial σ ℂ} (i : σ) (h0 : MvPolynomial.eval ξ₀ F = 0)
    (hi : MvPolynomial.eval ξ₀ (MvPolynomial.pderiv i F) ≠ 0) : Irreducible (toVR ξ₀ F) := by
  have hv : VAt ξ₀ (toVR ξ₀ F : FractionRing (MvPolynomial σ ℂ)) = WithZero.exp (-1) := by
    rw [VAt_toVR]; exact vAt_eq_exp_neg_one ξ₀ F h0 i hi
  have hint := Valuation.valuationSubring.integers (VAt ξ₀)
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := hint.one_of_isUnit hu
    rw [show (algebraMap (VAt ξ₀).valuationSubring (FractionRing (MvPolynomial σ ℂ))) (toVR ξ₀ F) =
      (toVR ξ₀ F : FractionRing (MvPolynomial σ ℂ)) from rfl, hv] at this
    exact absurd this (by simp)
  · have hab' : VAt ξ₀ (a : FractionRing (MvPolynomial σ ℂ)) * VAt ξ₀ (b : FractionRing _) =
        WithZero.exp (-1) := by
      rw [← map_mul, ← hv, hab]; rfl
    have ha1 : VAt ξ₀ (a : FractionRing (MvPolynomial σ ℂ)) ≤ 1 := a.2
    have hb1 : VAt ξ₀ (b : FractionRing (MvPolynomial σ ℂ)) ≤ 1 := b.2
    have ha0 : VAt ξ₀ (a : FractionRing (MvPolynomial σ ℂ)) ≠ 0 := fun h => by
      rw [h, zero_mul] at hab'; exact WithZero.exp_ne_zero hab'.symm
    have hb0 : VAt ξ₀ (b : FractionRing (MvPolynomial σ ℂ)) ≠ 0 := fun h => by
      rw [h, mul_zero] at hab'; exact WithZero.exp_ne_zero hab'.symm
    rw [← WithZero.exp_log ha0, WithZero.exp_le_one_iff] at ha1
    rw [← WithZero.exp_log hb0, WithZero.exp_le_one_iff] at hb1
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log hb0, ← WithZero.exp_add, WithZero.exp_inj] at hab'
    rcases (by omega : WithZero.log (VAt ξ₀ (a : FractionRing (MvPolynomial σ ℂ))) = 0 ∨
      WithZero.log (VAt ξ₀ (b : FractionRing (MvPolynomial σ ℂ))) = 0) with h | h
    · left; apply hint.isUnit_of_one'
      show VAt ξ₀ (a : FractionRing (MvPolynomial σ ℂ)) = 1
      rw [← WithZero.exp_log ha0, h, WithZero.exp_zero]
    · right; apply hint.isUnit_of_one'
      show VAt ξ₀ (b : FractionRing (MvPolynomial σ ℂ)) = 1
      rw [← WithZero.exp_log hb0, h, WithZero.exp_zero]

theorem algebraMap_toVR_residue (E : Type*) [Field E]
    [Algebra (ResidueField (VAt ξ₀).valuationSubring) E] (F : MvPolynomial σ ℂ) :
    algebraMap (ResidueField (VAt ξ₀).valuationSubring) E (residue _ (toVR ξ₀ F)) =
      algebraMap (ResidueField (VAt ξ₀).valuationSubring) E
        (residue _ (toVR ξ₀ (MvPolynomial.C (MvPolynomial.eval ξ₀ F)))) := by
  congr 1
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  exact toVR_mem_maximalIdeal ξ₀ (by simp)

variable {m₁ m₂ m₃ : ℕ}

/-- **B5.5g2** (the source's simple tangency): `GaloisHasSwap P` from one point `ξ₀` where `lc(P) ≠ 0`,
`P_{ξ₀}` has a double root `t₀` and at most one collision of roots (at least `deg P − 1` distinct roots), and
`∂_i (P(t₀))(ξ₀) ≠ 0` for some coefficient `i` -/
theorem galoisHasSwap_of_point (P : (Rξ m₁ m₂ m₃)[X]) (ξ₀ : Idx m₁ m₂ m₃ × ℤ → ℂ) (t₀ : ℂ)
    (hlc : MvPolynomial.eval ξ₀ P.leadingCoeff ≠ 0)
    (hroot : (P.map (MvPolynomial.eval ξ₀)).eval t₀ = 0)
    (hdouble : (derivative (P.map (MvPolynomial.eval ξ₀))).eval t₀ = 0)
    (i : Idx m₁ m₂ m₃ × ℤ)
    (hgrad : MvPolynomial.eval ξ₀ (MvPolynomial.pderiv i (P.eval (MvPolynomial.C t₀))) ≠ 0)
    (hmorse : P.natDegree ≤ (P.map (MvPolynomial.eval ξ₀)).roots.toFinset.card + 1) :
    GaloisHasSwap P := by
  classical
  have : Nonempty (Idx m₁ m₂ m₃ × ℤ) := ⟨i⟩
  set Rv := (VAt ξ₀).valuationSubring
  set φ := toVR ξ₀
  have hev : ∀ (Q : (Rξ m₁ m₂ m₃)[X]) (a : ℂ),
      (Q.map (MvPolynomial.eval ξ₀)).eval a = MvPolynomial.eval ξ₀ (Q.eval (MvPolynomial.C a)) := by
    intro Q a
    rw [eval_map, ← eval₂_at_apply (MvPolynomial.eval ξ₀) (MvPolynomial.C a), MvPolynomial.eval_C]
  have hP0 : P ≠ 0 := fun h => hlc (by rw [h, leadingCoeff_zero, map_zero])
  set Pr : Rv[X] := P.map φ
  have hcu : IsUnit (φ P.leadingCoeff) := isUnit_toVR ξ₀ hlc
  set u := hcu.unit
  set f : Rv[X] := C (↑u⁻¹ : Rv) * Pr
  have hφinj : Function.Injective φ := fun a b h => IsFractionRing.injective (Rξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃)
    (congrArg Subtype.val h)
  have hPr_lc : Pr.leadingCoeff = ↑u := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hcu.ne_zero, IsUnit.unit_spec]
  have hPr_deg : Pr.natDegree = P.natDegree := natDegree_map_eq_of_injective hφinj P
  have hm : f.Monic := by
    rw [Monic, leadingCoeff_C_mul_of_isUnit (Units.isUnit _), hPr_lc, Units.inv_mul]
  have hf_deg : f.natDegree = P.natDegree := by
    rw [natDegree_C_mul_of_isUnit (Units.isUnit _), hPr_deg]
  -- the polynomial over `L`
  have : IsGalois (Kξ m₁ m₂ m₃) (redK P).SplittingField :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField, to_normal := inferInstance }
  have htowL : ∀ a : Rξ m₁ m₂ m₃, algebraMap Rv (redK P).SplittingField (φ a) =
      algebraMap (Kξ m₁ m₂ m₃) (redK P).SplittingField (algebraMap _ (Kξ m₁ m₂ m₃) a) := fun a => by
    rw [IsScalarTower.algebraMap_apply Rv (Kξ m₁ m₂ m₃) (redK P).SplittingField]; rfl
  have hcL : algebraMap Rv (redK P).SplittingField (↑u⁻¹ : Rv) ≠ 0 :=
    ((Units.isUnit _).map _).ne_zero
  have hfL : f.map (algebraMap Rv (redK P).SplittingField) =
      C (algebraMap Rv (redK P).SplittingField (↑u⁻¹ : Rv)) *
        (redK P).map (algebraMap (Kξ m₁ m₂ m₃) (redK P).SplittingField) := by
    simp only [f, Pr, redK, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    congr 2
  have hsplit : (f.map (algebraMap Rv (redK P).SplittingField)).Splits := by
    rw [hfL]; exact (SplittingField.splits _).C_mul _
  have hrootL : f.rootSet (redK P).SplittingField = (redK P).rootSet (redK P).SplittingField := by
    rw [rootSet_def, rootSet_def, aroots_def, aroots_def, hfL, roots_C_mul _ hcL]
  have hgen : Algebra.adjoin (Kξ m₁ m₂ m₃) (f.rootSet (redK P).SplittingField) = ⊤ := by
    rw [hrootL]; exact SplittingField.adjoin_rootSet _
  -- the value at `t₀`
  set t : Rv := φ (MvPolynomial.C t₀)
  have hft : ∀ Q : (Rξ m₁ m₂ m₃)[X], (Q.map φ).eval t = φ (Q.eval (MvPolynomial.C t₀)) := fun Q => by
    rw [eval_map, eval₂_at_apply]
  have ht : Irreducible (f.eval t) := by
    rw [eval_mul, eval_C, hft, irreducible_isUnit_mul (Units.isUnit _)]
    exact irreducible_toVR ξ₀ i (by rw [← hev]; exact hroot) hgrad
  have ht' : (derivative f).eval t ∈ maximalIdeal Rv := by
    rw [derivative_C_mul, eval_mul, eval_C, show derivative Pr = (derivative P).map φ from
      derivative_map P φ, hft]
    refine Ideal.mul_mem_left _ _ (toVR_mem_maximalIdeal ξ₀ ?_)
    rw [← hev, ← derivative_map]; exact hdouble
  -- the collision condition: the reduction of `P` is `P_{ξ₀}`
  have hmorse' : f.natDegree ≤
      (f.rootSet (AlgebraicClosure (ResidueField Rv))).ncard + 1 := by
    set E := AlgebraicClosure (ResidueField Rv)
    let ψ : ℂ →+* E := (algebraMap Rv E).comp (φ.comp MvPolynomial.C)
    have hψ : Function.Injective ψ := ψ.injective
    have hRE : ∀ F : Rξ m₁ m₂ m₃, algebraMap Rv E (φ F) = ψ (MvPolynomial.eval ξ₀ F) := fun F => by
      simp only [ψ, RingHom.comp_apply, IsScalarTower.algebraMap_apply Rv (ResidueField Rv) E]
      exact algebraMap_toVR_residue ξ₀ E F
    have hPE : Pr.map (algebraMap Rv E) = (P.map (MvPolynomial.eval ξ₀)).map ψ := by
      simp only [Pr, Polynomial.map_map]
      congr 1; exact RingHom.ext hRE
    have hf0 : f.map (algebraMap Rv E) ≠ 0 := (hm.map _).ne_zero
    have hsub : ψ '' ((P.map (MvPolynomial.eval ξ₀)).roots.toFinset : Set ℂ) ⊆ f.rootSet E := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : z ∈ (P.map (MvPolynomial.eval ξ₀)).roots := Multiset.mem_toFinset.mp hz
      have hzr := (mem_roots'.mp hz').2
      rw [mem_rootSet', ← eval_map_algebraMap]
      refine ⟨hf0, ?_⟩
      rw [show f = C (↑u⁻¹ : Rv) * Pr from rfl, Polynomial.map_mul, eval_mul, hPE]
      apply mul_eq_zero_of_right
      rw [eval_map, eval₂_at_apply, hzr, map_zero]
    have h1 := Set.ncard_le_ncard hsub (rootSet_finite f E)
    rw [Set.ncard_image_of_injective _ hψ, Set.ncard_coe_finset] at h1
    exact hf_deg ▸ le_trans hmorse (Nat.add_le_add_right h1 1)
  letI : Algebra ℚ Rv := ((φ.comp MvPolynomial.C).comp (algebraMap ℚ ℂ)).toAlgebra
  obtain ⟨σ', a, ha, b, hb, hab, hσa, hσb, hfix⟩ :=
    exists_swap_of_value (K := Kξ m₁ m₂ m₃) f hm hsplit hgen t ht ht' hmorse'
  rw [hrootL] at ha hb hfix
  refine ⟨Gal.galActionHom (redK P) (redK P).SplittingField
      (Gal.restrict (redK P) (redK P).SplittingField σ'), ⟨_, rfl⟩,
    ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h), ?_⟩⟩
  refine Equiv.ext fun z => Subtype.ext ?_
  rw [Gal.galActionHom_restrict]
  by_cases hza : z = ⟨a, ha⟩
  · subst hza; rw [Equiv.swap_apply_left]; exact hσa
  by_cases hzb : z = ⟨b, hb⟩
  · subst hzb; rw [Equiv.swap_apply_right]; exact hσb
  rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  exact hfix z z.2 (fun h => hza (Subtype.ext h)) (fun h => hzb (Subtype.ext h))

/-- the source's simple tangency for `P̃` at one point of coefficient space -/
def SimplePoint (P : (Rξ m₁ m₂ m₃)[X]) : Prop :=
  ∃ (ξ₀ : Idx m₁ m₂ m₃ × ℤ → ℂ) (t₀ : ℂ) (i : Idx m₁ m₂ m₃ × ℤ),
    MvPolynomial.eval ξ₀ P.leadingCoeff ≠ 0 ∧ (P.map (MvPolynomial.eval ξ₀)).eval t₀ = 0 ∧
    (derivative (P.map (MvPolynomial.eval ξ₀))).eval t₀ = 0 ∧
    MvPolynomial.eval ξ₀ (MvPolynomial.pderiv i (P.eval (MvPolynomial.C t₀))) ≠ 0 ∧
    P.natDegree ≤ (P.map (MvPolynomial.eval ξ₀)).roots.toFinset.card + 1

theorem galoisHasSwap_of_simplePoint (P : (Rξ m₁ m₂ m₃)[X]) (h : SimplePoint P) : GaloisHasSwap P := by
  obtain ⟨ξ₀, t₀, i, h1, h2, h3, h4, h5⟩ := h
  exact galoisHasSwap_of_point P ξ₀ t₀ h1 h2 h3 i h4 h5

/-- **B5.5** `roots_independent` (outline statement) from double transitivity and the source's simple
tangency, for large primes -/
theorem roots_independent_of_simplePoint (T : Trio m₁ m₂ m₃) (l : Fin 3)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) (hwa : T.A.mass < width T 1 f) (c₀ : ℝ)
    (hgal : ∀ (Q : ℕ), Q.Prime → f.totalDegree < Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      ∀ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P → P.coeff 0 ≠ 0 →
        GaloisTwoTransitive P ∧ SimplePoint P) :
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
    ⟨h.1, galoisHasSwap_of_simplePoint P h.2⟩

end Circle.Mono
