import P.S45.OnePoleDefs
import P.S45.OnePoleCoeff
import P.Curve.GenericVal

/-!
# S45/OnePoleEmbed — block T, part T2b: a point of `C_Q` gives a field carrying `F = ℂ(p)(T)` and `K̄`

`exists_point_embedding`: for a field `L` receiving `𝕃[T]/(T^Q − z)` and a valuation ring `V` of `L` containing the
constants, the field `Ω = \overline{L(p)}` carries `F` (`T ↦ t`, `p ↦ p`) and `K̄` (extending `𝕃 → L` and
`x ↦ G(t)ᵗ p`) compatibly, with a valuation ring which is generic in `p` over `V`.

Helpers: `eval₂_root_eq_zero` (`t` is transcendental over `ℂ`), `poly_coeff_inj`, `linSubst_injective` (an invertible
linear substitution is injective), `laurent_eval₂_injective`, `exists_ringHom_extension`.
-/

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

/-- the root `t` of `T^Q = z` is transcendental over `ℂ` -/
theorem eval₂_root_eq_zero {𝕃 L : Type*} [Field 𝕃] [Algebra ℂ 𝕃] [Field L] (z : 𝕃) (hz : Transcendental ℂ z)
    (Q : ℕ) (f : Polynomial 𝕃) (hf : f = Polynomial.X ^ Q - Polynomial.C z) (φ : AdjoinRoot f →+* L)
    (r : Polynomial ℂ)
    (hr : r.eval₂ ((φ.comp (AdjoinRoot.of f)).comp (algebraMap ℂ 𝕃)) (φ (AdjoinRoot.root f)) = 0) :
    r = 0 := by
  by_contra hr0
  let _ : Algebra ℂ L := ((φ.comp (AdjoinRoot.of f)).comp (algebraMap ℂ 𝕃)).toAlgebra
  have h1 : IsAlgebraic ℂ (φ (AdjoinRoot.root f)) := ⟨r, hr0, hr⟩
  have h2 : IsAlgebraic ℂ (φ (AdjoinRoot.root f) ^ Q) := h1.pow Q
  let g : 𝕃 →ₐ[ℂ] L := { φ.comp (AdjoinRoot.of f) with commutes' := fun c => rfl }
  have hg : Function.Injective g := (φ.comp (AdjoinRoot.of f)).injective
  have h3 : φ (AdjoinRoot.root f) ^ Q = g z := by
    have h4 := AdjoinRoot.eval₂_root f
    conv at h4 => lhs; arg 3; rw [hf]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at h4
    rw [← map_pow, h4]
    rfl
  rw [h3] at h2
  exact hz ((isAlgebraic_algHom_iff g hg).1 h2)

/-- a polynomial in `T` over `ℂ[p]` vanishing at a transcendental `t ∈ L` is zero -/
theorem poly_coeff_inj {L : Type*} [Field L] {I : Type*} (c0 : ℂ →+* L) (t : L)
    (ht : ∀ r : Polynomial ℂ, r.eval₂ c0 t = 0 → r = 0) (q : Polynomial (MvPolynomial I ℂ))
    (hq : q.eval₂ (MvPolynomial.map c0) (MvPolynomial.C t) = 0) : q = 0 := by
  classical
  ext i β
  have h1 : ∀ r : Polynomial ℂ, r.eval₂ c0 t = 0 → r.coeff i = 0 := fun r hr => by rw [ht r hr]; simp
  have h2 := h1 (∑ k ∈ q.support, Polynomial.monomial k ((q.coeff k).coeff β)) (by
    have h3 := congrArg (fun p : MvPolynomial I L => p.coeff β) hq
    simp only [Polynomial.eval₂_eq_sum, Polynomial.sum, MvPolynomial.coeff_sum] at h3
    rw [Polynomial.eval₂_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h3.trans (by simp))
    rw [Polynomial.eval₂_monomial, ← MvPolynomial.C_pow, mul_comm (MvPolynomial.map c0 _), MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map, mul_comm])
  rw [Polynomial.finsetSum_coeff] at h2
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply] at h2
  rw [Finset.sum_ite_eq q.support i] at h2
  by_cases hi : i ∈ q.support
  · rw [ite_eq_left hi] at h2
    rw [h2]; simp
  · rw [Polynomial.notMem_support_iff.1 hi]; simp

/-- an invertible linear substitution is injective -/
theorem linSubst_injective {L : Type*} [Field L] {I : Type*} [Fintype I] [DecidableEq I] (G : Matrix I I L)
    (hG : G.det ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := L) (fun a => ∑ a', MvPolynomial.X a' * MvPolynomial.C (G a' a)) :
      MvPolynomial I L → MvPolynomial I L) := by
  have key : (MvPolynomial.aeval (R := L) (fun a => ∑ a', MvPolynomial.X a' * MvPolynomial.C (G⁻¹ a' a))).comp
      (MvPolynomial.aeval (R := L) (fun a => ∑ a', MvPolynomial.X a' * MvPolynomial.C (G a' a))) =
      AlgHom.id L (MvPolynomial I L) := by
    refine MvPolynomial.algHom_ext fun a => ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, AlgHom.id_apply]
    have h1 : ∀ a' : I, MvPolynomial.aeval (R := L)
        (fun a => ∑ a', MvPolynomial.X a' * MvPolynomial.C (G⁻¹ a' a))
        ((MvPolynomial.X a' : MvPolynomial I L) * MvPolynomial.C (G a' a)) =
        ∑ a'' : I, MvPolynomial.X a'' * MvPolynomial.C (G⁻¹ a'' a' * G a' a) := by
      intro a'
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [MvPolynomial.C_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun a' _ => h1 a', Finset.sum_comm]
    have h2 : ∀ a'' : I, ∑ a' : I, (MvPolynomial.X a'' : MvPolynomial I L) * MvPolynomial.C (G⁻¹ a'' a' * G a' a) =
        MvPolynomial.X a'' * MvPolynomial.C ((1 : Matrix I I L) a'' a) := by
      intro a''
      rw [← Finset.mul_sum, ← map_sum, ← Matrix.mul_apply,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG)]
    rw [Finset.sum_congr rfl fun a'' _ => h2 a'']
    simp [Matrix.one_apply]
  intro x y hxy
  have := congrArg (MvPolynomial.aeval (R := L) (fun a => ∑ a', MvPolynomial.X a' * MvPolynomial.C (G⁻¹ a' a))) hxy
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, key] at this
  exact this

/-- evaluation of Laurent polynomials over a fraction field at an element transcendental over the base ring is
injective -/
theorem laurent_eval₂_injective {A F Ω : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field Ω] (g : F →+* Ω) (u : Ωˣ)
    (h : ∀ q : Polynomial A, q.eval₂ (g.comp (algebraMap A F)) (u : Ω) = 0 → q = 0) :
    Function.Injective (LaurentPolynomial.eval₂ g u) := by
  let _ : Algebra F Ω := g.toAlgebra
  let _ : Algebra A Ω := (g.comp (algebraMap A F)).toAlgebra
  have _ : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htr : Transcendental F (u : Ω) := by
    intro hal
    obtain ⟨q, hq0, hq⟩ := (IsFractionRing.isAlgebraic_iff A F Ω).2 hal
    exact hq0 (h q hq)
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  have h1 : Polynomial.eval₂ g (u : Ω) f' = 0 := by
    rw [← LaurentPolynomial.eval₂_toLaurent, hf', map_mul, hf, zero_mul]
  have h2 : f' = 0 := (transcendental_iff.1 htr) f' h1
  rw [h2, map_zero] at hf'
  exact (LaurentPolynomial.isUnit_T n).mul_left_eq_zero.1 hf'.symm

/-- extension of a homomorphism of a domain to an algebraic extension field, with values in an algebraically closed
field -/
theorem exists_ringHom_extension {A Kb Ω : Type*} [CommRing A] [IsDomain A] [Field Kb] [Field Ω] [IsAlgClosed Ω]
    (e : A →+* Kb) (σ : A →+* Ω) (he : Function.Injective e) (hσ : Function.Injective σ)
    (halg : ∀ x : Kb, ∃ p : Polynomial A, p ≠ 0 ∧ p.eval₂ e x = 0) :
    ∃ ψ : Kb →+* Ω, ∀ a, ψ (e a) = σ a := by
  let _ : Algebra A Kb := e.toAlgebra
  let _ : Algebra A Ω := σ.toAlgebra
  have _ : FaithfulSMul A Kb := (faithfulSMul_iff_algebraMap_injective A Kb).mpr he
  have _ : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective A Ω).mpr hσ
  have _ : Algebra.IsAlgebraic A Kb := ⟨fun x => by obtain ⟨p, hp, h⟩ := halg x; exact ⟨p, hp, h⟩⟩
  exact ⟨((IsAlgClosed.lift : Kb →ₐ[A] Ω) : Kb →+* Ω), fun a => (IsAlgClosed.lift : Kb →ₐ[A] Ω).commutes a⟩

set_option synthInstance.maxHeartbeats 200000 in
open Polynomial in
/-- **block T, part T2b**: a point `(L, φ, V)` of `C_Q` (with `ℂ ⊆ V`) gives a field `Ω` carrying
`F = ℂ(p)(T)` and `K̄` compatibly, with a valuation ring which is generic in `p` over `V` -/
theorem exists_point_embedding {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n)
    (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (hdet : (GA T Q cl).det ≠ 0)
    (L : Type) [Field L] (φ : AdjoinRoot (X ^ Q - C (zL ED s₀) : (LField ED s₀)[X]) →+* L)
    (V : ValuationSubring L)
    (hV : ∀ c : ℂ, φ (AdjoinRoot.of _ (algebraMap ℂ (LField ED s₀) c)) ∈ V) :
    ∃ (Ω : Type) (_ : Field Ω) (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : L →+* Ω)
      (W : ValuationSubring Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) ∧
      (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) ∧
      ι TF = j (φ (AdjoinRoot.root _)) ∧
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → ι (cF x) ∈ W ∧ (ι (cF x))⁻¹ ∈ W) ∧
      (∀ y : L, j y ∈ W ↔ y ∈ V) ∧
      (∀ g : MvPolynomial (Idx m₁ m₂ m₃) L,
        MvPolynomial.eval₂ j (fun a => ι (pF a)) g ∈ W → ∀ β, g.coeff β ∈ V) := by
  classical
  let R := MvPolynomial (Idx m₁ m₂ m₃) L
  let K := FractionRing R
  let Ω := AlgebraicClosure K
  let aRΩ : R →+* Ω := (algebraMap K Ω).comp (algebraMap R K)
  have haRΩ : Function.Injective aRΩ := (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
  let j : L →+* Ω := aRΩ.comp MvPolynomial.C
  let o𝕃 : LField ED s₀ →+* L := φ.comp (AdjoinRoot.of _)
  let c0 : ℂ →+* L := o𝕃.comp (algebraMap ℂ (LField ED s₀))
  let t : L := φ (AdjoinRoot.root _)
  have htQ : t ^ Q = o𝕃 (zL ED s₀) := by
    have h4 := AdjoinRoot.eval₂_root (X ^ Q - C (zL ED s₀) : (LField ED s₀)[X])
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at h4
    show φ (AdjoinRoot.root _) ^ Q = φ (AdjoinRoot.of _ (zL ED s₀))
    rw [← map_pow, h4]
  have httr : ∀ r : ℂ[X], r.eval₂ c0 t = 0 → r = 0 := fun r hr =>
    eval₂_root_eq_zero (zL ED s₀) (zL_transcendental ED s₀) Q _ rfl φ r hr
  have ht0 : t ≠ 0 := by
    intro h0
    have := httr X (by rw [Polynomial.eval₂_X]; exact h0)
    exact Polynomial.X_ne_zero this
  -- `ι`
  let ιp : MvPolynomial (Idx m₁ m₂ m₃) ℂ →+* Ω := aRΩ.comp (MvPolynomial.map c0)
  have hιp : Function.Injective ιp := haRΩ.comp (MvPolynomial.map_injective _ c0.injective)
  let ιFp : Fp m₁ m₂ m₃ →+* Ω := IsFractionRing.lift hιp
  have hιFp : ∀ n, ιFp (algebraMap _ _ n) = ιp n := IsFractionRing.lift_algebraMap hιp
  have hjt0 : j t ≠ 0 := (map_ne_zero j).2 ht0
  let u : Ωˣ := Units.mk0 (j t) hjt0
  let ιL : LaurentPolynomial (Fp m₁ m₂ m₃) →+* Ω := LaurentPolynomial.eval₂ ιFp u
  have hιL : Function.Injective ιL := by
    refine laurent_eval₂_injective (A := MvPolynomial (Idx m₁ m₂ m₃) ℂ) ιFp u fun q hq => ?_
    have h1 : ιFp.comp (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃)) = aRΩ.comp (MvPolynomial.map c0) :=
      RingHom.ext hιFp
    rw [h1] at hq
    have h2 : (u : Ω) = aRΩ (MvPolynomial.C t) := rfl
    rw [h2, ← Polynomial.hom_eval₂] at hq
    exact poly_coeff_inj c0 t httr q (haRΩ (hq.trans (map_zero aRΩ).symm))
  let ι : FTA m₁ m₂ m₃ →+* Ω := IsFractionRing.lift hιL
  have hιalg : ∀ f, ι (algebraMap _ _ f) = ιL f := IsFractionRing.lift_algebraMap hιL
  have hιT : ι TF = j t := by
    show ι (algebraMap _ _ (LaurentPolynomial.T 1)) = _
    rw [hιalg]
    show LaurentPolynomial.eval₂ ιFp u (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
    rfl
  have hιcF : ∀ x, ι (cF x) = ιFp x := by
    intro x
    show ι (algebraMap _ _ (LaurentPolynomial.C x)) = _
    rw [hιalg]
    exact LaurentPolynomial.eval₂_C _ _ _
  have hιpF : ∀ a, ι (pF a) = aRΩ (MvPolynomial.X a) := by
    intro a
    show ι (cF _) = _
    rw [hιcF, hιFp]
    show aRΩ (MvPolynomial.map c0 (MvPolynomial.X a)) = _
    rw [MvPolynomial.map_X]
  have hFpC : ∀ c : ℂ, ιFp (algebraMap ℂ (Fp m₁ m₂ m₃) c) = j (c0 c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃), hιFp]
    show aRΩ (MvPolynomial.map c0 (algebraMap ℂ _ c)) = _
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    rfl
  have hιcC : ∀ c : ℂ, ι (cC c) = j (c0 c) := by
    intro c
    show ι (cF (algebraMap ℂ _ c)) = _
    rw [hιcF, hFpC]
  -- the grid matrix over `L`
  have hGex : ∀ a' a, ∃ g : L, ιL (gridL T Q cl a' a) = j g := by
    intro a' a
    unfold gridL
    split_ifs
    · refine ⟨∑ u' ∈ T.digitsOfArc Q cl a,
        c0 (zeta Q ^ ((jIndex a' : ℤ) * u') / T.Dprime Q cl (listOf a) u') * t ^ u', ?_⟩
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [map_mul, map_mul, map_zpow₀]
      show LaurentPolynomial.eval₂ ιFp u _ * LaurentPolynomial.eval₂ ιFp u _ = _
      rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, hFpC, Units.val_zpow_eq_zpow_val]
      rfl
    · exact ⟨0, by rw [map_zero, map_zero]⟩
  choose Gf hGf using hGex
  let Gm : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L := Matrix.of Gf
  have hιG : ∀ a' a, ι (GA T Q cl a' a) = j (Gm a' a) := by
    intro a' a
    show ι (algebraMap _ _ (gridL T Q cl a' a)) = _
    rw [hιalg]
    exact hGf a' a
  have hGdet : Gm.det ≠ 0 := by
    intro h0
    apply hdet
    apply ι.injective
    have h1 : ι.mapMatrix (GA T Q cl) = j.mapMatrix Gm := by
      ext a' a
      exact hιG a' a
    rw [RingHom.map_det, h1, ← RingHom.map_det, h0, map_zero, map_zero]
  have hιxA : ∀ a, ι (xA T Q cl a) = aRΩ (∑ a', MvPolynomial.X a' * MvPolynomial.C (Gm a' a)) := by
    intro a
    unfold xA
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_mul, map_mul, hιpF, hιG]
    rfl
  -- `ψb`
  let A := MvPolynomial (Idx m₁ m₂ m₃) (LField ED s₀)
  let e : A →+* Kbar m₁ m₂ m₃ :=
    MvPolynomial.eval₂Hom (algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃)) xBar
  let σ : A →+* Ω := MvPolynomial.eval₂Hom (j.comp o𝕃) (fun a => ι (xA T Q cl a))
  let τ : A →+* R := MvPolynomial.eval₂Hom (MvPolynomial.C.comp o𝕃)
    (fun a => ∑ a', MvPolynomial.X a' * MvPolynomial.C (Gm a' a))
  have e_C : ∀ x : LField ED s₀, e (MvPolynomial.C x) = (x : Kbar m₁ m₂ m₃) :=
    fun x => MvPolynomial.eval₂Hom_C _ _ _
  have e_X : ∀ a, e (MvPolynomial.X a) = xBar a := fun a => MvPolynomial.eval₂Hom_X' _ _ _
  have σ_C : ∀ x : LField ED s₀, σ (MvPolynomial.C x) = j (o𝕃 x) := fun x => MvPolynomial.eval₂Hom_C _ _ _
  have σ_X : ∀ a, σ (MvPolynomial.X a) = ι (xA T Q cl a) := fun a => MvPolynomial.eval₂Hom_X' _ _ _
  have τ_C : ∀ x : LField ED s₀, τ (MvPolynomial.C x) = MvPolynomial.C (o𝕃 x) :=
    fun x => MvPolynomial.eval₂Hom_C _ _ _
  have τ_X : ∀ a, τ (MvPolynomial.X a) = ∑ a', MvPolynomial.X a' * MvPolynomial.C (Gm a' a) :=
    fun a => MvPolynomial.eval₂Hom_X' _ _ _
  have hστ : σ = aRΩ.comp τ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun a => ?_)
    · rw [RingHom.comp_apply, σ_C, τ_C]
      rfl
    · rw [RingHom.comp_apply, σ_X, τ_X]
      exact hιxA a
  have hτ : Function.Injective τ := by
    have h1 : ∀ g : A, τ g = MvPolynomial.aeval (R := L)
        (fun a => ∑ a', MvPolynomial.X a' * MvPolynomial.C (Gm a' a)) (MvPolynomial.map o𝕃 g) := by
      intro g
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.algebraMap_eq]
      rfl
    intro x y hxy
    rw [h1, h1] at hxy
    exact MvPolynomial.map_injective _ o𝕃.injective (linSubst_injective Gm hGdet hxy)
  have hσ : Function.Injective σ := by
    rw [hστ]; exact haRΩ.comp hτ
  have he : Function.Injective e := by
    let incl : LField ED s₀ →+* algZ m₁ m₂ m₃ :=
      { toFun := fun x => ⟨x, (mem_LField.1 x.2).2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hincl : Function.Injective incl := fun x y h =>
      Subtype.ext (show ((incl x : algZ m₁ m₂ m₃) : Kbar m₁ m₂ m₃) = incl y from congrArg Subtype.val h)
    have h1 : ∀ g : A, e g = MvPolynomial.aeval (R := algZ m₁ m₂ m₃) xBar (MvPolynomial.map incl g) := by
      intro g
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rfl
    have h2 := (algebraicIndependent_iff_injective_aeval.1 (indep_algZ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)))
    intro x y hxy
    rw [h1, h1] at hxy
    exact MvPolynomial.map_injective _ hincl (h2 hxy)
  let hA : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* A :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℂ (LField ED s₀)))
      (fun o => Option.elim o (MvPolynomial.C (zL ED s₀)) MvPolynomial.X)
  have hA_C : ∀ c : ℂ, hA (MvPolynomial.C c) = MvPolynomial.C (algebraMap ℂ (LField ED s₀) c) :=
    fun c => MvPolynomial.eval₂Hom_C _ _ _
  have hA_none : hA (MvPolynomial.X none) = MvPolynomial.C (zL ED s₀) := MvPolynomial.eval₂Hom_X' _ _ _
  have hA_some : ∀ a, hA (MvPolynomial.X (some a)) = MvPolynomial.X a := fun a => MvPolynomial.eval₂Hom_X' _ _ _
  have hehA : e.comp hA = algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kbar m₁ m₂ m₃) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · rw [RingHom.comp_apply, hA_C, e_C, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kbar m₁ m₂ m₃)]
      rfl
    · rw [IsScalarTower.algebraMap_apply _ (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)]
      rcases o with _ | a
      · rw [RingHom.comp_apply, hA_none, e_C]
        rfl
      · rw [RingHom.comp_apply, hA_some, e_X]
        rfl
  have hpolyBar : ∀ f, e (hA f) = polyBar f := by
    intro f
    have := congrArg (fun h => h f) hehA
    simp only [RingHom.comp_apply] at this
    rw [this, IsScalarTower.algebraMap_apply _ (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)]
    rfl
  have hhA : Function.Injective hA := by
    intro x y hxy
    have := congrArg e hxy
    rw [hpolyBar, hpolyBar] at this
    exact polyZ_injective this
  have halg : ∀ x : Kbar m₁ m₂ m₃, ∃ p : Polynomial A, p ≠ 0 ∧ p.eval₂ e x = 0 := by
    intro x
    obtain ⟨p, hp, hpx⟩ := (IsFractionRing.isAlgebraic_iff (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
      (Kbar m₁ m₂ m₃)).2 (Algebra.IsAlgebraic.isAlgebraic x)
    refine ⟨p.map hA, fun h => hp (Polynomial.map_injective _ hhA (h.trans (Polynomial.map_zero hA).symm)), ?_⟩
    rw [Polynomial.eval₂_map, hehA]
    exact hpx
  obtain ⟨ψb, hψb⟩ := exists_ringHom_extension (Ω := Ω) e σ he hσ halg
  -- the valuation ring
  obtain ⟨W₀, hW1, hW2, hW3⟩ := CirclePlan.Curve.exists_generic_valuationSubring V (Idx m₁ m₂ m₃)
  obtain ⟨W, hW⟩ := CirclePlan.Curve.exists_valuationSubring_extension (algebraMap K Ω) W₀
  have hWR : ∀ g : R, aRΩ g ∈ W ↔ algebraMap R K g ∈ W₀ := fun g => hW _
  have hunitC : ∀ c : ℂ, c ≠ 0 → c0 c ∉ V.nonunits := by
    intro c hc hnu
    have h1 : V.valuation (c0 c) < 1 := V.mem_nonunits_iff.1 hnu
    have h2 : V.valuation (c0 c⁻¹) ≤ 1 := (V.valuation_le_one_iff _).2 (hV _)
    have h3 : V.valuation (c0 c) * V.valuation (c0 c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have h4 : V.valuation (c0 c) * V.valuation (c0 c⁻¹) ≤ V.valuation (c0 c) * 1 := mul_le_mul' le_rfl h2
    rw [h3, mul_one] at h4
    exact absurd h1 (not_lt.2 h4)
  have hunit : ∀ n : MvPolynomial (Idx m₁ m₂ m₃) ℂ, n ≠ 0 → ιp n ∈ W ∧ (ιp n)⁻¹ ∈ W := by
    intro n hn
    have hc : ∀ β, (MvPolynomial.map c0 n).coeff β ∈ V := fun β => by
      rw [MvPolynomial.coeff_map]; exact hV _
    obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 hn
    refine ⟨(hWR _).2 (hW1 _ hc), ?_⟩
    have h1 := hW2 _ hc ⟨β, by rw [MvPolynomial.coeff_map]; exact hunitC _ hβ⟩
    show (algebraMap K Ω (algebraMap R K (MvPolynomial.map c0 n)))⁻¹ ∈ W
    rw [← map_inv₀]
    exact (hW _).2 h1
  refine ⟨Ω, inferInstance, ι, ψb, j, W, ?_, ?_, hιT, ?_, ?_, ?_⟩
  · intro f
    rw [← hpolyBar, hψb]
    have sA_C : ∀ c : ℂ, substA T Q cl (MvPolynomial.C c) = cC c := fun c => MvPolynomial.eval₂Hom_C _ _ _
    have sA_X : ∀ o, substA T Q cl (MvPolynomial.X o) = Option.elim o (TF ^ Q) (xA T Q cl) :=
      fun o => MvPolynomial.eval₂Hom_X' _ _ _
    have h1 : σ.comp hA = ι.comp (substA T Q cl) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
      · rw [RingHom.comp_apply, RingHom.comp_apply, hA_C, σ_C, sA_C, hιcC]
        rfl
      · rw [RingHom.comp_apply, RingHom.comp_apply, sA_X]
        rcases o with _ | a
        · rw [hA_none, σ_C]
          show _ = ι (TF ^ Q)
          rw [map_pow, hιT, ← map_pow, htQ]
        · rw [hA_some, σ_X]
          rfl
    exact congrArg (fun h => h f) h1
  · intro x
    rw [← e_C, hψb, σ_C]
    rfl
  · intro x hx
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Idx m₁ m₂ m₃) ℂ) x
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hx (by rw [map_zero, zero_div])
    rw [hιcF, map_div₀, hιFp, hιFp]
    obtain ⟨hn1, hn2⟩ := hunit n hn0
    obtain ⟨hd1, hd2⟩ := hunit d hd0
    refine ⟨?_, ?_⟩
    · rw [div_eq_mul_inv]; exact W.mul_mem _ _ hn1 hd2
    · rw [inv_div, div_eq_mul_inv]; exact W.mul_mem _ _ hd1 hn2
  · intro y
    rw [show j y = aRΩ (MvPolynomial.C y) from rfl, hWR]
    constructor
    · intro h
      have := hW3 _ h 0
      rwa [MvPolynomial.coeff_zero_C] at this
    · intro h
      refine hW1 _ fun β => ?_
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact h
      · exact V.zero_mem
  · intro g hg
    have h1 : MvPolynomial.eval₂Hom j (fun a => ι (pF a)) = aRΩ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun a => ?_)
      · rw [MvPolynomial.eval₂Hom_C]; rfl
      · rw [MvPolynomial.eval₂Hom_X', hιpF]
    have h2 : MvPolynomial.eval₂ j (fun a => ι (pF a)) g = aRΩ g := congrArg (fun h => h g) h1
    rw [h2, hWR] at hg
    exact hW3 g hg

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.exists_point_embedding
