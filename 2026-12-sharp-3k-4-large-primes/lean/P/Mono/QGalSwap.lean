import P.Mono.SwapPoint
import P.QE.GaloisBlocks

/-!
# Mono/QGalSwap — (G2) per phase for the quarter: a transposition inside each phase fixing all other roots

Source: paper w3-roots.tex, proof of `lem:w3-phases` (l.80–83): "the transposition argument there (a double root
of `P_l` at a point of `{F_l = 0}` with `d_x F_l ≠ 0` and no other phase vanishing, split along a transverse
line) exchanges two roots of `P_l` and fixes all other roots of all phases"; the argument referred to is
w2-a89.tex l.117–125 ("Monodromy").

* `exists_swap_of_sq_fix`: the inertia transposition of Mono/SwapInertia (copied), with
  one more conclusion: it fixes every root of any monic factor whose reduction has distinct roots (an inertia
  element fixes residues, and distinct roots of such a factor have distinct residues).
* `swap_of_point_fix`: the point form (Mono/SwapPoint's `galoisHasSwap_of_point`, copied and extended), for
  `P = P_j · G`: the transposition fixes every root of `G` when `G_{ξ₀}` has distinct roots.
* `PhaseSimplePoint`: the source's simple tangency for one phase; **named input** `QSimplePoint` (eventual form).
* `phaseSwap_of_simplePoint`: `PhaseSwap` of QE/GaloisBlocks from `PhaseSimplePoint` for every phase.
-/

open Polynomial IsLocalRing

noncomputable section

namespace CirclePlan.Mono

section inertia

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℚ R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]

/-- **L.swap, core** (Serre, Topics in Galois Theory, §4.4): if over every prime of the integral closure
above the maximal ideal some uniformizer lies in the square of the prime (ramification), and the reduction of
`f` has at most one collision of roots, some Galois automorphism acts on the roots as a transposition -/
theorem exists_swap_of_sq_fix (f : R[X]) (hm : f.Monic) (hsplit : (f.map (algebraMap R L)).Splits)
    (hgen : Algebra.adjoin K (f.rootSet L) = ⊤)
    (hsq : ∀ P : Ideal (integralClosure R L), P.IsPrime → P.under R = maximalIdeal R →
      (f.map (algebraMap R (integralClosure R L))).Splits →
      ∃ r : R, Irreducible r ∧ algebraMap R (integralClosure R L) r ∈ P ^ 2)
    (hmorse : f.natDegree ≤
      (f.rootSet (AlgebraicClosure (ResidueField R))).ncard + 1) :
    ∃ σ : L ≃ₐ[K] L, ∃ a ∈ f.rootSet L, ∃ b ∈ f.rootSet L, a ≠ b ∧ σ a = b ∧ σ b = a ∧
      (∀ c ∈ f.rootSet L, c ≠ a → c ≠ b → σ c = c) ∧
      ∀ h : R[X], h.Monic → h ∣ f →
        h.natDegree ≤ (h.rootSet (AlgebraicClosure (ResidueField R))).ncard →
        ∀ c ∈ h.rootSet L, σ c = c := by
  classical
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr (by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K))
  -- the integral closure
  let S := ↥(integralClosure R L)
  have : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  have : Module.Finite R S := IsIntegralClosure.finite R K L S
  have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  have : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree R L
  have : Module.Flat R S := inferInstance
  let : MulSemiringAction Gal(L/K) S := IsIntegralClosure.MulSemiringAction R K L S
  have : IsGaloisGroup Gal(L/K) R S := IsGaloisGroup.of_isFractionRing _ _ _ K L
  have hSL : Function.Injective (algebraMap S L) := IsIntegralClosure.algebraMap_injective S R L
  have hsmul : ∀ (g : Gal(L/K)) (x : S), algebraMap S L (g • x) = g (algebraMap S L x) :=
    fun g x => algebraMap_galRestrict_apply R g x
  -- roots in `S` and in `L`
  have hrootL : ∀ x : S, x ∈ f.rootSet S ↔ algebraMap S L x ∈ f.rootSet L := by
    intro x
    have hf0 : f ≠ 0 := hm.ne_zero
    rw [mem_rootSet_of_ne hf0, mem_rootSet_of_ne hf0, aeval_algebraMap_apply,
      map_eq_zero_iff _ hSL]
  have hlift : ∀ y ∈ f.rootSet L, ∃ x : S, algebraMap S L x = y := by
    intro y hy
    have hint : IsIntegral R y := ⟨f, hm, by
      rw [← aeval_def]; exact (mem_rootSet_of_ne hm.ne_zero).mp hy⟩
    exact IsIntegralClosure.isIntegral_iff.mp hint
  have hsS : (f.map (algebraMap R S)).Splits := by
    refine Splits.of_splits_map_of_injective hSL ?_ ?_
    · rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    · intro y hy
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hy
      have hy' : y ∈ f.rootSet L := by
        rw [mem_rootSet', ← eval_map_algebraMap]
        exact ⟨(hm.map _).ne_zero, (mem_roots (hm.map _).ne_zero).mp hy⟩
      obtain ⟨x, hx⟩ := hlift y hy'
      exact ⟨x, hx⟩
  -- the prime `P`
  set p := maximalIdeal R
  obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (p.primesOver S))
  obtain ⟨r, hdisc, hr2⟩ := hsq P hPp (Ideal.over_def P p).symm hsS
  have hp : p = Ideal.span {r} := (IsDiscreteValuationRing.irreducible_iff_uniformizer r).mp hdisc
  have hmap : p.map (algebraMap R S) = Ideal.span {algebraMap R S r} := by
    rw [hp, Ideal.map_span, Set.image_singleton]
  have hrP : algebraMap R S r ∈ P := Ideal.pow_le_self two_ne_zero hr2
  have hr0 : algebraMap R S r ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R S)]; exact hdisc.ne_zero
  have hmap0 : p.map (algebraMap R S) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]; exact hr0
  have hP0 : P ≠ ⊥ := fun h => hr0 (by rw [h] at hrP; exact (Submodule.mem_bot _).mp hrP)
  have hPtop : P ≠ ⊤ := hPp.ne_top
  -- `e ≥ 2`
  have he : 2 ≤ P.ramificationIdx R := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P hmap0]
    refine (Ideal.finiteMultiplicity hPtop hmap0).le_multiplicity_of_pow_dvd ?_
    rw [Ideal.dvd_iff_le, hmap, Ideal.span_le, Set.singleton_subset_iff]
    exact hr2
  -- separable residue fields (characteristic zero)
  have : CharZero p.ResidueField := ⟨fun a b h => by
    have hφ := ((algebraMap R p.ResidueField).comp (algebraMap ℚ R)).injective
    exact Nat.cast_injective (R := ℚ) (hφ (by simpa using h))⟩
  have : Algebra.HasSeparableResidueFieldsAt R S p := inferInstance
  have hcard : Nat.card (P.inertia Gal(L/K)) = P.ramificationIdx R := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn p P,
      Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/K)]
  obtain ⟨g, hg, hg1⟩ : ∃ g ∈ P.inertia Gal(L/K), g ≠ 1 := by
    by_contra h
    push Not at h
    have : P.inertia Gal(L/K) = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr h
    rw [this, Subgroup.card_bot] at hcard
    omega
  -- the Morse condition at `P`
  have hPmax : P.IsMaximal := hPp.isMaximal hP0
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  let : Algebra (ResidueField R) (S ⧸ P) := Ideal.Quotient.algebraOfLiesOver P p
  have : IsScalarTower R (ResidueField R) (S ⧸ P) := Ideal.Quotient.isScalarTower_of_liesOver R P p
  have : Algebra.IsIntegral (ResidueField R) (S ⧸ P) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver P p
  have : FaithfulSMul (ResidueField R) (S ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (ResidueField R) (S ⧸ P)).injective
  have : Module.IsTorsionFree (ResidueField R) (S ⧸ P) := FaithfulSMul.to_isTorsionFree _ _
  have : Algebra.IsAlgebraic (ResidueField R) (S ⧸ P) := Algebra.IsIntegral.isAlgebraic
  let φ₀ : (S ⧸ P) →ₐ[ResidueField R] AlgebraicClosure (ResidueField R) := IsAlgClosed.lift
  let φ : (S ⧸ P) →ₐ[R] AlgebraicClosure (ResidueField R) := φ₀.restrictScalars R
  have hsP : (f.map (algebraMap R (S ⧸ P))).Splits := by
    rw [IsScalarTower.algebraMap_eq R S (S ⧸ P), ← Polynomial.map_map]
    exact hsS.map _
  have himg := hsP.image_rootSet_of_map_ne_zero φ (hm.map _).ne_zero
  have hcount : (f.rootSet S).ncard ≤ (f.rootSet (S ⧸ P)).ncard + 1 := by
    have h1 : (f.rootSet S).ncard ≤ f.natDegree := ncard_rootSet_le f S
    have h2 : (f.rootSet (AlgebraicClosure (ResidueField R))).ncard ≤ (f.rootSet (S ⧸ P)).ncard := by
      rw [← himg]; exact Set.ncard_image_le (rootSet_finite f _)
    omega
  -- Morse: `g` is the identity or a transposition on the roots
  rcases hsS.toPermHom_apply_eq_one_or_isSwap_of_ncard_le_of_mem_inertia P hcount g hg with h1 | hsw
  · exfalso
    apply hg1
    have hfix : ∀ y ∈ f.rootSet L, g y = y := by
      intro y hy
      obtain ⟨x, rfl⟩ := hlift y hy
      have hx : x ∈ f.rootSet S := (hrootL x).mpr hy
      have := congrArg (fun e => ((e ⟨x, hx⟩ : f.rootSet S) : S)) h1
      simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.coe_one, id_eq] at this
      rw [← hsmul, show g • x = x from this]
    have : (g : L →ₐ[K] L) = AlgHom.id K L := AlgHom.ext_of_adjoin_eq_top hgen fun y hy => hfix y hy
    ext y
    exact congrArg (fun e : L →ₐ[K] L => e y) this
  · obtain ⟨x, y, hxy, hgxy⟩ := hsw
    have hact : ∀ z : f.rootSet S, ((g • z : f.rootSet S) : S) = (Equiv.swap x y z : S) := fun z => by
      rw [← hgxy]; rfl
    refine ⟨g, algebraMap S L x, (hrootL x).mp x.2, algebraMap S L y, (hrootL y).mp y.2,
      fun h => hxy (Subtype.ext (hSL h)), ?_, ?_, ?_, ?_⟩
    · rw [← hsmul, ← rootSet.coe_smul, hact, Equiv.swap_apply_left]
    · rw [← hsmul, ← rootSet.coe_smul, hact, Equiv.swap_apply_right]
    · intro c hc hca hcb
      obtain ⟨z, rfl⟩ := hlift c hc
      have hz : z ∈ f.rootSet S := (hrootL z).mpr hc
      rw [← hsmul, show g • z = ((g • (⟨z, hz⟩ : f.rootSet S) : f.rootSet S) : S) from rfl, hact,
        Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => hca (by rw [show z = x from congrArg Subtype.val h])
      · exact fun h => hcb (by rw [show z = y from congrArg Subtype.val h])
    · -- the roots of a factor whose reduction has distinct roots are fixed (inertia)
      intro h hhm hdvd hsep c hc
      have hf0 : f ≠ 0 := hm.ne_zero
      have hh0 : h ≠ 0 := hhm.ne_zero
      have hcf : c ∈ f.rootSet L := by
        obtain ⟨k, hk⟩ := hdvd
        rw [mem_rootSet_of_ne hf0, hk, map_mul, (mem_rootSet_of_ne hh0).mp hc, zero_mul]
      obtain ⟨z, rfl⟩ := hlift c hcf
      have hrootLh : ∀ x : S, x ∈ h.rootSet S ↔ algebraMap S L x ∈ h.rootSet L := by
        intro x
        rw [mem_rootSet_of_ne hh0, mem_rootSet_of_ne hh0, aeval_algebraMap_apply,
          map_eq_zero_iff _ hSL]
      have hzh : z ∈ h.rootSet S := (hrootLh z).mpr hc
      have hgzh : g • z ∈ h.rootSet S := by
        rw [hrootLh, hsmul]
        rw [mem_rootSet_of_ne hh0] at hc ⊢
        rw [show g (algebraMap S L z) = ((g : L →ₐ[K] L).restrictScalars R) (algebraMap S L z) from rfl,
          aeval_algHom_apply, hc, map_zero]
      have hres : Ideal.Quotient.mk P (g • z) = Ideal.Quotient.mk P z :=
        Ideal.Quotient.eq.mpr (hg z)
      have hhS : (h.map (algebraMap R S)).Splits :=
        hsS.of_dvd (hm.map _).ne_zero (Polynomial.map_dvd _ hdvd)
      let mkA : S →ₐ[R] S ⧸ P := Ideal.Quotient.mkₐ R P
      have himg1 : mkA '' h.rootSet S = h.rootSet (S ⧸ P) :=
        hhS.image_rootSet_of_map_ne_zero mkA (hhm.map _).ne_zero
      have hhP : (h.map (algebraMap R (S ⧸ P))).Splits := by
        rw [IsScalarTower.algebraMap_eq R S (S ⧸ P), ← Polynomial.map_map]
        exact hhS.map _
      have himg2 : φ '' h.rootSet (S ⧸ P) = h.rootSet (AlgebraicClosure (ResidueField R)) :=
        hhP.image_rootSet_of_map_ne_zero φ (hhm.map _).ne_zero
      have himg : (fun x => φ (mkA x)) '' h.rootSet S =
          h.rootSet (AlgebraicClosure (ResidueField R)) := by
        rw [← himg2, ← himg1, Set.image_image]
      have hfin := rootSet_finite h S
      have hinj : Set.InjOn (fun x => φ (mkA x)) (h.rootSet S) := by
        refine Set.injOn_of_ncard_image_eq ?_ hfin
        have h1 := Set.ncard_image_le (f := fun x => φ (mkA x)) hfin
        have h2 := ncard_rootSet_le h S
        rw [himg] at h1 ⊢
        omega
      have hfix : g • z = z := hinj hgzh hzh (by
        show φ (mkA (g • z)) = φ (mkA z)
        rw [show mkA (g • z) = Ideal.Quotient.mk P (g • z) from rfl,
          show mkA z = Ideal.Quotient.mk P z from rfl, hres])
      rw [← hsmul, hfix]

/-- the simple tangency form of `exists_swap_of_sq_fix` -/
theorem exists_swap_of_value_fix (f : R[X]) (hm : f.Monic) (hsplit : (f.map (algebraMap R L)).Splits)
    (hgen : Algebra.adjoin K (f.rootSet L) = ⊤) (t : R) (ht : Irreducible (f.eval t))
    (ht' : (derivative f).eval t ∈ maximalIdeal R)
    (hmorse : f.natDegree ≤
      (f.rootSet (AlgebraicClosure (ResidueField R))).ncard + 1) :
    ∃ σ : L ≃ₐ[K] L, ∃ a ∈ f.rootSet L, ∃ b ∈ f.rootSet L, a ≠ b ∧ σ a = b ∧ σ b = a ∧
      (∀ c ∈ f.rootSet L, c ≠ a → c ≠ b → σ c = c) ∧
      ∀ h : R[X], h.Monic → h ∣ f →
        h.natDegree ≤ (h.rootSet (AlgebraicClosure (ResidueField R))).ncard →
        ∀ c ∈ h.rootSet L, σ c = c := by
  refine exists_swap_of_sq_fix f hm hsplit hgen (fun P hP hPu hsS => ⟨_, ht, ?_⟩) hmorse
  have hmem : ∀ x ∈ maximalIdeal R, algebraMap R (integralClosure R L) x ∈ P := fun x hx => by
    have : x ∈ P.under R := by rw [hPu]; exact hx
    exact this
  exact value_mem_sq f hm hsS P t (hmem _ ((mem_maximalIdeal _).mpr ht.not_isUnit)) (hmem _ ht')

end inertia

end CirclePlan.Mono

namespace Circle.Mono.QGal

open Circle Circle.S5 Circle.S5c CirclePlan.Mono

variable {m₁ m₂ m₃ : ℕ}

theorem swap_of_point_fix (P : (Rξ m₁ m₂ m₃)[X]) (ξ₀ : Idx m₁ m₂ m₃ × ℤ → ℂ) (t₀ : ℂ)
    (hlc : MvPolynomial.eval ξ₀ P.leadingCoeff ≠ 0)
    (hroot : (P.map (MvPolynomial.eval ξ₀)).eval t₀ = 0)
    (hdouble : (derivative (P.map (MvPolynomial.eval ξ₀))).eval t₀ = 0)
    (i : Idx m₁ m₂ m₃ × ℤ)
    (hgrad : MvPolynomial.eval ξ₀ (MvPolynomial.pderiv i (P.eval (MvPolynomial.C t₀))) ≠ 0)
    (hmorse : P.natDegree ≤ (P.map (MvPolynomial.eval ξ₀)).roots.toFinset.card + 1)
    (G : (Rξ m₁ m₂ m₃)[X]) (hGP : G ∣ P) (hGlc : MvPolynomial.eval ξ₀ G.leadingCoeff ≠ 0)
    (hGsep : G.natDegree ≤ (G.map (MvPolynomial.eval ξ₀)).roots.toFinset.card) :
    ∃ σ' : (redK P).SplittingField ≃ₐ[Kξ m₁ m₂ m₃] (redK P).SplittingField,
      ∃ a ∈ (redK P).rootSet (redK P).SplittingField, ∃ b ∈ (redK P).rootSet (redK P).SplittingField,
        a ≠ b ∧ σ' a = b ∧ σ' b = a ∧
        (∀ c ∈ (redK P).rootSet (redK P).SplittingField, c ≠ a → c ≠ b → σ' c = c) ∧
        ∀ c ∈ (redK G).rootSet (redK P).SplittingField, σ' c = c := by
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
  -- the factor `G`, normalized
  have hcG : IsUnit (φ G.leadingCoeff) := isUnit_toVR ξ₀ hGlc
  set uG := hcG.unit
  set Gr : Rv[X] := G.map φ
  set h : Rv[X] := C (↑uG⁻¹ : Rv) * Gr
  have hG0 : G ≠ 0 := fun h0 => hGlc (by rw [h0, leadingCoeff_zero, map_zero])
  have hGr_lc : Gr.leadingCoeff = ↑uG := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hcG.ne_zero, IsUnit.unit_spec]
  have hhm : h.Monic := by
    rw [Monic, leadingCoeff_C_mul_of_isUnit (Units.isUnit _), hGr_lc, Units.inv_mul]
  have hh_deg : h.natDegree = G.natDegree := by
    rw [natDegree_C_mul_of_isUnit (Units.isUnit _), natDegree_map_eq_of_injective hφinj]
  have hhf : h ∣ f := by
    obtain ⟨k, hk⟩ := hGP
    refine ⟨C (↑u⁻¹ * ↑uG : Rv) * k.map φ, ?_⟩
    simp only [f, h, Pr, Gr, hk, Polynomial.map_mul, map_mul]
    have e : (C (↑uG : Rv) : Rv[X]) * C (↑uG⁻¹ : Rv) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
    linear_combination (-(C (↑u⁻¹ : Rv) * G.map φ * k.map φ)) * e
  have hhsep : h.natDegree ≤ (h.rootSet (AlgebraicClosure (ResidueField Rv))).ncard := by
    set E := AlgebraicClosure (ResidueField Rv)
    let ψ : ℂ →+* E := (algebraMap Rv E).comp (φ.comp MvPolynomial.C)
    have hψ : Function.Injective ψ := ψ.injective
    have hRE : ∀ F : Rξ m₁ m₂ m₃, algebraMap Rv E (φ F) = ψ (MvPolynomial.eval ξ₀ F) := fun F => by
      simp only [ψ, RingHom.comp_apply, IsScalarTower.algebraMap_apply Rv (ResidueField Rv) E]
      exact algebraMap_toVR_residue ξ₀ E F
    have hGE : Gr.map (algebraMap Rv E) = (G.map (MvPolynomial.eval ξ₀)).map ψ := by
      simp only [Gr, Polynomial.map_map]
      congr 1; exact RingHom.ext hRE
    have hh0 : h.map (algebraMap Rv E) ≠ 0 := (hhm.map _).ne_zero
    have hsub : ψ '' ((G.map (MvPolynomial.eval ξ₀)).roots.toFinset : Set ℂ) ⊆ h.rootSet E := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : z ∈ (G.map (MvPolynomial.eval ξ₀)).roots := Multiset.mem_toFinset.mp hz
      have hzr := (mem_roots'.mp hz').2
      rw [mem_rootSet', ← eval_map_algebraMap]
      refine ⟨hh0, ?_⟩
      rw [show h = C (↑uG⁻¹ : Rv) * Gr from rfl, Polynomial.map_mul, eval_mul, hGE]
      apply mul_eq_zero_of_right
      rw [eval_map, eval₂_at_apply, hzr, map_zero]
    have h1 := Set.ncard_le_ncard hsub (rootSet_finite h E)
    rw [Set.ncard_image_of_injective _ hψ, Set.ncard_coe_finset] at h1
    rw [hh_deg]
    exact le_trans hGsep h1
  have hhL : h.map (algebraMap Rv (redK P).SplittingField) =
      C (algebraMap Rv (redK P).SplittingField (↑uG⁻¹ : Rv)) *
        (redK G).map (algebraMap (Kξ m₁ m₂ m₃) (redK P).SplittingField) := by
    simp only [h, Gr, redK, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    congr 2
  have hcGL : algebraMap Rv (redK P).SplittingField (↑uG⁻¹ : Rv) ≠ 0 :=
    ((Units.isUnit _).map _).ne_zero
  have hrootG : h.rootSet (redK P).SplittingField = (redK G).rootSet (redK P).SplittingField := by
    rw [rootSet_def, rootSet_def, aroots_def, aroots_def, hhL, roots_C_mul _ hcGL]
  let _ : Algebra ℚ Rv := ((φ.comp MvPolynomial.C).comp (algebraMap ℚ ℂ)).toAlgebra
  obtain ⟨σ', a, ha, b, hb, hab, hσa, hσb, hfix, hfixh⟩ :=
    exists_swap_of_value_fix (K := Kξ m₁ m₂ m₃) f hm hsplit hgen t ht ht' hmorse'
  rw [hrootL] at ha hb hfix
  refine ⟨σ', a, ha, b, hb, hab, hσa, hσb, hfix, fun c hc => ?_⟩
  rw [← hrootG] at hc
  exact hfixh h hhm hhf hhsep c hc

/-! ### the phases -/

open scoped Classical in
/-- **the source's simple tangency for phase `j`** (w3-roots.tex l.80–82, w2-a89.tex l.119–122): a point `ξ₀` of
coefficient space and `t₀` with `lc(∏ P_k)(ξ₀) ≠ 0`, a double root `t₀` of `P_j` at `ξ₀` with
`∂_i(P_j(t₀))(ξ₀) ≠ 0`, no other phase vanishing at `t₀`, at most one collision among all roots, and the other
phases with simple roots -/
def PhaseSimplePoint {d : ℕ} (P₀ : Fin d → (Rξ m₁ m₂ m₃)[X]) (j : Fin d) : Prop :=
  ∃ (ξ₀ : Idx m₁ m₂ m₃ × ℤ → ℂ) (t₀ : ℂ) (i : Idx m₁ m₂ m₃ × ℤ),
    MvPolynomial.eval ξ₀ (∏ k, P₀ k).leadingCoeff ≠ 0 ∧
    ((P₀ j).map (MvPolynomial.eval ξ₀)).eval t₀ = 0 ∧
    (derivative ((P₀ j).map (MvPolynomial.eval ξ₀))).eval t₀ = 0 ∧
    MvPolynomial.eval ξ₀ (MvPolynomial.pderiv i ((P₀ j).eval (MvPolynomial.C t₀))) ≠ 0 ∧
    ((∏ k ∈ Finset.univ.erase j, P₀ k).map (MvPolynomial.eval ξ₀)).eval t₀ ≠ 0 ∧
    (∏ k, P₀ k).natDegree ≤ ((∏ k, P₀ k).map (MvPolynomial.eval ξ₀)).roots.toFinset.card + 1 ∧
    (∏ k ∈ Finset.univ.erase j, P₀ k).natDegree ≤
      ((∏ k ∈ Finset.univ.erase j, P₀ k).map (MvPolynomial.eval ξ₀)).roots.toFinset.card

theorem eval_map_eval (ξ₀ : Idx m₁ m₂ m₃ × ℤ → ℂ) (Q : (Rξ m₁ m₂ m₃)[X]) (a : ℂ) :
    (Q.map (MvPolynomial.eval ξ₀)).eval a = MvPolynomial.eval ξ₀ (Q.eval (MvPolynomial.C a)) := by
  rw [eval_map, ← eval₂_at_apply (MvPolynomial.eval ξ₀) (MvPolynomial.C a), MvPolynomial.eval_C]

open scoped Classical in
/-- **(G2) per phase**: `PhaseSwap` from the simple tangency of every phase -/
theorem phaseSwap_of_simplePoint {d : ℕ} (P₀ : Fin d → (Rξ m₁ m₂ m₃)[X])
    (h : ∀ j, PhaseSimplePoint P₀ j) : Circle.QE.PhaseSwap P₀ := by
  intro j
  obtain ⟨ξ₀, t₀, i, hlc, hr, hd, hg, hG, hmorse, hGsep⟩ := h j
  set ev := MvPolynomial.eval ξ₀
  set P := ∏ k, P₀ k
  set G := ∏ k ∈ Finset.univ.erase j, P₀ k
  have hPG : P = P₀ j * G := (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hroot : (P.map ev).eval t₀ = 0 := by rw [hPG, Polynomial.map_mul, eval_mul, hr, zero_mul]
  have hdouble : (derivative (P.map ev)).eval t₀ = 0 := by
    rw [hPG, Polynomial.map_mul, derivative_mul, eval_add, eval_mul, eval_mul, hd, hr]; ring
  have hgrad : ev (MvPolynomial.pderiv i (P.eval (MvPolynomial.C t₀))) ≠ 0 := by
    rw [hPG, eval_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
      ← eval_map_eval ξ₀ (P₀ j) t₀, ← eval_map_eval ξ₀ G t₀, hr, zero_mul, add_zero]
    exact mul_ne_zero hg hG
  have hlcP : P.leadingCoeff = (P₀ j).leadingCoeff * G.leadingCoeff := by rw [hPG, leadingCoeff_mul]
  have hGlc : ev G.leadingCoeff ≠ 0 := by
    intro h0; apply hlc; rw [hlcP, map_mul, h0, mul_zero]
  obtain ⟨σ', a, ha, b, hb, hab, hσa, hσb, hfix, hfixG⟩ :=
    swap_of_point_fix P ξ₀ t₀ hlc hroot hdouble i hgrad hmorse G ⟨P₀ j, by rw [hPG, mul_comm]⟩ hGlc hGsep
  have hG0 : redK G ≠ 0 := by
    refine (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).mpr ?_
    intro h0; apply hGlc; rw [h0, leadingCoeff_zero, map_zero]
  -- the roots `a, b` lie in phase `j`
  have hphase : ∀ x ∈ (redK P).rootSet (redK P).SplittingField, σ' x ≠ x →
      aeval x ((P₀ j).map (algebraMap (Rξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃))) = 0 := by
    intro x hx hσx
    have h1 := (mem_rootSet'.mp hx).2
    have e : redK P = redK (P₀ j) * redK G := by rw [hPG]; exact Polynomial.map_mul _
    have h1' : aeval x (redK (P₀ j) * redK G) = 0 := by rw [← e]; exact h1
    rw [map_mul] at h1'
    rcases mul_eq_zero.mp h1' with h2 | h2
    · exact h2
    · exact absurd (hfixG x ((mem_rootSet_of_ne hG0).mpr h2)) hσx
  refine ⟨σ', a, b, hab, hphase a ha (by rw [hσa]; exact hab.symm), hphase b hb (by rw [hσb]; exact hab),
    hσa, hσb, fun x hx hxa hxb => hfix x hx hxa hxb⟩

end Circle.Mono.QGal
