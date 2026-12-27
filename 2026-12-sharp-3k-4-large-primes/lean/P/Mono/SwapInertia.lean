import Mathlib.RingTheory.Polynomial.Morse
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Invariant.Galois

/-!
# Mono/SwapInertia — **L.swap**: a simple zero of the discriminant gives a transposition

Serre, *Topics in Galois Theory*, §4.4 ("Morse functions"); van der Waerden, *Algebra I*, §61.

`R` a discrete valuation ring containing `ℚ`, `K = Frac R`, `L/K` finite Galois. For `f ∈ R[X]` monic, split in
`L`, with `L` generated over `K` by the roots, assume
* `Res(f, f')` is a uniformizer of `R` (the discriminant has a simple zero at the prime of `R`);
* mod the maximal ideal, `f` has at most one collision of roots (at least `deg f − 1` distinct roots in an
  algebraic closure of the residue field).
Then some `σ ∈ Gal(L/K)` acts on the roots of `f` in `L` as a transposition (`exists_swap_of_resultant`).

Proof: `S` the integral closure of `R` in `L` (Dedekind, finite, flat), `P` a prime of `S` over the maximal
ideal. (1) `Res(f,f') = ∏_θ f'(θ)` and `f'(θ) = ∏_{a ≠ θ}(θ − a)`: since `Res ∈ P` two roots `θ, a` collide
mod `P`, and `(θ − a)^2 ∣ f'(θ) f'(a) ∣ Res`, so the uniformizer lies in `P^2` and `e(P) ≥ 2`.
(2) `|I(P)| = e(P)` (mathlib, `card_inertia_eq_ramificationIdxIn`): a nontrivial `g` in the inertia group.
(3) Morse (mathlib, `Splits.toPermHom_apply_eq_one_or_isSwap_of_ncard_le_of_mem_inertia`): `g` acts on the
roots as the identity or a transposition; not the identity since the roots generate `L`.
-/

open Polynomial IsLocalRing

noncomputable section

namespace CirclePlan.Mono

section collision

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]

/-- the resultant of a monic `f` with `f'`, in a domain where `f` splits, lies in `P^2` as soon as it
lies in the prime `P` -/
theorem resultant_mem_sq (f : R[X]) (hm : f.Monic) (hs : (f.map (algebraMap R S)).Splits)
    (P : Ideal S) [hP : P.IsPrime] (hr : algebraMap R S (resultant f (derivative f)) ∈ P) :
    algebraMap R S (resultant f (derivative f)) ∈ P ^ 2 := by
  classical
  set g := f.map (algebraMap R S)
  have hgm : g.Monic := hm.map _
  have hres : algebraMap R S (resultant f (derivative f)) = (g.roots.map (derivative g).eval).prod := by
    have h1 := resultant_map_map f (derivative f) f.natDegree (derivative f).natDegree (algebraMap R S)
    rw [← derivative_map] at h1
    have h2 := resultant_eq_prod_eval g (derivative g) (derivative f).natDegree
      (by simp only [g, derivative_map]; exact natDegree_map_le) hs
    rw [show g.natDegree = f.natDegree from hm.natDegree_map _] at h2
    rw [← h1, h2, hgm.leadingCoeff, one_pow, one_mul]
  rw [hres] at hr ⊢
  obtain ⟨y, hy, hyP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).mp hr
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.mp hy
  have hθP := hyP
  have hd : ∀ x ∈ g.roots, (derivative g).eval x = ((g.roots.erase x).map (x - ·)).prod :=
    fun x hx => hs.eval_root_derivative hgm hx
  rw [hd θ hθ] at hθP
  obtain ⟨z, hz, hzP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).mp hθP
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
  have haP := hzP
  have ha' : a ∈ g.roots := Multiset.mem_of_mem_erase ha
  have hθa : θ ∈ g.roots.erase a := by
    by_cases h : θ = a
    · subst h; exact ha
    · exact Multiset.mem_erase_of_ne h |>.mpr hθ
  -- `(θ − a)^2` divides `f'(θ) f'(a)`, which divides the product
  have h1 : (θ - a) ∣ (derivative g).eval θ := by
    rw [hd θ hθ]; exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ ha)
  have h2 : (θ - a) ∣ (derivative g).eval a := by
    rw [hd a ha']
    exact (dvd_neg.mpr (dvd_refl _)).trans (by
      rw [neg_sub]; exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hθa))
  have h3 : (derivative g).eval θ * (derivative g).eval a ∣ (g.roots.map (derivative g).eval).prod := by
    have e1 : g.roots = θ ::ₘ (g.roots.erase θ) := (Multiset.cons_erase hθ).symm
    have e2 : g.roots.erase θ = a ::ₘ ((g.roots.erase θ).erase a) := (Multiset.cons_erase ha).symm
    rw [e1, Multiset.map_cons, Multiset.prod_cons, e2, Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨c, hc⟩ := (mul_dvd_mul h1 h2).trans h3
  rw [hc, ← pow_two]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow haP 2)


/-- the value `f(t)` lies in `P^2` when `t` is a multiple root of `f` mod `P` -/
theorem value_mem_sq (f : R[X]) (hm : f.Monic) (hs : (f.map (algebraMap R S)).Splits)
    (P : Ideal S) [hP : P.IsPrime] (t : R) (h0 : algebraMap R S (f.eval t) ∈ P)
    (h1 : algebraMap R S ((derivative f).eval t) ∈ P) :
    algebraMap R S (f.eval t) ∈ P ^ 2 := by
  classical
  set g := f.map (algebraMap R S)
  set t' := algebraMap R S t
  have hgm : g.Monic := hm.map _
  have hg : g = (g.roots.map fun a => X - C a).prod := hs.eq_prod_roots_of_monic hgm
  have hev : ∀ q : R[X], algebraMap R S (q.eval t) = (q.map (algebraMap R S)).eval t' := fun q => by
    rw [eval_map, eval₂_at_apply]
  rw [hev] at h0 h1 ⊢
  rw [← derivative_map] at h1
  change g.eval t' ∈ P at h0
  change (derivative g).eval t' ∈ P at h1
  change g.eval t' ∈ P ^ 2
  have hprod : ∀ m : Multiset S, ((m.map fun a => X - C a).prod).eval t' = (m.map (t' - ·)).prod := by
    intro m; rw [eval_multiset_prod, Multiset.map_map]; simp
  rw [hg, hprod] at h0
  obtain ⟨y, hy, hyP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).mp h0
  obtain ⟨θ₁, hθ₁, rfl⟩ := Multiset.mem_map.mp hy
  set s₁ := g.roots.erase θ₁
  have hcons : g.roots = θ₁ ::ₘ s₁ := (Multiset.cons_erase hθ₁).symm
  set h := (s₁.map fun a => X - C a).prod
  have hgh : g = (X - C θ₁) * h := by rw [hg, hcons, Multiset.map_cons, Multiset.prod_cons]
  have hh : h.eval t' ∈ P := by
    rw [hgh, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C] at h1
    have := P.sub_mem h1 (P.mul_mem_right ((derivative h).eval t') hyP)
    simpa using this
  rw [hprod] at hh
  obtain ⟨z, hz, hzP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).mp hh
  obtain ⟨θ₂, hθ₂, rfl⟩ := Multiset.mem_map.mp hz
  rw [hg, hprod, hcons, Multiset.map_cons, Multiset.prod_cons, ← Multiset.cons_erase hθ₂,
    Multiset.map_cons, Multiset.prod_cons, ← mul_assoc, pow_two]
  exact Ideal.mul_mem_right _ (P * P) (Ideal.mul_mem_mul hyP hzP)

end collision


section inertia

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℚ R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]

/-- **L.swap, core** (Serre, Topics in Galois Theory, §4.4): if over every prime of the integral closure
above the maximal ideal some uniformizer lies in the square of the prime (ramification), and the reduction of
`f` has at most one collision of roots, some Galois automorphism acts on the roots as a transposition -/
theorem exists_swap_of_sq (f : R[X]) (hm : f.Monic) (hsplit : (f.map (algebraMap R L)).Splits)
    (hgen : Algebra.adjoin K (f.rootSet L) = ⊤)
    (hsq : ∀ P : Ideal (integralClosure R L), P.IsPrime → P.under R = maximalIdeal R →
      (f.map (algebraMap R (integralClosure R L))).Splits →
      ∃ r : R, Irreducible r ∧ algebraMap R (integralClosure R L) r ∈ P ^ 2)
    (hmorse : f.natDegree ≤
      (f.rootSet (AlgebraicClosure (ResidueField R))).ncard + 1) :
    ∃ σ : L ≃ₐ[K] L, ∃ a ∈ f.rootSet L, ∃ b ∈ f.rootSet L, a ≠ b ∧ σ a = b ∧ σ b = a ∧
      ∀ c ∈ f.rootSet L, c ≠ a → c ≠ b → σ c = c := by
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
      fun h => hxy (Subtype.ext (hSL h)), ?_, ?_, ?_⟩
    · rw [← hsmul, ← rootSet.coe_smul, hact, Equiv.swap_apply_left]
    · rw [← hsmul, ← rootSet.coe_smul, hact, Equiv.swap_apply_right]
    · intro c hc hca hcb
      obtain ⟨z, rfl⟩ := hlift c hc
      have hz : z ∈ f.rootSet S := (hrootL z).mpr hc
      rw [← hsmul, show g • z = ((g • (⟨z, hz⟩ : f.rootSet S) : f.rootSet S) : S) from rfl, hact,
        Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => hca (by rw [show z = x from congrArg Subtype.val h])
      · exact fun h => hcb (by rw [show z = y from congrArg Subtype.val h])

/-- **L.swap** (discriminant form): `Res(f, f')` a uniformizer and at most one collision mod `m_R` -/
theorem exists_swap_of_resultant (f : R[X]) (hm : f.Monic) (hsplit : (f.map (algebraMap R L)).Splits)
    (hgen : Algebra.adjoin K (f.rootSet L) = ⊤) (hdisc : Irreducible (resultant f (derivative f)))
    (hmorse : f.natDegree ≤
      (f.rootSet (AlgebraicClosure (ResidueField R))).ncard + 1) :
    ∃ σ : L ≃ₐ[K] L, ∃ a ∈ f.rootSet L, ∃ b ∈ f.rootSet L, a ≠ b ∧ σ a = b ∧ σ b = a ∧
      ∀ c ∈ f.rootSet L, c ≠ a → c ≠ b → σ c = c := by
  refine exists_swap_of_sq f hm hsplit hgen (fun P hP hPu hsS => ⟨_, hdisc, ?_⟩) hmorse
  refine resultant_mem_sq f hm hsS P ?_
  have : resultant f (derivative f) ∈ P.under R := by
    rw [hPu, mem_maximalIdeal, mem_nonunits_iff]; exact hdisc.not_isUnit
  exact this

/-- **L.swap** (simple tangency form, the source's): some `t ∈ R` with `f(t)` a uniformizer and
`f'(t) ∈ m_R` (a double root mod `m_R` along which `f` vanishes to first order), and at most one collision
mod `m_R` -/
theorem exists_swap_of_value (f : R[X]) (hm : f.Monic) (hsplit : (f.map (algebraMap R L)).Splits)
    (hgen : Algebra.adjoin K (f.rootSet L) = ⊤) (t : R) (ht : Irreducible (f.eval t))
    (ht' : (derivative f).eval t ∈ maximalIdeal R)
    (hmorse : f.natDegree ≤
      (f.rootSet (AlgebraicClosure (ResidueField R))).ncard + 1) :
    ∃ σ : L ≃ₐ[K] L, ∃ a ∈ f.rootSet L, ∃ b ∈ f.rootSet L, a ≠ b ∧ σ a = b ∧ σ b = a ∧
      ∀ c ∈ f.rootSet L, c ≠ a → c ≠ b → σ c = c := by
  refine exists_swap_of_sq f hm hsplit hgen (fun P hP hPu hsS => ⟨_, ht, ?_⟩) hmorse
  have hmem : ∀ x ∈ maximalIdeal R, algebraMap R (integralClosure R L) x ∈ P := fun x hx => by
    have : x ∈ P.under R := by rw [hPu]; exact hx
    exact this
  exact value_mem_sq f hm hsS P t (hmem _ ((mem_maximalIdeal _).mpr ht.not_isUnit)) (hmem _ ht')

end inertia

end CirclePlan.Mono
