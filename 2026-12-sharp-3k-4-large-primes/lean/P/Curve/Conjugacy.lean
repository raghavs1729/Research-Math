import P.Curve.ConjAlg

/-!
# L7: extensions of a valuation to the algebraic closure are conjugate (characteristic `0`)

`L = K̄`, `G = Gal(L/K)` (profinite, Krull topology). For a valuation subring `O₁` of `L`, `A = O₁ ∩ K`, the
integral closure `S` of `A` in `L` is a `G`-stable subring with invariants `A` (`InfiniteGalois` + `A`
integrally closed); with the discrete topology the action is continuous (open stabilizers). The centers
`m_{O_i} ∩ S` are primes over `m_A`, so mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`
gives `g` with `g • P₁ = P₂`, and `eq_of_center` gives `g(O₁) = O₂`.
-/

open Polynomial

namespace CirclePlan.Curve

universe u

variable {K : Type u} [Field K]

/-- the image of `K` in `K̄` -/
noncomputable def Kr (K : Type u) [Field K] : Subfield (AlgebraicClosure K) := (algebraMap K (AlgebraicClosure K)).fieldRange

theorem mem_Kr {y : AlgebraicClosure K} : y ∈ Kr K ↔ ∃ c, algebraMap K _ c = y := RingHom.mem_fieldRange

theorem fix_Kr (g : Gal(AlgebraicClosure K/K)) {y : AlgebraicClosure K} (hy : y ∈ Kr K) : g y = y := by
  obtain ⟨c, rfl⟩ := mem_Kr.mp hy
  exact g.commutes c

theorem alg_Kr (x : AlgebraicClosure K) : ∃ p : (Kr K)[X], p ≠ 0 ∧ aeval x p = 0 := by
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  let φ : K →+* Kr K := (algebraMap K (AlgebraicClosure K)).rangeRestrictField
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at hpx
  convert hpx
  ext c; rfl

theorem valuation_lt_one_iff_inv {L : Type*} [Field L] (O : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    O.valuation y < 1 ↔ y⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ ((Valuation.pos_iff _).mpr hy)]

section Center

variable (O : ValuationSubring (AlgebraicClosure K))

/-- the integral closure of `O ∩ K` in `K̄` -/
noncomputable def intS : Subring (AlgebraicClosure K) :=
  (integralClosure (ringA (Kr K) O) (AlgebraicClosure K)).toSubring

theorem mem_intS {y : AlgebraicClosure K} : y ∈ intS O ↔ IsIntegral (ringA (Kr K) O) y := Iff.rfl

theorem le_one_of_mem_intS (O' : ValuationSubring (AlgebraicClosure K))
    (hA : ringA (Kr K) O = ringA (Kr K) O') (s : intS O) : O'.valuation (s : AlgebraicClosure K) ≤ 1 :=
  valuation_le_one_of_isIntegral O' _ (fun a ha => by
    rw [hA] at ha; exact (O'.valuation_le_one_iff a).mpr ha.1) s.2

instance : IsInvariantSubring Gal(AlgebraicClosure K/K) (intS O) where
  smul_mem g y hy := by
    let φ : AlgebraicClosure K →ₐ[ringA (Kr K) O] AlgebraicClosure K :=
      { g.toRingHom with commutes' := fun a => fix_Kr g a.2.2 }
    exact (hy : IsIntegral _ y).map φ

noncomputable instance : Algebra (ringA (Kr K) O) (intS O) :=
  ((algebraMap (ringA (Kr K) O) (AlgebraicClosure K)).codRestrict (intS O)
    (fun _ => isIntegral_algebraMap)).toAlgebra

theorem coe_algebraMap_intS (a : ringA (Kr K) O) :
    ((algebraMap (ringA (Kr K) O) (intS O) a : intS O) : AlgebraicClosure K) = a := rfl

theorem coe_smul_intS (g : Gal(AlgebraicClosure K/K)) (s : intS O) :
    ((g • s : intS O) : AlgebraicClosure K) = g (s : AlgebraicClosure K) := rfl

instance : SMulCommClass Gal(AlgebraicClosure K/K) (ringA (Kr K) O) (intS O) :=
  ⟨fun g a s => Subtype.ext (by
    rw [coe_smul_intS, Algebra.smul_def, Algebra.smul_def, Subring.coe_mul, Subring.coe_mul,
      coe_smul_intS]
    show g ((a : AlgebraicClosure K) * s) = (a : AlgebraicClosure K) * g s
    rw [map_mul, fix_Kr g a.2.2])⟩

instance [CharZero K] : Algebra.IsInvariant (ringA (Kr K) O) (intS O) Gal(AlgebraicClosure K/K) := by
  refine ⟨fun s hs => ?_⟩
  have hfix : ∀ g : Gal(AlgebraicClosure K/K), g (s : AlgebraicClosure K) = s := fun g => by
    have := congrArg Subtype.val (hs g); rwa [coe_smul_intS] at this
  have hKr : (s : AlgebraicClosure K) ∈ Kr K :=
    mem_Kr.mpr ((InfiniteGalois.mem_range_algebraMap_iff_fixed (s : AlgebraicClosure K)).mpr hfix)
  have hO : (s : AlgebraicClosure K) ∈ O :=
    (O.valuation_le_one_iff _).mp (le_one_of_mem_intS O O rfl s)
  exact ⟨⟨s, hO, hKr⟩, Subtype.ext rfl⟩

instance : TopologicalSpace (intS O) := ⊥

instance : DiscreteTopology (intS O) := ⟨rfl⟩

instance : ContinuousSMul Gal(AlgebraicClosure K/K) (intS O) := by
  refine ⟨continuous_prod_of_discrete_right.mpr fun s => continuous_discrete_rng.mpr fun s' => ?_⟩
  by_cases h : ∃ g₀ : Gal(AlgebraicClosure K/K), g₀ • s = s'
  · obtain ⟨g₀, hg₀⟩ := h
    have hstab := stabilizer_isOpen_of_isIntegral (K := K) (L := AlgebraicClosure K) (s : AlgebraicClosure K)
    have : (fun g : Gal(AlgebraicClosure K/K) => g • s) ⁻¹' {s'} =
        (fun g => g₀⁻¹ * g) ⁻¹' (MulAction.stabilizer Gal(AlgebraicClosure K/K) (s : AlgebraicClosure K)) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
      rw [← hg₀, mul_smul, inv_smul_eq_iff]
      constructor
      · intro h1; rw [AlgEquiv.smul_def, ← coe_smul_intS, h1]; rfl
      · intro h1; apply Subtype.ext; rw [coe_smul_intS]; rw [AlgEquiv.smul_def] at h1; rw [h1]; rfl
    rw [this]
    exact (continuous_const.mul continuous_id).isOpen_preimage _ hstab
  · push Not at h
    have : (fun g : Gal(AlgebraicClosure K/K) => g • s) ⁻¹' {s'} = ∅ := by
      ext g; simp [h g]
    rw [this]; exact isOpen_empty

/-- the center `m_{O'} ∩ S` -/
def center (O' : ValuationSubring (AlgebraicClosure K)) (hA : ringA (Kr K) O = ringA (Kr K) O') :
    Ideal (intS O) where
  carrier := {s | O'.valuation (s : AlgebraicClosure K) < 1}
  add_mem' {a b} ha hb := by
    show O'.valuation ((a : AlgebraicClosure K) + b) < 1
    exact lt_of_le_of_lt (O'.valuation.map_add _ _) (max_lt ha hb)
  zero_mem' := by show O'.valuation 0 < 1; rw [map_zero]; exact zero_lt_one
  smul_mem' c b hb := by
    show O'.valuation ((c : AlgebraicClosure K) * b) < 1
    rw [map_mul]
    exact mul_lt_of_le_one_of_lt (le_one_of_mem_intS O O' hA c) hb

theorem mem_center (O' : ValuationSubring (AlgebraicClosure K)) (hA : ringA (Kr K) O = ringA (Kr K) O')
    (s : intS O) : s ∈ center O O' hA ↔ O'.valuation (s : AlgebraicClosure K) < 1 := Iff.rfl

instance (O' : ValuationSubring (AlgebraicClosure K)) (hA : ringA (Kr K) O = ringA (Kr K) O') :
    (center O O' hA).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
  · have := (mem_center O O' hA 1).mp (htop ▸ Submodule.mem_top)
    simp at this
  · rw [mem_center, Subring.coe_mul, map_mul] at hxy
    by_contra h
    rw [not_or, mem_center, mem_center, not_lt, not_lt] at h
    have h1 := le_one_of_mem_intS O O' hA x
    have h2 := le_one_of_mem_intS O O' hA y
    rw [le_antisymm h1 h.1, le_antisymm h2 h.2, one_mul] at hxy
    exact lt_irrefl _ hxy

end Center

section Main

variable [CharZero K]

/-- the inverse of a Galois element as a ring map -/
noncomputable abbrev ginv (g : Gal(AlgebraicClosure K/K)) : AlgebraicClosure K →+* AlgebraicClosure K :=
  (g⁻¹ : Gal(AlgebraicClosure K/K)).toAlgHom.toRingHom

theorem exists_conj_valuationSubring (O₁ O₂ : ValuationSubring (AlgebraicClosure K))
    (hA : ringA (Kr K) O₁ = ringA (Kr K) O₂) :
    ∃ g : Gal(AlgebraicClosure K/K), O₁.comap (ginv g) = O₂ := by
  have hunder : (center O₁ O₁ rfl).under (ringA (Kr K) O₁) =
      (center O₁ O₂ hA).under (ringA (Kr K) O₁) := by
    ext a
    rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, mem_center, mem_center,
      coe_algebraMap_intS]
    have key : ∀ y, y ∈ ringA (Kr K) O₁ ↔ y ∈ ringA (Kr K) O₂ := fun y => by rw [hA]
    by_cases ha0 : (a : AlgebraicClosure K) = 0
    · rw [ha0, map_zero, map_zero]; exact ⟨fun _ => zero_lt_one, fun _ => zero_lt_one⟩
    rw [valuation_lt_one_iff_inv O₁ ha0, valuation_lt_one_iff_inv O₂ ha0]
    have hinvK : (a : AlgebraicClosure K)⁻¹ ∈ Kr K := (Kr K).inv_mem a.2.2
    constructor
    · intro h h2
      exact h ((key _).mpr ⟨h2, hinvK⟩).1
    · intro h h1
      exact h ((key _).mp ⟨h1, hinvK⟩).1
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := ringA (Kr K) O₁) (G := Gal(AlgebraicClosure K/K)) (center O₁ O₁ rfl) (center O₁ O₂ hA) hunder
  have hA3 : ringA (Kr K) (O₁.comap (ginv g)) = ringA (Kr K) O₁ := by
    ext y
    rw [mem_ringA, mem_ringA, ValuationSubring.mem_comap]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have : ginv g y = y := fix_Kr _ h2
      rwa [this] at h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have : ginv g y = y := fix_Kr _ h2
      rwa [this]
  refine ⟨g, eq_of_center (Kr K) _ O₂ (hA3.trans hA) (fun y hy => ?_) alg_Kr⟩
  let s : intS O₁ := ⟨y, show IsIntegral _ y from hA3 ▸ hy⟩
  have h2 : O₂.valuation y < 1 ↔ O₁.valuation (ginv g y) < 1 := by
    rw [← mem_center O₁ O₂ hA s, hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_center,
      coe_smul_intS]
    rfl
  rw [h2]
  by_cases hy0 : y = 0
  · subst hy0; rw [map_zero, map_zero, map_zero]; exact ⟨fun _ => zero_lt_one, fun _ => zero_lt_one⟩
  have hgy0 : ginv g y ≠ 0 := by
    intro h; apply hy0
    have := congrArg (g : AlgebraicClosure K → AlgebraicClosure K) h
    simpa using this
  rw [valuation_lt_one_iff_inv _ hy0, valuation_lt_one_iff_inv _ hgy0, ValuationSubring.mem_comap,
    map_inv₀]

/-- **L7** -/
theorem valuationConjugacy : ValuationConjugacy.{u} := by
  intro K _ _ Γ _ v w hvw
  obtain ⟨g, hg⟩ := exists_conj_valuationSubring v.valuationSubring w.valuationSubring (by
    ext y
    rw [mem_ringA, mem_ringA]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      obtain ⟨c, rfl⟩ := mem_Kr.mp h2
      rw [Valuation.mem_valuationSubring_iff] at h1 ⊢
      rwa [← hvw]
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      obtain ⟨c, rfl⟩ := mem_Kr.mp h2
      rw [Valuation.mem_valuationSubring_iff] at h1 ⊢
      rwa [hvw])
  refine ⟨g⁻¹, ?_⟩
  rw [Valuation.isEquiv_iff_valuationSubring, ← hg]
  ext y
  rw [Valuation.mem_valuationSubring_iff, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
  rfl

end Main

end CirclePlan.Curve
