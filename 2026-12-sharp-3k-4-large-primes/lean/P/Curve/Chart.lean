import P.Curve.TrDeg

/-!
# L1: the chart of a transcendental element

For `f` transcendental over `ℂ` with `F` finite over `ℂ(f)`: `A = ℂ[f]` (a principal ideal domain, fraction
field `ℂ⟮f⟯`), `B` = integral closure of `A` in `F` (a Dedekind domain, finite and free over `A` of rank
`[F : ℂ(f)]`), `p = (f)` (the kernel of `f ↦ 0`, maximal with residue field `ℂ`).
-/

open IntermediateField Polynomial
open scoped algebraAdjoinAdjoin

namespace CirclePlan.Curve

universe u

variable {F : Type u} [Field F] [Algebra ℂ F]

/-- `f` is transcendental over `ℂ` (a class, so that the chart instances can be found) -/
class IsTransc (f : F) : Prop where
  out : Transcendental ℂ f

namespace Chart

variable (f : F)

/-- `A = ℂ[f]` -/
abbrev A : Subalgebra ℂ F := Algebra.adjoin ℂ {f}

/-- `B` = integral closure of `ℂ[f]` in `F` -/
abbrev B : Subalgebra (A f) F := integralClosure (A f) F

/-- `f` as an element of `ℂ[f]` -/
def gen : A f := ⟨f, Algebra.self_mem_adjoin_singleton ℂ f⟩

variable [hf : IsTransc f]

/-- evaluation `ℂ[f] → ℂ` at `f = 0` -/
noncomputable def eval0 : A f →ₐ[ℂ] ℂ := Algebra.adjoin.evalOfTranscendental f hf.out 0

/-- `p = (f)` -/
noncomputable def p : Ideal (A f) := RingHom.ker (eval0 f).toRingHom

theorem eval0_surjective : Function.Surjective (eval0 f) := fun c =>
  ⟨algebraMap ℂ (A f) c, AlgHom.commutes _ c⟩

theorem p_eq_span : p f = Ideal.span {gen f} := by
  ext x
  rw [p, RingHom.mem_ker, Ideal.mem_span_singleton, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have := Algebra.adjoin.evalOfTranscendental_eq_zero_iff f hf.out x 0
  rw [map_zero, sub_zero] at this
  exact this

instance p_isMaximal : (p f).IsMaximal := RingHom.ker_isMaximal_of_surjective (eval0 f).toRingHom (eval0_surjective f)

theorem gen_ne_zero : gen f ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  simp only [gen, ZeroMemClass.coe_zero] at this
  exact hf.out (this ▸ isAlgebraic_zero)

theorem p_ne_bot : p f ≠ ⊥ := by
  rw [p_eq_span, Ne, Ideal.span_singleton_eq_bot]; exact gen_ne_zero f

/-- `IsAlgClosed.of_ringEquiv` across universes -/
theorem isAlgClosed_of_ringEquiv {k : Type*} {k' : Type*} [Field k] [Field k'] (e : k ≃+* k')
    [IsAlgClosed k] : IsAlgClosed k' := by
  apply IsAlgClosed.of_exists_root
  intro q hmq hq
  have hqe : degree (q.map e.symm.toRingHom) ≠ 0 := by
    rw [degree_map]
    exact ne_of_gt (degree_pos_of_irreducible hq)
  rcases IsAlgClosed.exists_root (k := k) (q.map e.symm.toRingHom) hqe with ⟨x, hx⟩
  use e x
  rw [IsRoot] at hx
  apply e.symm.injective
  rw [map_zero, ← hx]
  clear hx hqe hq hmq
  induction q using Polynomial.induction_on <;> simp_all

attribute [local instance] Ideal.Quotient.field in
theorem isAlgClosed_quot : IsAlgClosed (A f ⧸ p f) :=
  isAlgClosed_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (f := (eval0 f).toRingHom) (eval0_surjective f)).symm

instance : IsPrincipalIdealRing (A f) :=
  IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental ℂ f hf.out).toRingHom
    (Polynomial.algEquivOfTranscendental ℂ f hf.out).surjective

variable [FiniteDimensional ℂ⟮f⟯ F]

instance : IsDedekindDomain (B f) := integralClosure.isDedekindDomain (A f) ℂ⟮f⟯ F

instance : IsFractionRing (B f) F := integralClosure.isFractionRing_of_finite_extension ℂ⟮f⟯ F

instance : Module.Finite (A f) (B f) := IsIntegralClosure.finite (A f) ℂ⟮f⟯ F (B f)

instance : Module.Free (A f) (B f) := IsIntegralClosure.module_free (A f) ℂ⟮f⟯ F (B f)

theorem finrank_B : Module.finrank (A f) (B f) = Module.finrank ℂ⟮f⟯ F :=
  IsIntegralClosure.rank (A f) ℂ⟮f⟯ F (B f)

attribute [local instance] Ideal.Quotient.field in
/-- residue fields are `ℂ`: inertia degree `1` -/
theorem inertiaDeg_eq_one (q : Ideal (B f)) [q.IsMaximal] [q.LiesOver (p f)] :
    q.inertiaDeg (A f) = 1 := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal (p f) q]
  have := isAlgClosed_quot f
  have : Algebra.IsIntegral (A f ⧸ p f) (B f ⧸ q) := Algebra.IsIntegral.of_finite _ _
  exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- **the fundamental identity on the chart of `f`**: `Σ_{q ∣ (f)} e_q = [F : ℂ(f)]` -/
theorem sum_ramificationIdx :
    ∑ q : (p f).primesOver (B f), q.val.ramificationIdx (A f) = Module.finrank ℂ⟮f⟯ F := by
  rw [← finrank_B, ← Ideal.sum_ramification_inertia_eq_finrank (p f) (B f)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : q.val.IsPrime := q.2.1
  have : q.val.LiesOver (p f) := q.2.2
  have : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.val (p f)
  rw [inertiaDeg_eq_one, mul_one]

open IsDedekindDomain in
/-- the valuation of `f` at a prime over `(f)` is its ramification index -/
theorem valuation_f (q : HeightOneSpectrum (B f)) [q.asIdeal.LiesOver (p f)] :
    q.valuation F f = WithZero.exp (-(q.asIdeal.ramificationIdx (A f) : ℤ)) := by
  set r : B f := algebraMap (A f) (B f) (gen f)
  have hrf : algebraMap (B f) F r = f := rfl
  have hr0 : r ≠ 0 := fun h => gen_ne_zero f
    (FaithfulSMul.algebraMap_injective (A f) (B f) (by rw [map_zero]; exact h))
  have hmap : (p f).map (algebraMap (A f) (B f)) = Ideal.span {r} := by
    rw [p_eq_span, Ideal.map_span, Set.image_singleton]
  have hmap0 : (p f).map (algebraMap (A f) (B f)) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]; exact hr0
  have he := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (p f) q.asIdeal hmap0
  have hfin : FiniteMultiplicity q.asIdeal (Ideal.span {r}) :=
    FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact q.isPrime.ne_top)
      (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hr0)
  rw [hmap] at he
  have hem : emultiplicity q.asIdeal (Ideal.span {r}) = (q.asIdeal.ramificationIdx (A f) : ℕ∞) := by
    rw [hfin.emultiplicity_eq_multiplicity, he]
  set e := q.asIdeal.ramificationIdx (A f)
  have hv : q.valuation F f = q.valuation F (algebraMap (B f) F r) := rfl
  rw [hv, HeightOneSpectrum.valuation_of_algebraMap]
  have h1 : q.intValuation r ≤ WithZero.exp (-(e : ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_exp_iff_le_emultiplicity, hem]
  have h2 : ¬ q.intValuation r ≤ WithZero.exp (-((e + 1 : ℕ) : ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_exp_iff_le_emultiplicity, hem, Nat.cast_le]; omega
  have hne := q.intValuation_ne_zero r hr0
  rw [← WithZero.exp_log hne] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  push_cast at h2
  congr 1; omega

end Chart

end CirclePlan.Curve
