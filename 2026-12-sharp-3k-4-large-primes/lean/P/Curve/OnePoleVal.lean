import P.Curve.Fourier
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Curve/OnePoleVal — the one-pole function in valuation form (block V of the one-pole grid)

`OnePoleAt z Ps a Q` (`Curve/Fourier.lean`) asks for integrality of `f ∈ F[T]/(T^Q - z)` over the valuation ring
of each place of `F`. The grid argument (w2-a7.tex l.652–664) produces bounds `v(φ f) ≤ 1` for valuations of the
residue fields of `F[T]/(T^Q - z)` (points of `C_Q`). Here:

* `isIntegral_of_forall_valuationSubring` : an element `x` of an `R`-algebra `A` is integral over `R` as soon as
  `φ x ∈ V` for every homomorphism `φ` to a field and every valuation subring `V ⊇ φ(R)`.
* `OnePoleValAt z Ps a Q` : **FROZEN**, the valuation form of `OnePoleAt`.
* `onePoleAt_of_val` : `OnePoleValAt → OnePoleAt` (for `z` transcendental, `0 < Q`).
-/

open Polynomial

noncomputable section

namespace CirclePlan.Curve

universe u

/-- **valuation criterion for integrality**: `x` is integral over `R` if its image lies in every valuation
subring, containing the image of `R`, of every field receiving `A` -/
theorem isIntegral_of_forall_valuationSubring {R : Type*} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (x : A)
    (h : ∀ (L : Type u) [Field L] (φ : A →+* L) (V : ValuationSubring L),
      (∀ r : R, φ (algebraMap R A r) ∈ V) → φ x ∈ V) : IsIntegral R x := by
  classical
  by_contra hx
  let S : Submonoid A :=
    { carrier := {y | ∃ p : R[X], p.Monic ∧ y = aeval x p}
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p * q, hp.mul hq, (map_mul _ _ _).symm⟩
      one_mem' := ⟨1, monic_one, (map_one _).symm⟩ }
  have hdis : Disjoint ((⊥ : Ideal A) : Set A) (S : Set A) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨p, hp, rfl⟩
    exact hx ⟨p, hp, by rw [← aeval_def]; exact hy⟩
  obtain ⟨𝔭, h𝔭, -, hd⟩ := Ideal.exists_le_prime_disjoint ⊥ S hdis
  let L := FractionRing (A ⧸ 𝔭)
  let φ : A →+* L := (algebraMap (A ⧸ 𝔭) L).comp (Ideal.Quotient.mk 𝔭)
  let _ : Algebra R L := (φ.comp (algebraMap R A)).toAlgebra
  have hnot : φ x ∉ (integralClosure R L).toSubring := by
    rintro ⟨p, hp, hpx⟩
    have h1 : φ (aeval x p) = 0 := by
      rw [← hpx, aeval_def, hom_eval₂]
      rfl
    have h2 : Ideal.Quotient.mk 𝔭 (aeval x p) = 0 :=
      IsFractionRing.injective (A ⧸ 𝔭) L (h1.trans (map_zero _).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem] at h2
    exact Set.disjoint_left.1 hd h2 ⟨p, hp, rfl⟩
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  exact hxV (h L φ V fun r => hV (isIntegral_algebraMap (R := R) (A := L) (x := r)))

/-- a valuation subring contains the images of integral elements -/
theorem mem_valuationSubring_of_isIntegral {R : Type*} {A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Field L] (φ : A →+* L) (V : ValuationSubring L) (hR : ∀ r : R, φ (algebraMap R A r) ∈ V) {x : A}
    (hx : IsIntegral R x) : φ x ∈ V := by
  let ψ : R →+* V := (φ.comp (algebraMap R A)).codRestrict V.toSubring hR
  have h1 : IsIntegral V (φ x) := hx.map_of_comp_eq ψ φ (by ext r; rfl)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := L)).1 h1
  rw [← hy]
  exact y.2

variable {F : Type u} [Field F] [Algebra ℂ F]

/-- the valuation ring of a place is maximal among the proper valuation subrings (rank one) -/
theorem eq_top_of_place_lt {z : F} (hz : Transcendental ℂ z)
    [FiniteDimensional (IntermediateField.adjoin ℂ {z}) F] (P : Place F) (W : ValuationSubring F)
    (hle : ∀ x ∈ P.1, x ∈ W) (hne : ∃ y ∈ W, y ∉ P.1) : ∀ x : F, x ∈ W := by
  obtain ⟨y, hyW, hyP⟩ := hne
  have hy0 : y ≠ 0 := fun h => hyP (h ▸ zero_mem _)
  have hy : P.ord y ≤ -1 := by
    have := (mem_iff_ord hz P hy0).not.1 hyP
    omega
  intro x
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_mem _
  set n : ℕ := (-P.ord x).toNat with hn
  have hyn : y ^ n ≠ 0 := pow_ne_zero _ hy0
  have h1 : x * (y ^ n)⁻¹ ∈ P.1 := by
    rw [mem_iff_ord hz P (mul_ne_zero hx0 (inv_ne_zero hyn)),
      ord_mul' hz P _ _ hx0 (inv_ne_zero hyn), ord_inv' hz P hyn, ord_pow' hz P hy0]
    have h2 : (-P.ord x) ≤ n := Int.self_le_toNat _
    nlinarith
  have h3 : x = x * (y ^ n)⁻¹ * y ^ n := by field_simp
  rw [h3]
  exact mul_mem (hle _ h1) (pow_mem hyW n)

/-- **FROZEN STATEMENT (block V): the one-pole function at the grid `Q`, valuation form** (w2-a7.tex l.652–664).
As `OnePoleAt`, with "integral over the valuation ring of `P`" replaced by "`φ f ∈ V` for every point `(L, φ, V)` of
`C_Q` over `P`": a homomorphism `φ` from `F[T]/(T^Q - z)` to a field `L` and a valuation subring `V` of `L` whose
restriction to `F` is exactly the valuation ring of `P`. The pole is witnessed by one point over `P_*`. -/
def OnePoleValAt (z : F) (Ps : Place F) (a : ℝ) (Q : ℕ) : Prop :=
  ∃ (f : AdjoinRoot (X ^ Q - C z : F[X])) (h c : ℂ[X]) (s₀ N : ℕ),
    h * c = X ^ Q - 1 ∧ (1 - a) * Q ≤ N ∧
    (∀ s < N, c.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0) ∧
    (∀ (L : Type u) [Field L] (φ : AdjoinRoot (X ^ Q - C z : F[X]) →+* L) (V : ValuationSubring L)
        (P : Place F), (∀ x : F, φ (AdjoinRoot.of (X ^ Q - C z : F[X]) x) ∈ V ↔ x ∈ P.1) →
        (P ≠ Ps → φ f ∈ V) ∧
        (P = Ps → φ (Polynomial.aeval (AdjoinRoot.root (X ^ Q - C z : F[X])) h * f) ∈ V)) ∧
    ∃ (L : Type u) (_ : Field L) (φ : AdjoinRoot (X ^ Q - C z : F[X]) →+* L) (V : ValuationSubring L),
      (∀ x ∈ Ps.1, φ (AdjoinRoot.of (X ^ Q - C z : F[X]) x) ∈ V) ∧ φ f ∉ V

omit [Algebra ℂ F] in
/-- every element of `F[T]/(T^Q - z)` is integral over `F` -/
theorem isIntegral_adjoinRoot (z : F) {Q : ℕ} (hQ : 0 < Q) (g : AdjoinRoot (X ^ Q - C z : F[X])) :
    IsIntegral F g := by
  have hm : (X ^ Q - C z : F[X]).Monic := monic_X_pow_sub_C z hQ.ne'
  have : Module.Finite F (AdjoinRoot (X ^ Q - C z : F[X])) := (AdjoinRoot.powerBasis' hm).finite
  exact Algebra.IsIntegral.isIntegral g

/-- integrality over the valuation ring of a place from the points over it -/
theorem isIntegral_place_of_val {z : F} (hz : Transcendental ℂ z)
    [FiniteDimensional (IntermediateField.adjoin ℂ {z}) F] {Q : ℕ} (hQ : 0 < Q) (P : Place F)
    (g : AdjoinRoot (X ^ Q - C z : F[X]))
    (h : ∀ (L : Type u) [Field L] (φ : AdjoinRoot (X ^ Q - C z : F[X]) →+* L) (V : ValuationSubring L),
      (∀ x : F, φ (AdjoinRoot.of (X ^ Q - C z : F[X]) x) ∈ V ↔ x ∈ P.1) → φ g ∈ V) :
    IsIntegral P.1 g := by
  refine isIntegral_of_forall_valuationSubring g fun L _ φ V hV => ?_
  have hV' : ∀ x ∈ P.1, φ (AdjoinRoot.of (X ^ Q - C z : F[X]) x) ∈ V := fun x hx => hV ⟨x, hx⟩
  by_cases hex : ∀ x : F, φ (AdjoinRoot.of (X ^ Q - C z : F[X]) x) ∈ V → x ∈ P.1
  · exact h L φ V fun x => ⟨hex x, hV' x⟩
  · push Not at hex
    obtain ⟨y, hyV, hyP⟩ := hex
    let W : ValuationSubring F := V.comap (φ.comp (AdjoinRoot.of (X ^ Q - C z : F[X])))
    have hall := eq_top_of_place_lt hz P W hV' ⟨y, hyV, hyP⟩
    exact mem_valuationSubring_of_isIntegral (R := F) φ V hall (isIntegral_adjoinRoot z hQ g)

/-- **block V**: the valuation form gives the integral form -/
theorem onePoleAt_of_val {z : F} (hz : Transcendental ℂ z)
    [FiniteDimensional (IntermediateField.adjoin ℂ {z}) F] {Ps : Place F} {a : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (h : OnePoleValAt z Ps a Q) : OnePoleAt z Ps a Q := by
  obtain ⟨f, hh, c, s₀, N, h1, h2, h3, h4, L, _, φ, V, hV, hf⟩ := h
  refine ⟨f, hh, c, s₀, N, h1, h2, h3, fun P hP => ?_, ?_, fun hint => hf ?_⟩
  · exact isIntegral_place_of_val hz hQ P f fun L _ φ V hV => (h4 L φ V P hV).1 hP
  · exact isIntegral_place_of_val hz hQ Ps _ fun L _ φ V hV => (h4 L φ V Ps hV).2 rfl
  · exact mem_valuationSubring_of_isIntegral (R := Ps.1) φ V (fun r => hV r.1 r.2) hint

end CirclePlan.Curve
