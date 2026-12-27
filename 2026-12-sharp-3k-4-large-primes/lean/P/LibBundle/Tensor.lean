import Mathlib

/-!
# LibBundle/Tensor — the tensor product over `ℂ` of two domains is a domain

(L.tensor; Milne, *Algebraic Geometry*, Prop. 4.15; Bourbaki, Algèbre V §17.) Absent from mathlib.

* `exists_algHom_ne_zero`: a nonzero element of a finitely generated `ℂ`-algebra that is a domain stays
  nonzero at some `ℂ`-point (Nullstellensatz, `MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`).
* `isDomain_tensorProduct`: `A ⊗[ℂ] B` is a domain for any commutative `ℂ`-algebras `A`, `B` that are
  domains. Proof: write `x = Σ aᵢ ⊗ 𝒞ᵢ`, `y = Σ cⱼ ⊗ 𝒞ⱼ` in a `ℂ`-basis `𝒞` of `B`; if `x, y ≠ 0` pick
  `a_{i₀}, c_{j₀} ≠ 0`; in the finitely generated subalgebra `A₀ ⊆ A` of the coefficients (`A₀ ⊗ B → A ⊗ B`
  is injective, `B` flat) take a point `φ : A₀ → ℂ` with `φ(a_{i₀} c_{j₀}) ≠ 0`; then `φ ⊗ id` sends `xy = 0`
  to `(Σ φ(aᵢ) 𝒞ᵢ)(Σ φ(cⱼ) 𝒞ⱼ) = 0` in the domain `B`, so one factor vanishes, and so do all its
  coefficients, contradicting `φ(a_{i₀}) φ(c_{j₀}) ≠ 0`.
-/

open TensorProduct

noncomputable section

namespace LibBundle

/-- **a point where a nonzero element does not vanish** (Nullstellensatz) -/
theorem exists_algHom_ne_zero {A₀ : Type*} [CommRing A₀] [Algebra ℂ A₀] [Algebra.FiniteType ℂ A₀]
    [IsDomain A₀] (f : A₀) (hf : f ≠ 0) : ∃ φ : A₀ →ₐ[ℂ] ℂ, φ f ≠ 0 := by
  classical
  obtain ⟨N, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℂ A₀)
  set P : Ideal (MvPolynomial (Fin N) ℂ) := RingHom.ker (π : MvPolynomial (Fin N) ℂ →+* A₀) with hP
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, rfl⟩ := hπ f
  have hg : g ∉ P := fun h => hf (by simpa [hP] using h)
  have hV := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P
  rw [← hV, MvPolynomial.mem_vanishingIdeal_iff] at hg
  push Not at hg
  obtain ⟨x, hx, hgx⟩ := hg
  have hker : ∀ a ∈ P, MvPolynomial.aeval x a = 0 := fun a ha =>
    (MvPolynomial.mem_zeroLocus_iff.mp hx) a ha
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let φ : A₀ →ₐ[ℂ] ℂ := (Ideal.Quotient.liftₐ P (MvPolynomial.aeval x) hker).comp
    e.symm.toAlgHom
  refine ⟨φ, ?_⟩
  have h1 : e.symm (π g) = Ideal.Quotient.mk P g := e.symm_apply_eq.mpr rfl
  have h2 : φ (π g) = MvPolynomial.aeval x g := by
    show (Ideal.Quotient.liftₐ P (MvPolynomial.aeval x) hker) (e.symm (π g)) = _
    rw [h1]
    rfl
  rw [h2]
  exact hgx

/-- no zero divisors in `A ⊗[ℂ] B` -/
theorem noZeroDivisors_tensorProduct (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] [IsDomain A] [IsDomain B] : NoZeroDivisors (A ⊗[ℂ] B) := by
  classical
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hx, hy⟩ := hne
  let 𝒞 := Module.Basis.ofVectorSpace ℂ B
  let E := TensorProduct.equivFinsuppOfBasisRight (M := A) 𝒞
  set fx := E x with hfx
  set fy := E y with hfy
  have hxs : x = fx.sum fun i m => m ⊗ₜ 𝒞 i := by
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply, hfx, LinearEquiv.symm_apply_apply]
  have hys : y = fy.sum fun i m => m ⊗ₜ 𝒞 i := by
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply, hfy, LinearEquiv.symm_apply_apply]
  obtain ⟨i0, hi0⟩ : ∃ i, fx i ≠ 0 := by
    by_contra h; push Not at h
    apply hx; rw [hxs, show fx = 0 from Finsupp.ext h, Finsupp.sum_zero_index]
  obtain ⟨j0, hj0⟩ : ∃ j, fy j ≠ 0 := by
    by_contra h; push Not at h
    apply hy; rw [hys, show fy = 0 from Finsupp.ext h, Finsupp.sum_zero_index]
  -- the finitely generated subalgebra of the coefficients
  set S : Finset A := fx.support.image fx ∪ fy.support.image fy with hS
  let A0 := Algebra.adjoin ℂ (S : Set A)
  have : Algebra.FiniteType ℂ A0 :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset S)
  have hmemx : ∀ i, fx i ∈ A0 := fun i => by
    by_cases hi : i ∈ fx.support
    · exact Algebra.subset_adjoin (by
        simp only [hS, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
          Finset.mem_coe]
        exact Or.inl ⟨i, hi, rfl⟩)
    · rw [Finsupp.notMem_support_iff.mp hi]; exact zero_mem _
  have hmemy : ∀ j, fy j ∈ A0 := fun j => by
    by_cases hj : j ∈ fy.support
    · exact Algebra.subset_adjoin (by
        simp only [hS, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
          Finset.mem_coe]
        exact Or.inr ⟨j, hj, rfl⟩)
    · rw [Finsupp.notMem_support_iff.mp hj]; exact zero_mem _
  let cx : _ → A0 := fun i => ⟨fx i, hmemx i⟩
  let cy : _ → A0 := fun j => ⟨fy j, hmemy j⟩
  let x0 : A0 ⊗[ℂ] B := ∑ i ∈ fx.support, cx i ⊗ₜ 𝒞 i
  let y0 : A0 ⊗[ℂ] B := ∑ j ∈ fy.support, cy j ⊗ₜ 𝒞 j
  let ι : A0 ⊗[ℂ] B →ₐ[ℂ] A ⊗[ℂ] B := Algebra.TensorProduct.map A0.val (AlgHom.id ℂ B)
  have hι : Function.Injective ι :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) A0.val.toLinearMap
      Subtype.val_injective
  have hιx : ι x0 = x := by
    rw [hxs, Finsupp.sum]
    simp only [x0, map_sum, ι, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
      AlgHom.coe_id, id, cx]
  have hιy : ι y0 = y := by
    rw [hys, Finsupp.sum]
    simp only [y0, map_sum, ι, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
      AlgHom.coe_id, id, cy]
  have h00 : x0 * y0 = 0 := hι (by rw [map_mul, hιx, hιy, hxy, map_zero])
  -- a point
  have hf0 : cx i0 * cy j0 ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    exact mul_ne_zero hi0 hj0 this
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero (cx i0 * cy j0) hf0
  let Ψ : A0 ⊗[ℂ] B →ₐ[ℂ] B :=
    (Algebra.TensorProduct.lid ℂ B).toAlgHom.comp (Algebra.TensorProduct.map φ (AlgHom.id ℂ B))
  have hΨ : ∀ a b, Ψ (a ⊗ₜ b) = φ a • b := fun a b => by simp [Ψ]
  have hzero : ∀ (s : Finset _) (g : _ → ℂ), ∑ i ∈ s, g i • 𝒞 i = 0 → ∀ i ∈ s, g i = 0 :=
    fun s g h => linearIndependent_iff'.mp 𝒞.linearIndependent s g h
  have hprod := congrArg Ψ h00
  rw [map_mul, map_zero] at hprod
  rcases mul_eq_zero.mp hprod with h | h
  · simp only [x0, map_sum, hΨ] at h
    have := hzero _ _ h i0 (Finsupp.mem_support_iff.mpr hi0)
    exact hφ (by rw [map_mul, this, zero_mul])
  · simp only [y0, map_sum, hΨ] at h
    have := hzero _ _ h j0 (Finsupp.mem_support_iff.mpr hj0)
    exact hφ (by rw [map_mul, this, mul_zero])

/-- **(L.tensor)**: the tensor product over `ℂ` of two domains is a domain -/
theorem isDomain_tensorProduct (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] [IsDomain A] [IsDomain B] : IsDomain (A ⊗[ℂ] B) := by
  have := noZeroDivisors_tensorProduct A B
  have : Nontrivial (A ⊗[ℂ] B) := inferInstance
  exact NoZeroDivisors.to_isDomain _

/-- (L.tensor) as a named statement, for consumers that take it as a hypothesis -/
def TensorDomain : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] [IsDomain A] [IsDomain B],
    IsDomain (A ⊗[ℂ] B)

theorem tensorDomain : TensorDomain := fun A B _ _ _ _ _ _ => isDomain_tensorProduct A B

end LibBundle
