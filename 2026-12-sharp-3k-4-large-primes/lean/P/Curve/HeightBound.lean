import P.Curve.Library

/-!
# L3, algebraic part: a height bound from algebraically independent variables

If a prime `P` of `k[τ][ρ]` meets `k[ρ]` only in `0`, then localizing at `k[ρ] ∖ 0` (mathlib's
`MvPolynomial.isLocalization`) keeps the height (`IsLocalization.height_map_of_disjoint`) and lands in
`K[τ]`, `K = Frac k[ρ]`, of dimension `card τ`. Renamed: a prime `I` of `k[σ]` with no nonzero polynomial in
the variables `s ⊆ σ` has height `≤ card σ − card s`.
-/

open MvPolynomial

namespace CirclePlan.Curve

variable {k : Type*} [Field k]

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem height_le_card_of_disjoint {ρ τ : Type*} [Fintype τ]
    (P : Ideal (MvPolynomial τ (MvPolynomial ρ k))) [P.IsPrime]
    (h : ∀ a : MvPolynomial ρ k, C a ∈ P → a = 0) : P.height ≤ Fintype.card τ := by
  set M := nonZeroDivisors (MvPolynomial ρ k)
  set K := FractionRing (MvPolynomial ρ k)
  have hdisj : Disjoint ((M.map (C (σ := τ)) : Submonoid _) : Set (MvPolynomial τ (MvPolynomial ρ k)))
      (P : Set _) := by
    rw [Set.disjoint_left]
    rintro x ⟨m, hm, rfl⟩ hx
    exact nonZeroDivisors.ne_zero hm (h m hx)
  rw [← IsLocalization.height_map_of_disjoint (M.map (C (σ := τ))) (S := MvPolynomial τ K) P hdisj]
  have hP : (P.map (algebraMap _ (MvPolynomial τ K))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (M.map (C (σ := τ))) _ P ‹_› hdisj
  have hle := Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card] at hle
  exact_mod_cast hle

/-- `k[σ] ≃ k[σ ∖ s][s]` -/
noncomputable def splitEquiv {σ : Type*} (s : Set σ) [DecidablePred (· ∈ s)] :
    MvPolynomial σ k ≃ₐ[k] MvPolynomial {i // i ∉ s} (MvPolynomial {i // i ∈ s} k) :=
  (renameEquiv k ((Equiv.sumCompl (· ∈ s)).symm.trans (Equiv.sumComm _ _))).trans
    (sumAlgEquiv k _ _)

theorem splitEquiv_symm_C {σ : Type*} (s : Set σ) [DecidablePred (· ∈ s)]
    (a : MvPolynomial {i // i ∈ s} k) : (splitEquiv s).symm (C a) = rename Subtype.val a := by
  apply (splitEquiv s).injective
  rw [AlgEquiv.apply_symm_apply]
  induction a using MvPolynomial.induction_on with
  | C c => simp [splitEquiv, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [splitEquiv, Equiv.sumCompl, i.2]

/-- **height bound**: a prime with no nonzero polynomial in the variables `s` has height
`≤ card σ − card s` -/
theorem height_le_of_indep {σ : Type*} [Fintype σ] (s : Set σ) [DecidablePred (· ∈ s)]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
    (h : ∀ a : MvPolynomial {i // i ∈ s} k, rename Subtype.val a ∈ I → a = 0) :
    I.height ≤ (Fintype.card σ - Fintype.card {i // i ∈ s} : ℕ) := by
  have hI := RingEquiv.height_comap (splitEquiv (k := k) s).toRingEquiv.symm I
  rw [← hI, ← Fintype.card_subtype_compl]
  refine height_le_card_of_disjoint _ fun a ha => h a ?_
  rw [Ideal.mem_comap] at ha
  rwa [← splitEquiv_symm_C]

end CirclePlan.Curve
