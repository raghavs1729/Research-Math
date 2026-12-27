import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# S45/GraphGenAlg — two lemmas of differential algebra (library)

* `algebraicIndependent_of_derivations` (G0): if derivations `δ_j` of a field `M` of characteristic zero vanish on a
  subfield `N` and `δ_j (c_k) = δ_{jk}`, then the `c_k` are algebraically independent over `N`.
* `exists_basis_const` (G1): a subspace `W ≤ ι → M` stable under a set `𝒟` of derivations (coordinatewise) has a
  basis whose entries are constants of `𝒟`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace GraphGenAlg

/-- a nonzero partial derivative has smaller total degree -/
theorem totalDegree_pderiv_lt {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R} {j : σ}
    (h : pderiv j p ≠ 0) : (pderiv j p).totalDegree < p.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv j p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : m + Finsupp.single j 1 ∈ p.support := mem_support_iff.2 (left_ne_zero_of_mul hm)
    have h2 := le_totalDegree h1
    rwa [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at h2
  obtain ⟨m, hm⟩ := support_nonempty.2 h
  have hpos := key m hm
  have hle : (pderiv j p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  omega

variable {R M : Type*} [CommRing R] [Field M] [Algebra R M]

/-- **G0**: algebraic independence from derivations with `δ_j (c_k) = δ_{jk}` -/
theorem algebraicIndependent_of_derivations [CharZero M] (N : Subfield M) {r : ℕ}
    (δ : Fin r → Derivation R M M) (hδ : ∀ j, ∀ a ∈ N, δ j a = 0) (c : Fin r → M)
    (hc : ∀ j k, δ j (c k) = if j = k then 1 else 0) : AlgebraicIndependent N c := by
  classical
  rw [algebraicIndependent_iff]
  have chain : ∀ (j : Fin r) (p : MvPolynomial (Fin r) N), δ j (aeval c p) = aeval c (pderiv j p) := by
    intro j p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, pderiv_C, map_zero]
      exact hδ j _ a.2
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p n hp =>
      rw [map_mul, Derivation.leibniz, hp, aeval_X, hc, Derivation.leibniz, map_add, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, aeval_X]
      by_cases hjn : j = n
      · subst hjn
        rw [ite_eq_left rfl, pderiv_X_self, map_one]
      · rw [ite_eq_right hjn, pderiv_X_of_ne (Ne.symm hjn), map_zero]
  suffices H : ∀ n, ∀ p : MvPolynomial (Fin r) N, p.totalDegree = n → aeval c p = 0 → p = 0 from
    fun p => H _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p h hp
  have hz : ∀ j, pderiv j p = 0 := fun j => by
    by_contra hne
    exact hne (ih _ (h ▸ totalDegree_pderiv_lt hne) _ rfl (by rw [← chain, hp, map_zero]))
  have hC : p = C (p.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
        by_contra! h'
        exact hm (Finsupp.ext h')
      have h1 := congrArg (fun q : MvPolynomial (Fin r) N => q.coeff (m - Finsupp.single j 1)) (hz j)
      rw [coeff_pderiv, MvPolynomial.coeff_zero] at h1
      have hm' : m - Finsupp.single j 1 + Finsupp.single j 1 = m := by
        ext k
        by_cases hk : k = j
        · subst hk
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hk]
      rw [hm'] at h1
      rw [coeff_C, ite_eq_right hm]
      rcases mul_eq_zero.1 h1 with h0 | h0
      · rw [h0]
      · exfalso
        exact Nat.cast_add_one_ne_zero _ h0
  rw [hC] at hp ⊢
  rw [aeval_C] at hp
  have h0 : p.coeff 0 = 0 := (algebraMap N M).injective (by rw [hp, map_zero])
  rw [h0, map_zero]

/-- **G1**: a subspace stable under a set of derivations has a basis with constant entries -/
theorem exists_basis_const {ι : Type*} [Fintype ι] (N : Subfield M) (𝒟 : Set (Derivation R M M))
    (hN : ∀ a, (∀ δ ∈ 𝒟, δ a = 0) → a ∈ N) (W : Submodule M (ι → M))
    (hW : ∀ δ ∈ 𝒟, ∀ u ∈ W, (fun a => δ (u a)) ∈ W) :
    ∃ (r : ℕ) (b : Fin r → ι → M), (∀ k a, b k a ∈ N) ∧ LinearIndependent M b ∧
      Submodule.span M (Set.range b) = W := by
  classical
  let S : Set (ι → M) := {u | u ∈ W ∧ ∀ a, u a ∈ N}
  let supp : (ι → M) → Finset ι := fun u => Finset.univ.filter fun a => u a ≠ 0
  have msupp : ∀ (u : ι → M) (a : ι), a ∈ supp u ↔ u a ≠ 0 := fun u a => by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
  have hspan : ∀ n, ∀ u ∈ W, (supp u).card ≤ n → u ∈ Submodule.span M S := by
    intro n
    induction n with
    | zero =>
      intro u _ hu
      have h0 : u = 0 := by
        funext a
        by_contra ha
        have h1 : a ∈ supp u := (msupp u a).2 ha
        rw [Nat.le_zero, Finset.card_eq_zero] at hu
        rw [hu] at h1
        exact absurd h1 (Finset.notMem_empty _)
      rw [h0]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro u hu hcard
      by_cases hu0 : u = 0
      · rw [hu0]
        exact Submodule.zero_mem _
      let T : Set (ι → M) := {v | v ∈ W ∧ v ≠ 0 ∧ supp v ⊆ supp u}
      obtain ⟨v, ⟨hvW, hv0, hvs⟩, hmin⟩ :=
        WellFounded.has_min (measure fun v : ι → M => (supp v).card).wf T
          ⟨u, hu, hu0, Finset.Subset.refl _⟩
      obtain ⟨a0, ha0⟩ : ∃ a, v a ≠ 0 := by
        by_contra! h
        exact hv0 (funext h)
      set v' : ι → M := (v a0)⁻¹ • v with hv'
      have hv'W : v' ∈ W := W.smul_mem _ hvW
      have hv'a : v' a0 = 1 := by simp [hv', ha0]
      have hsupp' : supp v' = supp v := by
        ext a
        rw [msupp, msupp]
        simp [hv', ha0]
      have hconst : ∀ δ ∈ 𝒟, ∀ a, δ (v' a) = 0 := by
        intro δ hδ
        by_contra hne
        have hdW : (fun a => δ (v' a)) ∈ W := hW δ hδ v' hv'W
        have hd0 : (fun a => δ (v' a)) ≠ 0 := by
          obtain ⟨a, ha⟩ := not_forall.1 hne
          exact fun h => ha (congrFun h a)
        have hsub : supp (fun a => δ (v' a)) ⊆ supp v := by
          rw [← hsupp']
          intro a ha
          rw [msupp] at ha ⊢
          intro h
          exact ha (by rw [h, map_zero])
        have hlt : (supp (fun a => δ (v' a))).card < (supp v).card := by
          refine Finset.card_lt_card ⟨hsub, fun h => ?_⟩
          have h1 := h ((msupp v a0).2 ha0)
          rw [msupp, hv'a] at h1
          exact h1 δ.map_one_eq_zero
        exact hmin _ ⟨hdW, hd0, hsub.trans hvs⟩ hlt
      have hv'S : v' ∈ S := ⟨hv'W, fun a => hN _ fun δ hδ => hconst δ hδ a⟩
      have hrest : u - u a0 • v' ∈ Submodule.span M S := by
        refine ih _ (W.sub_mem hu (W.smul_mem _ hv'W)) ?_
        have hsub : supp (u - u a0 • v') ⊆ (supp u).erase a0 := by
          intro a ha
          rw [msupp] at ha
          rw [Finset.mem_erase, msupp]
          refine ⟨?_, ?_⟩
          · rintro rfl
            apply ha
            simp [hv'a]
          · intro hua
            apply ha
            have h1 : v' a = 0 := by
              by_contra h
              have h2 : a ∈ supp v' := (msupp v' a).2 h
              rw [hsupp'] at h2
              exact (msupp u a).1 (hvs h2) hua
            simp [hua, h1]
        have ha0u : a0 ∈ supp u := hvs ((msupp v a0).2 ha0)
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ha0u] at h3
        have h4 : 0 < (supp u).card := Finset.card_pos.2 ⟨a0, ha0u⟩
        omega
      have hu' : u = (u - u a0 • v') + u a0 • v' := (sub_add_cancel _ _).symm
      rw [hu']
      exact Submodule.add_mem _ hrest (Submodule.smul_mem _ _ (Submodule.subset_span hv'S))
  have hWS : Submodule.span M S = W :=
    le_antisymm (Submodule.span_le.2 fun u hu => hu.1) fun u hu => hspan _ u hu le_rfl
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent M S
  have : Finite B := hBli.finite
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  refine ⟨r, fun k => (e.symm k : ι → M), fun k a => (hBS (e.symm k).2).2 a, ?_, ?_⟩
  · exact hBli.comp _ e.symm.injective
  · rw [← hWS, ← hBspan]
    congr 1
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩

end GraphGenAlg

end S45

end Circle
