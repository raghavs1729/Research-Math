import P.QE.PhaseTwo
import P.QE.Q36Mono

/-!
# QE/PhaseTwo2 — **(G1) per phase from `LTensor` and the irreducibility of the phases**

`two_trans_big`: double transitivity in the splitting field of one factor passes to the splitting field of the
product (the embedding of splitting fields is surjective on the roots of the factor; automorphisms extend to the
normal extension, `AlgEquiv.liftNormal`).

`phaseTwoTransitive_of`: for the quarter's reduced phases `redPh j` (`F(ζ_j T^{Q/d}, T^N X(T))` with its power of `T`
removed), `PhaseTwoTransitive` holds given the library fact `LTensor` (`S5/TwoPrime.lean`), two digits on every
arc of the list, and the irreducibility of `F(ζ_j z^{Q/d}, x)` in `ℂ[z, x]` (source: paper part w3-roots, proof of
`lem:w3-phases`: "since `F` is irreducible over `\overline{ℂ(w)} ⊇ ℂ(T)`, each `F_l` is irreducible over `ℂ(T)`").
-/

open Polynomial

noncomputable section

namespace Circle.QE

open Circle Circle.QB Circle.S5 Circle.S5c

variable {m₁ m₂ m₃ : ℕ}

/-- **double transitivity from the splitting field of a factor to that of the product** -/
theorem two_trans_big {d : ℕ} (P₀ : Fin d → (Rξ m₁ m₂ m₃)[X]) (j : Fin d) (hpK : pK P₀ ≠ 0)
    (h2 : ∀ u v : Fin 2 ↪ (redK (P₀ j)).rootSet (Lξ (P₀ j)),
      ∃ σ : Lξ (P₀ j) ≃ₐ[Kξ m₁ m₂ m₃] Lξ (P₀ j), ∀ k, σ (u k) = v k)
    (a b c e : (pK P₀).SplittingField) (hab : a ≠ b) (hce : c ≠ e) (ha : IsPhaseRoot P₀ j a)
    (hb : IsPhaseRoot P₀ j b) (hc : IsPhaseRoot P₀ j c) (he : IsPhaseRoot P₀ j e) :
    ∃ σ : (pK P₀).SplittingField ≃ₐ[Kξ m₁ m₂ m₃] (pK P₀).SplittingField, σ a = c ∧ σ b = e := by
  classical
  set p := redK (P₀ j) with hp
  have hdvd : p ∣ pK P₀ := by
    unfold pK
    exact Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hp0 : p ≠ 0 := fun h => hpK (by rw [h, zero_dvd_iff] at hdvd; exact hdvd)
  have hsplit : Splits (p.map (algebraMap (Kξ m₁ m₂ m₃) (pK P₀).SplittingField)) :=
    (SplittingField.splits (pK P₀)).of_dvd (Polynomial.map_ne_zero hpK) (Polynomial.map_dvd _ hdvd)
  let ι : Lξ (P₀ j) →ₐ[Kξ m₁ m₂ m₃] (pK P₀).SplittingField := SplittingField.lift p hsplit
  letI : Algebra (Lξ (P₀ j)) (pK P₀).SplittingField := ι.toRingHom.toAlgebra
  haveI : IsScalarTower (Kξ m₁ m₂ m₃) (Lξ (P₀ j)) (pK P₀).SplittingField := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have hιalg : ∀ x : Lξ (P₀ j), algebraMap (Lξ (P₀ j)) (pK P₀).SplittingField x = ι x := fun x => rfl
  -- roots of `p` in `L` come from roots in `Lj`
  have hpre : ∀ x : (pK P₀).SplittingField, IsPhaseRoot P₀ j x →
      ∃ x' : Lξ (P₀ j), x' ∈ p.rootSet (Lξ (P₀ j)) ∧ ι x' = x := by
    intro x hx
    set p' := p.map (algebraMap (Kξ m₁ m₂ m₃) (Lξ (P₀ j)))
    have hcard : Multiset.card p'.roots = p'.natDegree :=
      (SplittingField.splits p).natDegree_eq_card_roots.symm
    have hmap : p'.map (ι : Lξ (P₀ j) →+* (pK P₀).SplittingField) = p.map (algebraMap (Kξ m₁ m₂ m₃) (pK P₀).SplittingField) := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext fun y => ι.commutes y
    have hr := roots_map_of_injective_of_card_eq_natDegree (f := (ι : Lξ (P₀ j) →+* (pK P₀).SplittingField)) ι.injective hcard
    have hxr : x ∈ (p.map (algebraMap (Kξ m₁ m₂ m₃) (pK P₀).SplittingField)).roots := by
      rw [mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def]
      exact hx
    rw [← hmap, ← hr] at hxr
    obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hxr
    refine ⟨x', ?_, rfl⟩
    rw [mem_rootSet']
    refine ⟨Polynomial.map_ne_zero hp0, ?_⟩
    have := (mem_roots (Polynomial.map_ne_zero hp0)).1 hx'
    rwa [IsRoot, eval_map, ← aeval_def] at this
  obtain ⟨a', ha', rfl⟩ := hpre a ha
  obtain ⟨b', hb', rfl⟩ := hpre b hb
  obtain ⟨c', hc', rfl⟩ := hpre c hc
  obtain ⟨e', he', rfl⟩ := hpre e he
  have hab' : a' ≠ b' := fun h => hab (by rw [h])
  have hce' : c' ≠ e' := fun h => hce (by rw [h])
  let u : Fin 2 ↪ p.rootSet (Lξ (P₀ j)) := ⟨![⟨a', ha'⟩, ⟨b', hb'⟩], by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [Subtype.ext_iff]⟩
  let v : Fin 2 ↪ p.rootSet (Lξ (P₀ j)) := ⟨![⟨c', hc'⟩, ⟨e', he'⟩], by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [Subtype.ext_iff]⟩
  obtain ⟨σ', hσ'⟩ := h2 u v
  let χ : @AlgEquiv (Kξ m₁ m₂ m₃) (Lξ (P₀ j)) (Lξ (P₀ j)) _ _ _ _ Algebra.toSMul Algebra.toSMul :=
    AlgEquiv.ofCommutes σ'.toRingEquiv fun r => σ'.commutes r
  have hχ : ∀ x, χ x = σ' x := fun x => rfl
  set τ := χ.liftNormal (pK P₀).SplittingField
  let σ : (pK P₀).SplittingField ≃ₐ[Kξ m₁ m₂ m₃] (pK P₀).SplittingField :=
    AlgEquiv.ofCommutes τ.toRingEquiv fun r => τ.commutes r
  have hστ : ∀ x, σ x = τ x := fun x => rfl
  refine ⟨σ, ?_, ?_⟩
  · have h0 : σ' a' = c' := hσ' 0
    rw [hστ, ← hιalg, AlgEquiv.liftNormal_commutes, hχ, h0]; rfl
  · have h1 : σ' b' = e' := hσ' 1
    rw [hστ, ← hιalg, AlgEquiv.liftNormal_commutes, hχ, h1]; rfl

end Circle.QE
