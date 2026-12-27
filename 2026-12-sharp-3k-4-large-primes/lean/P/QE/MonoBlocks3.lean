import P.QE.MonoBlocks2

/-!
# QE/MonoBlocks3 — **`phase_transfer`**

For generic `ξ`: two finite sets of roots of the phases with the same number of points in each phase have
independent rows simultaneously (see `QE/MonoBlocks.lean`).
-/

open Polynomial Matrix

noncomputable section

namespace Circle.QE

open CirclePlan.Curve
open scoped Classical

variable {τ : Type} {d : ℕ} {P₀ : Fin d → (MvPolynomial τ ℂ)[X]} {ι : Type} [Fintype ι]
  {E : ι → (MvPolynomial τ ℂ)[X]}

/-- independence of the rows on `S` through an enumeration of `S` by a tuple of roots -/
theorem indep_iff_minor (ξ : τ → ℂ) {N n : ℕ} (z : Fin N → ℂ) (S : Finset ℂ) (e : Fin n ≃ S)
    (g : Fin n ↪ Fin N) (hg : ∀ k, z (g k) = e k) :
    LinearIndepOn ℂ (fun t => fun i => ((E i).map (MvPolynomial.eval ξ)).eval t) (S : Set ℂ) ↔
      ∃ c : Fin n → ι, (Matrix.of fun k l => ((E (c l)).map (MvPolynomial.eval ξ)).eval (z (g k))).det ≠ 0 := by
  set M : Matrix (Fin n) ι ℂ := Matrix.of fun k i => ((E i).map (MvPolynomial.eval ξ)).eval (z (g k))
  have h1 : LinearIndepOn ℂ (fun t => fun i => ((E i).map (MvPolynomial.eval ξ)).eval t) (S : Set ℂ) ↔
      LinearIndependent ℂ (fun k => M k) := by
    rw [LinearIndepOn, ← linearIndependent_equiv (show Fin n ≃ ↥(S : Set ℂ) from e)]
    have : ((fun x : ↥(S : Set ℂ) => fun i => ((E i).map (MvPolynomial.eval ξ)).eval (x : ℂ)) ∘
        (show Fin n ≃ ↥(S : Set ℂ) from e)) = fun k => M k := by
      funext k i
      simp only [Function.comp_apply, M, Matrix.of_apply, hg k]
    rw [this]
  rw [h1]
  exact ⟨minor_of_rows_indep M, fun ⟨c, hc⟩ => rows_indep_of_minor M c hc⟩

/-- **transfer between sets of roots with the same phase counts** -/
theorem phase_transfer (hsep : (pK P₀).Separable) (hgal : BlockGalois P₀) :
    Circle.Generically (σ := τ) (K := ℂ) fun ξ => ∀ S S' : Finset ℂ,
      (∀ t ∈ S, ∃ j, ((P₀ j).map (MvPolynomial.eval ξ)).IsRoot t) →
      (∀ t ∈ S', ∃ j, ((P₀ j).map (MvPolynomial.eval ξ)).IsRoot t) →
      (∀ j, (S.filter fun t => ((P₀ j).map (MvPolynomial.eval ξ)).IsRoot t).card =
        (S'.filter fun t => ((P₀ j).map (MvPolynomial.eval ξ)).IsRoot t).card) →
      LinearIndepOn ℂ (fun t => fun i => ((E i).map (MvPolynomial.eval ξ)).eval t) (S : Set ℂ) →
      LinearIndepOn ℂ (fun t => fun i => ((E i).map (MvPolynomial.eval ξ)).eval t) (S' : Set ℂ) := by
  set N := (∏ j, P₀ j).natDegree
  have hgen := generic_enum (∏ j, P₀ j) hsep
  have hpat := generically_forall_fintype (σ := τ) (ι := Σ n : Fin (N + 1), Fin n → Fin d)
    fun pt => pattern_dichotomy (E := E) hsep hgal pt.1 pt.2
  refine (hgen.and hpat).mono fun ξ ⟨⟨hlc, z, hz, hzr⟩, hP⟩ => ?_
  intro S S' hS hS' hcnt hind
  set φ := MvPolynomial.eval ξ
  -- enumerations
  have hidx : ∀ T : Finset ℂ, (∀ t ∈ T, ∃ j, ((P₀ j).map φ).IsRoot t) → ∀ s : T, ∃ i, z i = s := by
    intro T hT s
    obtain ⟨j, hj⟩ := hT s s.2
    exact root_mem_enum P₀ φ hlc z hzr hj
  choose idx hidxS using hidx S hS
  choose idx' hidxS' using hidx S' hS'
  have hidx_inj : Function.Injective idx := fun s s' h => Subtype.ext (by rw [← hidxS s, ← hidxS s', h])
  have hidx'_inj : Function.Injective idx' := fun s s' h =>
    Subtype.ext (by rw [← hidxS' s, ← hidxS' s', h])
  choose phS hphS using fun s : S => hS s s.2
  choose phS' hphS' using fun s : S' => hS' s s.2
  have huniq : ∀ (t : ℂ) (j j' : Fin d), ((P₀ j).map φ).IsRoot t → ((P₀ j').map φ).IsRoot t → j = j' := by
    intro t j j' hj hj'
    by_contra hne
    exact phases_disjoint P₀ φ hlc z hz hzr hne hj hj'
  -- fibres
  have hfibcard : ∀ (T : Finset ℂ) (phT : T → Fin d), (∀ s, ((P₀ (phT s)).map φ).IsRoot s) → ∀ j,
      Fintype.card {s : T // phT s = j} = (T.filter fun t => ((P₀ j).map φ).IsRoot t).card := by
    intro T phT hphT j
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun s _ => (s : ℂ)) (fun s hs => ?_) (fun s _ s' _ h => Subtype.ext h)
      (fun t ht => ?_)
    · rw [Finset.mem_filter] at hs ⊢
      exact ⟨s.2, hs.2 ▸ hphT s⟩
    · rw [Finset.mem_filter] at ht
      refine ⟨⟨t, ht.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact huniq t _ _ (hphT ⟨t, ht.1⟩) ht.2
  have hfib : ∀ j, Fintype.card {s : S // phS s = j} = Fintype.card {s : S' // phS' s = j} := fun j => by
    rw [hfibcard S phS hphS j, hfibcard S' phS' hphS' j, hcnt j]
  let β : S ≃ S' := (Equiv.sigmaFiberEquiv phS).symm.trans
    ((Equiv.sigmaCongrRight fun j => Fintype.equivOfCardEq (hfib j)).trans (Equiv.sigmaFiberEquiv phS'))
  have hβ : ∀ s, phS' (β s) = phS s := fun s =>
    ((Fintype.equivOfCardEq (hfib (phS s))) ⟨s, rfl⟩).2
  -- the tuples
  set n := S.card
  have hnN : n ≤ N := by
    have := Fintype.card_le_of_injective idx hidx_inj
    simpa [n] using this
  let e : Fin n ≃ S := S.equivFin.symm
  let g : Fin n ↪ Fin N := ⟨fun k => idx (e k), hidx_inj.comp e.injective⟩
  let g' : Fin n ↪ Fin N := ⟨fun k => idx' (β (e k)), hidx'_inj.comp (β.injective.comp e.injective)⟩
  set ph : Fin n → Fin d := fun k => phS (e k)
  have hg : ∀ k, z (g k) = e k := fun k => hidxS _
  have hg' : ∀ k, z (g' k) = (e.trans β) k := fun k => hidxS' _
  have hmg : ∀ k, ((P₀ (ph k)).map φ).IsRoot (z (g k)) := fun k => by rw [hg]; exact hphS _
  have hmg' : ∀ k, ((P₀ (ph k)).map φ).IsRoot (z (g' k)) := fun k => by
    rw [hg', Equiv.trans_apply, show ph k = phS' (β (e k)) from (hβ (e k)).symm]
    exact hphS' _
  have hd := hP ⟨⟨n, Nat.lt_succ_of_le hnN⟩, ph⟩ hlc z hz hzr
  obtain ⟨c, hc⟩ := (indep_iff_minor ξ z S e g hg).1 hind
  rw [indep_iff_minor ξ z S' (e.trans β) g' hg']
  rcases hd with h | h
  · exact h g' hmg'
  · exact absurd (h g hmg c) hc

end Circle.QE
