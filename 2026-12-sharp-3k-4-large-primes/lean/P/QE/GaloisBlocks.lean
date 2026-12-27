import P.QE.MonoBlocks3

/-!
# QE/GaloisBlocks — the product of the symmetric groups of the phases from double transitivity and a
transposition in each phase

The source (paper part w3-roots, proof of `lem:w3-phases`): "the monodromy of each phase is doubly transitive; the
transposition argument ... exchanges two roots of `P_l` and fixes all other roots of all phases. So the monodromy
contains every transposition within a phase; it preserves the phases; hence it is the product of the symmetric
groups."

Galois form, over `K = ℂ(ξ)` in the splitting field `L` of `p₀ = ∏_j P₀ j`:
* `PhaseTwoTransitive P₀` (the source's double transitivity, Theorem A's (G1) `GaloisTwoTransitive` per phase): for
  each phase `j` and pairs of distinct roots `(a, b)`, `(c, e)` of `P₀ j`, some `σ ∈ Gal(L/K)` maps `a ↦ c`, `b ↦ e`;
* `PhaseSwap P₀` (the source's transposition, Theorem A's (G2) `GaloisHasSwap` per phase): for each phase `j`, some
  `σ ∈ Gal(L/K)` exchanges two roots of `P₀ j` and fixes every other root of `p₀`.

`blockGalois_of` : these two give `BlockGalois P₀` (proved here: conjugation gives every transposition inside a
phase; induction on the length of the tuples).
-/

open Polynomial

noncomputable section

namespace Circle.QE

variable {τ : Type} {d : ℕ}

/-- roots of the phase `j` in the splitting field of the product -/
def IsPhaseRoot (P₀ : Fin d → (MvPolynomial τ ℂ)[X]) (j : Fin d) (x : (pK P₀).SplittingField) : Prop :=
  aeval x ((P₀ j).map (algebraMap _ (KK τ))) = 0

/-- **(G1) per phase**: the Galois group acts doubly transitively on the roots of each phase -/
def PhaseTwoTransitive (P₀ : Fin d → (MvPolynomial τ ℂ)[X]) : Prop :=
  ∀ (j : Fin d) (a b c e : (pK P₀).SplittingField), a ≠ b → c ≠ e → IsPhaseRoot P₀ j a →
    IsPhaseRoot P₀ j b → IsPhaseRoot P₀ j c → IsPhaseRoot P₀ j e →
    ∃ σ : (pK P₀).SplittingField ≃ₐ[KK τ] (pK P₀).SplittingField, σ a = c ∧ σ b = e

/-- **(G2) per phase**: a transposition of two roots of each phase, fixing all other roots of `p₀` -/
def PhaseSwap (P₀ : Fin d → (MvPolynomial τ ℂ)[X]) : Prop :=
  ∀ j : Fin d, ∃ (σ : (pK P₀).SplittingField ≃ₐ[KK τ] (pK P₀).SplittingField) (a b : (pK P₀).SplittingField),
    a ≠ b ∧ IsPhaseRoot P₀ j a ∧ IsPhaseRoot P₀ j b ∧ σ a = b ∧ σ b = a ∧
    ∀ x ∈ (pK P₀).rootSet (pK P₀).SplittingField, x ≠ a → x ≠ b → σ x = x

variable {P₀ : Fin d → (MvPolynomial τ ℂ)[X]}

theorem isPhaseRoot_algEquiv (σ : (pK P₀).SplittingField ≃ₐ[KK τ] (pK P₀).SplittingField) {j : Fin d}
    {x : (pK P₀).SplittingField} (hx : IsPhaseRoot P₀ j x) : IsPhaseRoot P₀ j (σ x) := by
  unfold IsPhaseRoot at hx ⊢
  rw [show σ x = σ.toAlgHom x from rfl, aeval_algHom_apply, hx, map_zero]

theorem mem_rootSet_of_phase (hp : pK P₀ ≠ 0) {j : Fin d} {x : (pK P₀).SplittingField}
    (hx : IsPhaseRoot P₀ j x) : x ∈ (pK P₀).rootSet (pK P₀).SplittingField := by
  rw [mem_rootSet']
  refine ⟨Polynomial.map_ne_zero (f := algebraMap (KK τ) _) hp, ?_⟩
  show aeval x ((∏ j, P₀ j).map (algebraMap _ (KK τ))) = 0
  rw [Polynomial.map_prod, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hx

theorem mem_rootSet_algEquiv (σ : (pK P₀).SplittingField ≃ₐ[KK τ] (pK P₀).SplittingField)
    {x : (pK P₀).SplittingField} (hx : x ∈ (pK P₀).rootSet (pK P₀).SplittingField) :
    σ x ∈ (pK P₀).rootSet (pK P₀).SplittingField := by
  rw [mem_rootSet'] at hx ⊢
  refine ⟨hx.1, ?_⟩
  rw [show σ x = σ.toAlgHom x from rfl, aeval_algHom_apply, hx.2, map_zero]

/-- every transposition inside a phase -/
theorem exists_phase_swap (_hp : pK P₀ ≠ 0) (h2 : PhaseTwoTransitive P₀) (hs : PhaseSwap P₀) {j : Fin d}
    {a b : (pK P₀).SplittingField} (hab : a ≠ b) (ha : IsPhaseRoot P₀ j a) (hb : IsPhaseRoot P₀ j b) :
    ∃ σ : (pK P₀).SplittingField ≃ₐ[KK τ] (pK P₀).SplittingField, σ a = b ∧ σ b = a ∧
      ∀ x ∈ (pK P₀).rootSet (pK P₀).SplittingField, x ≠ a → x ≠ b → σ x = x := by
  obtain ⟨τ₀, a0, b0, hab0, ha0, hb0, hτa, hτb, hτx⟩ := hs j
  obtain ⟨ρ, hρa, hρb⟩ := h2 j a0 b0 a b hab0 hab ha0 hb0 ha hb
  refine ⟨ρ.symm.trans (τ₀.trans ρ), ?_, ?_, fun x hx hxa hxb => ?_⟩
  · simp only [AlgEquiv.trans_apply]
    rw [← hρa, AlgEquiv.symm_apply_apply, hτa, hρb]
  · simp only [AlgEquiv.trans_apply]
    rw [← hρb, AlgEquiv.symm_apply_apply, hτb, hρa]
  · simp only [AlgEquiv.trans_apply]
    have hx' := mem_rootSet_algEquiv ρ.symm hx
    have h1 : ρ.symm x ≠ a0 := fun h => hxa (by rw [← hρa, ← h, AlgEquiv.apply_symm_apply])
    have h2' : ρ.symm x ≠ b0 := fun h => hxb (by rw [← hρb, ← h, AlgEquiv.apply_symm_apply])
    rw [hτx _ hx' h1 h2', AlgEquiv.apply_symm_apply]

/-- **`BlockGalois` from (G1) and (G2) per phase** -/
theorem blockGalois_of (hp : pK P₀ ≠ 0) (h2 : PhaseTwoTransitive P₀) (hs : PhaseSwap P₀) :
    BlockGalois P₀ := by
  intro n
  induction n with
  | zero => exact fun u v _ _ _ => ⟨AlgEquiv.refl, fun k => k.elim0⟩
  | succ n ih =>
    intro u v hu hv hph
    obtain ⟨σ, hσ⟩ := ih (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) (hu.comp (Fin.castSucc_injective n))
      (hv.comp (Fin.castSucc_injective n)) (fun k => hph k.castSucc)
    obtain ⟨j, hju, hjv⟩ := hph (Fin.last n)
    set a := σ (u (Fin.last n))
    set b := v (Fin.last n)
    have ha : IsPhaseRoot P₀ j a := isPhaseRoot_algEquiv σ hju
    by_cases hab : a = b
    · refine ⟨σ, fun k => ?_⟩
      induction k using Fin.lastCases with
      | last => exact hab
      | cast k => exact hσ k
    · obtain ⟨s, hsa, hsb, hsx⟩ := exists_phase_swap hp h2 hs hab ha hjv
      refine ⟨σ.trans s, fun k => ?_⟩
      induction k using Fin.lastCases with
      | last => simp only [AlgEquiv.trans_apply]; exact hsa
      | cast k =>
        simp only [AlgEquiv.trans_apply]
        have hk : σ (u k.castSucc) = v k.castSucc := hσ k
        rw [hk]
        obtain ⟨j', -, hj'⟩ := hph k.castSucc
        refine hsx _ (mem_rootSet_of_phase hp hj') (fun h => ?_) (fun h => ?_)
        · rw [← hk] at h
          exact absurd (hu (σ.injective h)) (Fin.castSucc_ne_last k)
        · exact absurd (hv h) (Fin.castSucc_ne_last k)

end Circle.QE
