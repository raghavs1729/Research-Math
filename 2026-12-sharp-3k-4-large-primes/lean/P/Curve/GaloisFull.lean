import P.Curve.MonoTransfer

/-!
# `FullGalois` from double transitivity and a transposition (Jordan)

The source's route to the symmetric monodromy group (focalroots.md, "Permuting the roots"): the group acts doubly
transitively on the roots and contains a transposition. With mathlib's Jordan theorem
(`Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem`) and "2-transitive ⇒ primitive" this gives the
full symmetric group, hence `FullGalois` (`fullGalois_of_two_transitive_of_swap`).
-/

open Polynomial

namespace CirclePlan.Curve

variable {K : Type} [Field K] (p : K[X])

theorem algEquiv_mem_rootSet (σ : p.SplittingField ≃ₐ[K] p.SplittingField) {x : p.SplittingField}
    (hx : x ∈ p.rootSet p.SplittingField) : σ x ∈ p.rootSet p.SplittingField := by
  rw [mem_rootSet'] at hx ⊢
  refine ⟨hx.1, ?_⟩
  rw [show σ x = σ.toAlgHom x from rfl, aeval_algHom_apply, hx.2, map_zero]

/-- an automorphism permutes the roots -/
noncomputable def resPerm (σ : p.SplittingField ≃ₐ[K] p.SplittingField) : Equiv.Perm (p.rootSet p.SplittingField) where
  toFun x := ⟨σ x, algEquiv_mem_rootSet p σ x.2⟩
  invFun x := ⟨σ.symm x, algEquiv_mem_rootSet p σ.symm x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- the action on the roots, as a homomorphism -/
noncomputable def resHom : (p.SplittingField ≃ₐ[K] p.SplittingField) →* Equiv.Perm (p.rootSet p.SplittingField) where
  toFun := resPerm p
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem resHom_apply (σ : p.SplittingField ≃ₐ[K] p.SplittingField) (x : p.rootSet p.SplittingField) :
    ((resHom p σ x : p.rootSet p.SplittingField) : p.SplittingField) = σ x := rfl

/-- all permutations of the roots come from automorphisms ⇒ `FullGalois` -/
theorem fullGalois_of_range_eq_top (h : (resHom p).range = ⊤) : FullGalois p := by
  intro n u v hu hv hur hvr
  let u' : Fin n ↪ p.rootSet p.SplittingField := ⟨fun j => ⟨u j, hur j⟩, fun i j hij => hu (congrArg Subtype.val hij)⟩
  let v' : Fin n ↪ p.rootSet p.SplittingField := ⟨fun j => ⟨v j, hvr j⟩, fun i j hij => hv (congrArg Subtype.val hij)⟩
  obtain ⟨π, hπ⟩ := (MulAction.isMultiplyPretransitive_iff.mp
    (Equiv.Perm.isMultiplyPretransitive (p.rootSet p.SplittingField) n)) u' v'
  have hπr : π ∈ (resHom p).range := h ▸ Subgroup.mem_top π
  obtain ⟨σ, hσ⟩ := hπr
  refine ⟨σ, fun j => ?_⟩
  have := congrArg (fun w : Fin n ↪ p.rootSet p.SplittingField => (w j : p.SplittingField)) hπ
  have h1 : σ (u j) = ((resHom p σ (u' j) : p.rootSet p.SplittingField) : p.SplittingField) := rfl
  rw [h1, hσ]
  exact this

open Classical in
/-- **Jordan**: doubly transitive with a transposition ⇒ `FullGalois` -/
theorem fullGalois_of_two_transitive_of_swap
    (h2 : ∀ u v : Fin 2 ↪ p.rootSet p.SplittingField, ∃ σ : p.SplittingField ≃ₐ[K] p.SplittingField,
      ∀ j, σ (u j) = v j)
    (hswap : ∃ σ : p.SplittingField ≃ₐ[K] p.SplittingField, (resHom p σ).IsSwap) : FullGalois p := by
  apply fullGalois_of_range_eq_top
  obtain ⟨σ₀, hσ₀⟩ := hswap
  have hprim : MulAction.IsPreprimitive (resHom p).range (p.rootSet p.SplittingField) := by
    apply MulAction.isPreprimitive_of_is_two_pretransitive
    rw [MulAction.isMultiplyPretransitive_iff]
    intro u v
    obtain ⟨σ, hσ⟩ := h2 u v
    refine ⟨⟨resHom p σ, σ, rfl⟩, ?_⟩
    ext j
    exact hσ j
  exact Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim (resHom p σ₀) hσ₀ ⟨σ₀, rfl⟩

end CirclePlan.Curve

namespace CirclePlan.Curve

open IntermediateField

variable {K : Type} [Field K] (p : K[X])

/-- a root `x ≠ c` of `p` is a root of `p / (X − c)` over `K(c)` -/
theorem aeval_divByMonic_eq_zero {c x : p.SplittingField} (hc : c ∈ p.rootSet p.SplittingField)
    (hx : x ∈ p.rootSet p.SplittingField) (hxc : x ≠ c) :
    aeval x ((p.map (algebraMap K K⟮c⟯)) /ₘ (X - C (AdjoinSimple.gen K c))) = 0 := by
  have hc' := (mem_rootSet'.mp hc).2
  have hroot : IsRoot (p.map (algebraMap K K⟮c⟯)) (AdjoinSimple.gen K c) := by
    rw [IsRoot, eval_map, ← aeval_def]
    apply (algebraMap K⟮c⟯ p.SplittingField).injective
    rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hc']
  have hfac := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have h := congrArg (aeval x) hfac
  rw [map_mul, aeval_map_algebraMap, (mem_rootSet'.mp hx).2, map_sub, aeval_X, aeval_C,
    AdjoinSimple.algebraMap_gen] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxc)

/-- **double transitivity** from `p` irreducible and `p/(X − c)` irreducible over `K(c)` for each root `c` -/
theorem two_transitive_of_irreducible (hirr : Irreducible p)
    (hirr2 : ∀ c ∈ p.rootSet p.SplittingField,
      Irreducible ((p.map (algebraMap K K⟮c⟯)) /ₘ (X - C (AdjoinSimple.gen K c)))) :
    ∀ u v : Fin 2 ↪ p.rootSet p.SplittingField, ∃ σ : p.SplittingField ≃ₐ[K] p.SplittingField,
      ∀ j, σ (u j) = v j := by
  intro u v
  set a := (u 0 : p.SplittingField); set b := (u 1 : p.SplittingField)
  set c := (v 0 : p.SplittingField); set d := (v 1 : p.SplittingField)
  have hab : a ≠ b := fun h => by
    have := u.injective (Subtype.ext h); exact absurd this (by decide)
  have hcd : c ≠ d := fun h => by
    have := v.injective (Subtype.ext h); exact absurd this (by decide)
  have hmin : ∀ x ∈ p.rootSet p.SplittingField, minpoly K x = p * C p.leadingCoeff⁻¹ := fun x hx =>
    (minpoly.eq_of_irreducible hirr (mem_rootSet'.mp hx).2).symm
  obtain ⟨σ₁, hσ₁⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField (F := K)).mp
    ((hmin c (v 0).2).trans (hmin a (u 0).2).symm)
  change σ₁ a = c at hσ₁
  set b' := σ₁ b
  have hb' : b' ∈ p.rootSet p.SplittingField := algEquiv_mem_rootSet p σ₁ (u 1).2
  have hb'c : b' ≠ c := fun h => hab (σ₁.injective (hσ₁.trans h.symm))
  have : Normal K⟮c⟯ p.SplittingField := Normal.tower_top_of_normal K K⟮c⟯ p.SplittingField
  have hq := hirr2 c (v 0).2
  have hminc : ∀ x ∈ p.rootSet p.SplittingField, x ≠ c →
      minpoly K⟮c⟯ x = ((p.map (algebraMap K K⟮c⟯)) /ₘ (X - C (AdjoinSimple.gen K c))) *
        C ((p.map (algebraMap K K⟮c⟯)) /ₘ (X - C (AdjoinSimple.gen K c))).leadingCoeff⁻¹ :=
    fun x hx hxc => (minpoly.eq_of_irreducible hq (aeval_divByMonic_eq_zero p (v 0).2 hx hxc)).symm
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField (F := K⟮c⟯)).mp
    ((hminc d (v 1).2 hcd.symm).trans (hminc b' hb' hb'c).symm)
  change τ b' = d at hτ
  have hτc : τ c = c := by
    have := τ.commutes (AdjoinSimple.gen K c)
    rwa [AdjoinSimple.algebraMap_gen] at this
  refine ⟨σ₁.trans (τ.restrictScalars K), fun j => ?_⟩
  fin_cases j
  · show τ (σ₁ a) = c
    rw [hσ₁, hτc]
  · show τ (σ₁ b) = d
    exact hτ

open Classical in
/-- **`FullGalois` from the source's two steps**: irreducibility of `p` and of `p/(X − c)` over `K(c)`
(double transitivity) and one automorphism acting as a transposition of the roots -/
theorem fullGalois_of_irreducible_of_swap (hirr : Irreducible p)
    (hirr2 : ∀ c ∈ p.rootSet p.SplittingField,
      Irreducible ((p.map (algebraMap K K⟮c⟯)) /ₘ (X - C (AdjoinSimple.gen K c))))
    (hswap : ∃ σ : p.SplittingField ≃ₐ[K] p.SplittingField, (resHom p σ).IsSwap) : FullGalois p :=
  fullGalois_of_two_transitive_of_swap p (two_transitive_of_irreducible p hirr hirr2) hswap

end CirclePlan.Curve
