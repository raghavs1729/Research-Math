import P.Grid.ShiftGrid
import P.Linalg.Shift

/-!
# Grid/Claim3 — claim (3) from "no coordinate unit in `U²`" (B2.14 grid half + B2.15 assembly)

minimuminputs.md l.167–172: the shift and matroid argument gives `2 dim P − O(1) ≤ dim U² ≤ R`.
* `finrank_sq_shift_le` (linear algebra): if a subspace `U' ≤ U` of codimension `k` is taken into
  `U` by a diagonal map `D`, then `dim (U² + D U²) ≤ dim U² + k²`.
* `two_finrank_le_of_noUnit`: with the shift of `ShiftGrid.lean`, `dim P ≤ dim U + dim W`
  (`EvalSpace.lean`) and the linalg estimate `Circle.Shift.shift_bound_proof` (B2.13 + B2.14):
  `2 dim P ≤ R + (Σ_l #ends_l)² + 2(|X₀ l₀| − R)`, provided no coordinate unit lies in `U²`.
-/

open Finset Module

noncomputable section

namespace Circle.Grid

/-- the diagonal map, written as in `ShiftBoundStmt` -/
abbrev diagMap {S : Type*} [Fintype S] (d : S → ℂ) : (S → ℂ) →ₗ[ℂ] (S → ℂ) :=
  LinearMap.pi fun s => d s • LinearMap.proj s

theorem diagMap_apply {S : Type*} [Fintype S] (d : S → ℂ) (h : S → ℂ) : diagMap d h = d * h := by
  funext s; simp [diagMap]

theorem finrank_sqSpan_le {S : Type*} [Fintype S] (K : Submodule ℂ (S → ℂ)) :
    finrank ℂ (sqSpan K) ≤ finrank ℂ K ^ 2 := by
  set b := Module.finBasis ℂ K
  set k := finrank ℂ K
  have hle : sqSpan K ≤ Submodule.span ℂ (Set.range fun ij : Fin k × Fin k =>
      (b ij.1 : S → ℂ) * (b ij.2 : S → ℂ)) := by
    rw [sqSpan, Submodule.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    have ef : f = ∑ i, b.repr ⟨f, hf⟩ i • (b i : S → ℂ) := by
      have := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    have eg : g = ∑ j, b.repr ⟨g, hg⟩ j • (b j : S → ℂ) := by
      have := congrArg Subtype.val (b.sum_repr ⟨g, hg⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [ef, eg, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [smul_mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  calc finrank ℂ (sqSpan K) ≤ _ := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin k × Fin k) := finrank_range_le_card _
    _ = k ^ 2 := by simp [sq]

/-- **square shift bound** -/
theorem finrank_sq_shift_le {S : Type*} [Fintype S] (U U' : Submodule ℂ (S → ℂ)) (hU' : U' ≤ U)
    (d : S → ℂ) (hD : U'.map (diagMap d) ≤ U) :
    finrank ℂ ↥(sqSpan U ⊔ (sqSpan U).map (diagMap d)) ≤
      finrank ℂ (sqSpan U) + (finrank ℂ U - finrank ℂ U') ^ 2 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (U'.comap U.subtype)
  set K := C.map U.subtype
  have hKU : K ≤ U := by rintro _ ⟨z, -, rfl⟩; exact z.2
  have hfK : finrank ℂ K = finrank ℂ U - finrank ℂ U' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 : finrank ℂ (U'.comap U.subtype) = finrank ℂ U' :=
      (Submodule.comapSubtypeEquivOfLe hU').finrank_eq
    have h3 : finrank ℂ K = finrank ℂ C :=
      (Submodule.equivMapOfInjective _ U.injective_subtype C).finrank_eq.symm
    omega
  have hdec : ∀ f ∈ U, ∃ f₁ ∈ U', ∃ f₂ ∈ K, f = f₁ + f₂ := by
    intro f hf
    have : (⟨f, hf⟩ : U) ∈ U'.comap U.subtype ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 this
    refine ⟨y.1, hy, z.1, ⟨z, hz, rfl⟩, ?_⟩
    have := congrArg Subtype.val hyz
    simpa using this.symm
  have hmap : (sqSpan U).map (diagMap d) ≤ sqSpan U ⊔ (sqSpan K).map (diagMap d) := by
    rw [sqSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hdec f hf
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hdec g hg
    have hD1 : d * f₁ ∈ U := by
      have := hD (Submodule.mem_map_of_mem (f := diagMap d) hf₁); rwa [diagMap_apply] at this
    have hD2 : d * g₁ ∈ U := by
      have := hD (Submodule.mem_map_of_mem (f := diagMap d) hg₁); rwa [diagMap_apply] at this
    have e : diagMap d ((f₁ + f₂) * (g₁ + g₂)) =
        (d * f₁) * (g₁ + g₂) + f₂ * (d * g₁) + diagMap d (f₂ * g₂) := by
      simp only [diagMap_apply]; ring
    rw [SetLike.mem_coe, e]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, hD1, _, hg, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, hKU hf₂, _, hD2, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem
        (Submodule.subset_span ⟨_, hf₂, _, hg₂, rfl⟩))
  calc finrank ℂ ↥(sqSpan U ⊔ (sqSpan U).map (diagMap d))
      ≤ finrank ℂ ↥(sqSpan U ⊔ (sqSpan K).map (diagMap d)) :=
        Submodule.finrank_mono (sup_le le_sup_left hmap)
    _ ≤ finrank ℂ (sqSpan U) + finrank ℂ ↥((sqSpan K).map (diagMap d)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ finrank ℂ (sqSpan U) + finrank ℂ (sqSpan K) := by
        have := Submodule.finrank_map_le (diagMap d) (sqSpan K); omega
    _ ≤ _ := by have := finrank_sqSpan_le K; rw [hfK] at this; omega

/-- the image of a subspace loses at most its codimension -/
theorem finrank_range_le_map {M N : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] (φ : M →ₗ[ℂ] N) (p : Submodule ℂ M) :
    finrank ℂ (LinearMap.range φ) ≤ finrank ℂ (p.map φ) + (finrank ℂ M - finrank ℂ p) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl p
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have : LinearMap.range φ = p.map φ ⊔ C.map φ := by
    rw [← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top]
  rw [this]
  have := Submodule.finrank_add_le_finrank_add_finrank (p.map φ) (C.map φ)
  have := Submodule.finrank_map_le φ C
  omega

variable (Q : ℕ) [NeZero Q] (R : ℕ)

theorem card_Srun_le : Fintype.card (Srun Q R) ≤ R := by
  have : Fintype.card (Srun Q R) ≤ Fintype.card (Fin R) :=
    Fintype.card_le_of_injective (fun s : Srun Q R => (⟨s.1.val - 1, by
      have := s.2; simp only [Srun, Set.mem_setOf_eq] at this; omega⟩ : Fin R)) (by
      intro s t h
      have h1 := s.2; have h2 := t.2
      simp only [Srun, Set.mem_setOf_eq] at h1 h2
      have := congrArg Fin.val h
      simp only at this
      exact Subtype.ext (ZMod.val_injective Q (by omega)))
  simpa using this

variable (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ)

/-- **claim (3) from the no-unit property** -/
theorem two_finrank_le_of_noUnit (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hbig : ∀ l, R < (X0 l).card) (hRQ : R < Q) (l₀ : Fin 3)
    (hx0 : ∀ s ∈ Omega Q R, x l₀ s ≠ 0)
    (hunit : ∀ s : Srun Q R, Pi.single s (1 : ℂ) ∉ evalSquare Q R X0 x l₀) :
    2 * finrank ℂ (multipliers Q R X0 x) ≤
      R + (∑ l, (ends Q (X0 l)).card) ^ 2 + 2 * ((X0 l₀).card - R) := by
  classical
  have hR := small_of_big Q R X0 hav hbig
  set U := evalSpace Q R X0 x l₀
  set φ := evalL Q R X0 x hR l₀
  set Psh := shiftable Q R X0 x hR
  set U' := Psh.map φ
  set d : Srun Q R → ℂ := fun s => chi Q 1 s.1
  have hφU : LinearMap.range φ = U := range_evalL Q R X0 x hR l₀
  have hU' : U' ≤ U := by rw [← hφU]; exact LinearMap.map_le_range
  have hD : U'.map (diagMap d) ≤ U := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨hmem, hext⟩ := shift_mem Q R X0 x hR ⟨f, hf⟩
    rw [← hφU]
    refine ⟨⟨_, hmem⟩, ?_⟩
    funext s
    simp only [φ, evalL, evalExt, LinearMap.coe_mk, AddHom.coe_mk, hext l₀, diagMap_apply,
      Pi.mul_apply, d]
  have hd : Function.Injective d := by
    intro s t h
    have hs := s.2; have ht := t.2
    simp only [Srun, Set.mem_setOf_eq] at hs ht
    have hQ1 : 1 < Q := by omega
    have : Fact (1 < Q) := ⟨hQ1⟩
    simp only [d, chi, ZMod.val_one, mul_one] at h
    exact Subtype.ext (ell_inj Q h)
  have hshift : 2 * finrank ℂ U ≤ finrank ℂ (sqSpan U) +
      (finrank ℂ ↥(sqSpan U ⊔ (sqSpan U).map (diagMap d)) - finrank ℂ (sqSpan U)) :=
    Circle.Shift.shift_bound_proof U d hd hunit
  have hsq : finrank ℂ ↥(sqSpan U ⊔ (sqSpan U).map (diagMap d)) ≤
      finrank ℂ (sqSpan U) + (finrank ℂ U - finrank ℂ U') ^ 2 := finrank_sq_shift_le U U' hU' d hD
  have hcod : finrank ℂ U - finrank ℂ U' ≤ ∑ l, (ends Q (X0 l)).card := by
    have h1 : finrank ℂ (LinearMap.range φ) ≤ finrank ℂ U' +
        (finrank ℂ (multipliers Q R X0 x) - finrank ℂ Psh) := finrank_range_le_map φ Psh
    have h2 : finrank ℂ (multipliers Q R X0 x) ≤ finrank ℂ Psh + ∑ l, (ends Q (X0 l)).card :=
      finrank_shiftable Q R X0 x hR
    rw [hφU] at h1
    omega
  have hU2 : finrank ℂ (sqSpan U) ≤ R := by
    have := Submodule.finrank_le (sqSpan U)
    rw [Module.finrank_fintype_fun_eq_card] at this
    have := card_Srun_le Q R
    omega
  have hPU : finrank ℂ (multipliers Q R X0 x) ≤ finrank ℂ U + finrank ℂ (Wspace Q (X0 l₀) R) :=
    finrank_multipliers_le Q R X0 x hR l₀ hx0
  have hW := finrank_Wspace_le Q R hRQ (X0 l₀) (hbig l₀).le
  have hk : (finrank ℂ U - finrank ℂ U') ^ 2 ≤ (∑ l, (ends Q (X0 l)).card) ^ 2 :=
    Nat.pow_le_pow_left hcod 2
  have : finrank ℂ (sqSpan U) ≤ finrank ℂ ↥(sqSpan U ⊔ (sqSpan U).map (diagMap d)) :=
    Submodule.finrank_mono le_sup_left
  omega

end Circle.Grid
