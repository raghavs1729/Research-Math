import P.Bridge.Finite.TC1

/-!
# Small sets carry additive functions (dimension count)

`small_height`: if `U ⊆ [0, K)` has `n` points and the `n(n+1)/2` unordered pairs of `U` have at least
`n(n+1)/2 − n + 2` distinct sums modulo `K`, then some nonconstant `f` on `U` has `f(x) + f(y)` depending
only on `x + y (mod K)`: the coincidences of sums are at most `n − 2` linear equations on `ℚ^U`, so their
solutions are not all constant. Used for `n = 2, 3` with `|2U| = 2n − 1` (w4.tex `lem:thperiodic`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Nonconstant additive functions on small sets. -/
theorem small_height {U : Finset ℤ} {K : ℤ} (hK : 0 < K) (hUb : ∀ x ∈ U, 0 ≤ x ∧ x < K)
    (hM : ((U ×ˢ U).filter (fun p : ℤ × ℤ => p.1 ≤ p.2)).card + 2 ≤
      (resid (U + U) K).card + U.card) :
    ResHeight K U U := by
  classical
  set M := (U ×ˢ U).filter (fun p : ℤ × ℤ => p.1 ≤ p.2) with hMdef
  set s : ℤ × ℤ → ℤ := fun p => (p.1 + p.2) % K with hs
  have himg : M.image s = resid (U + U) K := by
    ext c; simp only [mem_image, mem_resid, mem_add, hMdef, mem_filter, mem_product]
    constructor
    · rintro ⟨p, ⟨⟨h1, h2⟩, -⟩, rfl⟩; exact ⟨p.1 + p.2, ⟨p.1, h1, p.2, h2, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      rcases le_total x y with hxy | hxy
      · exact ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
      · exact ⟨(y, x), ⟨⟨hy, hx⟩, hxy⟩, by simp only [hs]; rw [add_comm]⟩
  -- representatives of the fibres
  set rep : ℤ → ℤ × ℤ := fun c =>
    if h : (M.filter (fun p => s p = c)).Nonempty then h.choose else (0, 0) with hrep
  have hrep_mem : ∀ c ∈ M.image s, rep c ∈ M ∧ s (rep c) = c := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
    have hne : (M.filter (fun q => s q = s p)).Nonempty := ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩
    simp only [hrep, dif_pos hne]
    exact mem_filter.1 hne.choose_spec
  set E := M \ ((M.image s).image rep) with hE
  have hEc : (E.card : ℤ) + (resid (U + U) K).card = M.card := by
    have hsub : (M.image s).image rep ⊆ M := by
      intro p hp; obtain ⟨c, hc, rfl⟩ := mem_image.1 hp; exact (hrep_mem c hc).1
    have hinj : Set.InjOn rep (M.image s : Set ℤ) := by
      intro c hc c' hc' e
      rw [← (hrep_mem c hc).2, ← (hrep_mem c' hc').2, e]
    have h3 := card_sdiff_add_card_eq_card hsub
    rw [card_image_of_injOn hinj] at h3
    have h4 : (M.image s).card = (resid (U + U) K).card := by rw [himg]
    have h5 : E.card + (resid (U + U) K).card = M.card := by rw [← h4]; exact h3
    exact_mod_cast h5
  -- the linear map of the equations
  let Φ : (↥U → ℚ) →ₗ[ℚ] (↥E → ℚ) :=
    { toFun := fun f e =>
        (if h1 : e.1.1 ∈ U then f ⟨e.1.1, h1⟩ else 0) + (if h2 : e.1.2 ∈ U then f ⟨e.1.2, h2⟩ else 0) -
        (if h3 : (rep (s e.1)).1 ∈ U then f ⟨(rep (s e.1)).1, h3⟩ else 0) -
        (if h4 : (rep (s e.1)).2 ∈ U then f ⟨(rep (s e.1)).2, h4⟩ else 0)
      map_add' := by intro f g; ext e; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := by intro c f; ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                      split_ifs <;> ring }
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange : Module.finrank ℚ (LinearMap.range Φ) ≤ E.card := by
    have := Submodule.finrank_le (R := ℚ) (M := ↥E → ℚ) (LinearMap.range Φ)
    simpa using this
  have hdom : Module.finrank ℚ (↥U → ℚ) = U.card := by simp
  -- the kernel is not inside the constants
  set one : ↥U → ℚ := fun _ => 1
  have hker : ¬ LinearMap.ker Φ ≤ Submodule.span ℚ {one} := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank ℚ (Submodule.span ℚ ({one} : Set (↥U → ℚ))) ≤ 1 := by
      have := finrank_span_le_card (R := ℚ) ({one} : Set (↥U → ℚ))
      simpa using this
    rw [hdom] at hrk
    have hEc' : E.card + (resid (U + U) K).card = M.card := by exact_mod_cast hEc
    omega
  obtain ⟨f, hfk, hf1⟩ := Set.not_subset.1 hker
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hfk
  have hnc : ∃ u1 u2 : ↥U, f u1 ≠ f u2 := by
    by_contra hno
    push Not at hno
    apply hf1
    have hU0 : U.Nonempty := by
      by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
      rw [h0] at hM; simp [resid] at hM
    obtain ⟨x0, hx0⟩ := hU0
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨f ⟨x0, hx0⟩, ?_⟩
    ext u
    simp only [one, Pi.smul_apply, smul_eq_mul, mul_one]
    exact hno _ _
  -- the height
  set F : ℤ → ℚ := fun z => if h : z ∈ U then f ⟨z, h⟩ else 0 with hF
  have hpair : ∀ p ∈ M, F p.1 + F p.2 = F (rep (s p)).1 + F (rep (s p)).2 := by
    intro p hp
    by_cases hpE : p ∈ E
    · have := congrFun hfk ⟨p, hpE⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      simp only [hF]; linarith
    · have : p ∈ (M.image s).image rep := by
        by_contra h'; exact hpE (mem_sdiff.2 ⟨hp, h'⟩)
      obtain ⟨c, hc, hpc⟩ := mem_image.1 this
      have hsp : s p = c := by rw [← hpc]; exact (hrep_mem c hc).2
      rw [hsp, hpc]
  have hsum : ∀ x ∈ U, ∀ y ∈ U, F x + F y = F (rep ((x + y) % K)).1 + F (rep ((x + y) % K)).2 := by
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · exact hpair (x, y) (mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy⟩)
    · have := hpair (y, x) (mem_filter.2 ⟨mem_product.2 ⟨hy, hx⟩, hxy⟩)
      simp only [hs] at this; rw [add_comm y x] at this; linarith
  refine ⟨F, F, fun x hx x' hx' y hy y' hy' e => ?_, ?_⟩
  · rw [hsum x hx y hy, hsum x' hx' y' hy', e]
  · obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩, hne⟩ := hnc
    refine Or.inl ⟨x, hx, x', hx', ?_⟩
    simp only [hF, dif_pos hx, dif_pos hx']
    exact hne

end BridgePlan.Finite
