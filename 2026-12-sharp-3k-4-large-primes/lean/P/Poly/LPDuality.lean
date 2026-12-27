import Mathlib

/-!
# M11: finite Farkas lemma and the first-order (normal cone) condition of linear programming

MISSING M11; BLUEPRINT B1.8 (trios.md l.55–61: "The normal cone description of linear programming
optima therefore gives, on each side, a nonnegative combination of tight triple incidence vectors equal
to the vector of weights"). mathlib has Farkas for *proper* (closed) cones
(`ProperCone.hyperplane_separation_point`) but not closedness of finitely generated cones.

* `CirclePlan.Poly.Cone.exists_linearIndependent_of_mem` — conic Carathéodory: a nonnegative
  combination is a nonnegative combination of a linearly independent subfamily;
* `CirclePlan.Poly.Cone.isClosed` — a finitely generated cone in a finite-dimensional real normed
  space is closed;
* `CirclePlan.Poly.Cone.farkas` — **finite Farkas lemma**;
* `CirclePlan.Poly.lp_first_order` — **first-order condition at a maximizer**: if `x` maximizes
  `c · y` on `{y | a_t · y ≤ b_t ∀ t}`, then `c = Σ λ_t a_t` with `λ ≥ 0` supported on the tight
  constraints. (This is what B1.8 uses; no duality theorem for optimal values is needed.)
-/

open scoped NNReal

namespace CirclePlan.Poly.Cone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- nonnegative combinations of the family `r` -/
def IsNonnegComb (r : ι → V) (x : V) : Prop :=
  ∃ lam : ι → ℝ, (∀ t, 0 ≤ lam t) ∧ x = ∑ t, lam t • r t

/-- **Conic Carathéodory.** -/
theorem exists_linearIndependent_of_mem (r : ι → V) (x : V) :
    ∀ (s : Finset ι) (lam : ι → ℝ), (∀ t, 0 ≤ lam t) → x = ∑ t ∈ s, lam t • r t →
      ∃ s' ⊆ s, LinearIndependent ℝ (fun t : s' => r t) ∧
        ∃ μ : ι → ℝ, (∀ t, 0 ≤ μ t) ∧ x = ∑ t ∈ s', μ t • r t := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro lam hlam hx
  by_cases hli : LinearIndependent ℝ (fun t : s => r t)
  · exact ⟨s, le_rfl, hli, lam, hlam, hx⟩
  obtain ⟨g, hg0, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  -- extend the dependence by zero
  set G : ι → ℝ := fun t => if h : t ∈ s then g ⟨t, h⟩ else 0 with hG
  have hGs : ∑ t ∈ s, G t • r t = 0 := by
    rw [← hg0, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [G, t.2]
  -- arrange a positive entry
  obtain ⟨G', hG's, t₁, ht₁s, ht₁⟩ : ∃ G' : ι → ℝ, ∑ t ∈ s, G' t • r t = 0 ∧
      ∃ t ∈ s, 0 < G' t := by
    have hiG : G i ≠ 0 := by simp [G, i.2, hi]
    rcases lt_or_gt_of_ne hiG with h | h
    · refine ⟨-G, by simp [neg_smul, Finset.sum_neg_distrib, hGs], i, i.2, by simpa using h⟩
    · exact ⟨G, hGs, i, i.2, h⟩
  set T := s.filter fun t => 0 < G' t
  have hT : T.Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨ht₁s, ht₁⟩⟩
  obtain ⟨t₀, ht₀T, ht₀min⟩ := T.exists_min_image (fun t => lam t / G' t) hT
  have ht₀s : t₀ ∈ s := (Finset.mem_filter.mp ht₀T).1
  have hG't₀ : 0 < G' t₀ := (Finset.mem_filter.mp ht₀T).2
  set θ := lam t₀ / G' t₀
  have hθ : 0 ≤ θ := div_nonneg (hlam t₀) hG't₀.le
  set lam2 : ι → ℝ := fun t => if t ∈ s then lam t - θ * G' t else lam t
  have hlam2 : ∀ t, 0 ≤ lam2 t := by
    intro t
    simp only [lam2]
    split_ifs with hts
    · by_cases ht : 0 < G' t
      · have := ht₀min t (Finset.mem_filter.mpr ⟨hts, ht⟩)
        rw [le_div_iff₀ ht] at this
        linarith
      · push Not at ht
        nlinarith [hlam t]
    · exact hlam t
  have hx' : x = ∑ t ∈ s, lam2 t • r t := by
    have h1 : ∑ t ∈ s, lam2 t • r t = ∑ t ∈ s, lam t • r t - θ • ∑ t ∈ s, G' t • r t := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [lam2, if_pos ht, sub_smul, smul_smul]
    rw [h1, hG's, smul_zero, sub_zero, hx]
  have hzero : lam2 t₀ = 0 := by
    simp only [lam2, if_pos ht₀s, θ]
    field_simp
    ring
  have hx'' : x = ∑ t ∈ s.erase t₀, lam2 t • r t := by
    rw [hx', ← Finset.add_sum_erase s _ ht₀s, hzero, zero_smul, zero_add]
  obtain ⟨s', hs', hli', μ, hμ, hxμ⟩ :=
    ih (s.erase t₀) (Finset.erase_ssubset ht₀s) lam2 hlam2 hx''
  exact ⟨s', hs'.trans (Finset.erase_subset _ _), hli', μ, hμ, hxμ⟩

/-- the set of nonnegative combinations of an independent subfamily -/
theorem isClosed_image_orthant (r : ι → V) (s : Finset ι)
    (hli : LinearIndependent ℝ (fun t : s => r t)) [FiniteDimensional ℝ V] :
    IsClosed ((fun μ : s → ℝ => ∑ t, μ t • r t) '' {μ | ∀ t, 0 ≤ μ t}) := by
  set L : (s → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ (fun t : s => r t)
  have hker : LinearMap.ker L = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hli)
  have hemb := LinearMap.isClosedEmbedding_of_injective hker
  have hcl : IsClosed {μ : s → ℝ | ∀ t, 0 ≤ μ t} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun t => isClosed_le continuous_const (continuous_apply t)
  have := hemb.isClosedMap _ hcl
  convert this using 2 with μ
  simp [L, Fintype.linearCombination_apply]

/-- A finitely generated cone in a finite-dimensional real normed space is closed. -/
theorem isClosed [FiniteDimensional ℝ V] (r : ι → V) : IsClosed {x | IsNonnegComb r x} := by
  classical
  have hset : {x | IsNonnegComb r x} = ⋃ s ∈ Finset.univ.powerset.filter
      (fun s : Finset ι => LinearIndependent ℝ (fun t : s => r t)),
      (fun μ : s → ℝ => ∑ t, μ t • r t) '' {μ | ∀ t, 0 ≤ μ t} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_image, exists_prop]
    constructor
    · rintro ⟨lam, hlam, hx⟩
      obtain ⟨s', -, hli, μ, hμ, hxμ⟩ :=
        exists_linearIndependent_of_mem r x Finset.univ lam hlam (by rw [hx])
      refine ⟨s', ⟨Finset.subset_univ _, hli⟩, fun t => μ t, fun t => hμ t, ?_⟩
      rw [hxμ, ← Finset.sum_coe_sort s']
    · rintro ⟨s, -, μ, hμ, rfl⟩
      refine ⟨fun t => if h : t ∈ s then μ ⟨t, h⟩ else 0, fun t => ?_, ?_⟩
      · dsimp only; split_ifs; exacts [hμ _, le_rfl]
      · rw [← Finset.sum_subset (Finset.subset_univ s) (fun t _ ht => by simp [ht]),
          ← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [t.2]
  rw [hset]
  exact isClosed_biUnion_finset fun s hs =>
    isClosed_image_orthant r s (Finset.mem_filter.mp hs).2

/-- **Finite Farkas lemma.** If `w` is not a nonnegative combination of the `r_t`, a linear functional
is nonnegative on every `r_t` and negative on `w`. -/
theorem farkas [FiniteDimensional ℝ V] (r : ι → V) {w : V} (hw : ¬ IsNonnegComb r w) :
    ∃ f : V →L[ℝ] ℝ, (∀ t, 0 ≤ f (r t)) ∧ f w < 0 := by
  classical
  set C : PointedCone ℝ V := Submodule.span ℝ≥0 (Set.range r)
  have hmem : ∀ x, x ∈ C ↔ IsNonnegComb r x := by
    intro x
    show x ∈ Submodule.span ℝ≥0 (Set.range r) ↔ _
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨fun t => c t, fun t => (c t).2, Finset.sum_congr rfl fun t _ => NNReal.smul_def _ _⟩
    · rintro ⟨lam, hlam, rfl⟩
      exact ⟨fun t => ⟨lam t, hlam t⟩, Finset.sum_congr rfl fun t _ => NNReal.smul_def _ _⟩
  have hC : IsClosed (C : Set V) := by
    have : (C : Set V) = {x | IsNonnegComb r x} := Set.ext hmem
    rw [this]; exact isClosed r
  set PC : ProperCone ℝ V := { toSubmodule := C, isClosed' := hC }
  have hwPC : w ∉ PC := fun h => hw ((hmem w).mp h)
  obtain ⟨f, hf, hfw⟩ := PC.hyperplane_separation_point hwPC
  refine ⟨f, fun t => hf _ ?_, hfw⟩
  show r t ∈ C
  exact Submodule.subset_span ⟨t, rfl⟩

end CirclePlan.Poly.Cone

namespace CirclePlan.Poly

open Matrix

/-- **First-order condition at a maximizer of a linear program** (the normal cone description used in
trios.md l.61): at a maximizer `x` of `c · y` over `{y | a_t · y ≤ b_t}`, the objective is a
nonnegative combination of the tight constraint vectors. -/
theorem lp_first_order {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (a : ι → Fin n → ℝ)
    (b : ι → ℝ) (c x : Fin n → ℝ) (hx : ∀ t, a t ⬝ᵥ x ≤ b t)
    (hmax : ∀ y, (∀ t, a t ⬝ᵥ y ≤ b t) → c ⬝ᵥ y ≤ c ⬝ᵥ x) :
    ∃ lam : ι → ℝ, (∀ t, 0 ≤ lam t) ∧ (∀ t, a t ⬝ᵥ x < b t → lam t = 0) ∧
      c = ∑ t, lam t • a t := by
  classical
  set r : ι → (Fin n → ℝ) := fun t => if a t ⬝ᵥ x = b t then a t else 0
  by_cases hc : Cone.IsNonnegComb r c
  · obtain ⟨μ, hμ, hcμ⟩ := hc
    refine ⟨fun t => if a t ⬝ᵥ x = b t then μ t else 0, fun t => ?_, fun t ht => ?_, ?_⟩
    · dsimp only; split_ifs; exacts [hμ t, le_rfl]
    · simp [ht.ne]
    · rw [hcμ]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [r]
      split_ifs <;> simp
  · exfalso
    obtain ⟨f, hf, hfc⟩ := Cone.farkas r hc
    -- the direction `d = -v` with `v_i = f (e_i)`
    set d : Fin n → ℝ := fun i => -f (fun j => if i = j then 1 else 0)
    have hfd : ∀ u : Fin n → ℝ, u ⬝ᵥ d = -f u := by
      intro u
      conv_rhs => rw [pi_eq_sum_univ u]
      simp [d, dotProduct, map_sum, Finset.sum_neg_distrib, mul_comm]
    have htight : ∀ t, a t ⬝ᵥ x = b t → a t ⬝ᵥ d ≤ 0 := by
      intro t ht
      have := hf t
      simp only [r, if_pos ht] at this
      rw [hfd]; linarith
    have hcd : 0 < c ⬝ᵥ d := by rw [hfd]; linarith
    -- small steps stay feasible
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ t, a t ⬝ᵥ (x + ε • d) ≤ b t := by
      rw [Filter.eventually_all]
      intro t
      by_cases ht : a t ⬝ᵥ x = b t
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        nlinarith [htight t ht, (Set.mem_Ioi.mp hε).le]
      · have hlt : a t ⬝ᵥ x < b t := lt_of_le_of_ne (hx t) ht
        have hcont : Filter.Tendsto (fun ε : ℝ => a t ⬝ᵥ (x + ε • d)) (nhds 0)
            (nhds (a t ⬝ᵥ x)) := by
          have : Continuous (fun ε : ℝ => a t ⬝ᵥ (x + ε • d)) := by
            simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
          simpa using this.tendsto 0
        exact nhdsWithin_le_nhds ((hcont.eventually (gt_mem_nhds hlt)).mono fun ε h => h.le)
    obtain ⟨ε, hεf, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
    have := hmax _ hεf
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
    nlinarith [hεpos]

end CirclePlan.Poly
