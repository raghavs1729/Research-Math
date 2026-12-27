import P.S3.GraphPtContA

/-!
# S3/GraphPtSeedSelA — general tools for `SeedSelAt`

* `eqOn_zero_or_of_mul`, `exists_eqOn_zero_of_prod`: on an open convex set, a product of differentiable functions
  that vanishes identically has a factor that vanishes identically.
* `exists_clear`: clearing the denominators of a polynomial over the fraction field.
* `prod_classes`: a product over the classes of a partition given by a class map.
-/

open Filter Topology

noncomputable section

namespace S3.GPt

theorem eqOn_zero_or_of_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E} (hS : IsOpen S)
    (hc : Convex ℝ S) {f g : E → ℂ} (hf : DifferentiableOn ℂ f S) (hg : DifferentiableOn ℂ g S)
    (h : ∀ x ∈ S, f x * g x = 0) : (∀ x ∈ S, f x = 0) ∨ ∀ x ∈ S, g x = 0 := by
  by_cases hall : ∀ x ∈ S, f x = 0
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨x₀, hx₀, hne⟩ := hall
    refine eqOn_zero_of_convex hS hc hg hx₀ ?_
    have h1 : ∀ᶠ x in 𝓝 x₀, f x ≠ 0 :=
      (hf.continuousOn.continuousAt (hS.mem_nhds hx₀)).eventually_ne hne
    filter_upwards [h1, hS.eventually_mem hx₀] with x hx hxS
    exact (mul_eq_zero.1 (h x hxS)).resolve_left hx

theorem differentiableOn_fprod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) S) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem exists_eqOn_zero_of_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    (hS : IsOpen S) (hc : Convex ℝ S) (hne : S.Nonempty) {ι : Type*} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) S) (h : ∀ x ∈ S, ∏ i ∈ s, f i x = 0) :
    ∃ i ∈ s, ∀ x ∈ S, f i x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    have := h x hx
    simp at this
  | insert a s ha ih =>
    have hd : DifferentiableOn ℂ (fun x => ∏ i ∈ s, f i x) S :=
      differentiableOn_fprod s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rcases eqOn_zero_or_of_mul hS hc (hf a (Finset.mem_insert_self a s)) hd
      (fun x hx => by have := h x hx; rwa [Finset.prod_insert ha] at this) with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hz⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) h1
      exact ⟨i, Finset.mem_insert_of_mem hi, hz⟩

/-- clearing the denominators of a polynomial over the fraction field -/
theorem exists_clear {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (Q : Polynomial K) :
    ∃ (D : R) (N : Polynomial R), D ≠ 0 ∧ N.map (algebraMap R K) = Polynomial.C (algebraMap R K D) * Q := by
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) Q
  refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors R) Q, nonZeroDivisors.ne_zero hbM, ?_⟩
  rw [hb, Algebra.smul_def, Polynomial.algebraMap_apply]

/-- a product over the classes of a class map -/
theorem prod_classes {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] (g : ι → Finset ι)
    (hrefl : ∀ s, s ∈ g s) (heq : ∀ s u, u ∈ g s → g u = g s) (F : ι → M) :
    ∏ O ∈ Finset.univ.image g, ∏ u ∈ O, F u = ∏ u, F u := by
  refine Finset.prod_image' (f := fun O => ∏ u ∈ O, F u) F fun i _ => ?_
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hj => heq i j hj, fun hj => hj ▸ hrefl j⟩

end S3.GPt
