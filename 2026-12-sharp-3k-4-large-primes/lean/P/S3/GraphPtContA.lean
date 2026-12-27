import Mathlib

/-!
# S3/GraphPtContA — general tools for the continuation (block C)

* `eqOn_zero_of_convex`: the identity theorem on an open convex subset of a complex normed space, for functions
  that are (Fréchet) differentiable there; proved along complex lines with the one-variable theorem (mathlib has
  no analyticity of holomorphic functions of several variables).
* `subset_of_spread`: a property that spreads over small neighbourhoods and holds on an open set meeting a
  preconnected set holds on the whole set.
* `isPreconnected_punctured`: the punctured disc is preconnected.
* `homEval`, `homEval_eq`: `∑_k c_k a^k b^{n-k} = b^n P(a/b)`.
* `differentiableAt_mvEval`: polynomials in differentiable functions.
-/

open Filter Topology

noncomputable section

namespace S3.GPt

/-- identity theorem on an open convex set, for differentiable functions -/
theorem eqOn_zero_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E} (hS : IsOpen S)
    (hc : Convex ℝ S) {F : E → ℂ} (hF : DifferentiableOn ℂ F S) {y : E} (hy : y ∈ S)
    (h0 : ∀ᶠ x in 𝓝 y, F x = 0) : ∀ z ∈ S, F z = 0 := by
  intro z hz
  set l : ℂ → E := fun s => y + s • (z - y) with hl
  have hlc : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have hld : Differentiable ℂ l := (differentiable_const _).add (differentiable_id.smul_const _)
  set U : Set ℂ := l ⁻¹' S
  have hUo : IsOpen U := hS.preimage hlc
  have hUc : Convex ℝ U := by
    intro a ha b hb p q hp hq hpq
    have h := hc ha hb hp hq hpq
    have e : l (p • a + q • b) = p • l a + q • l b := by
      simp only [hl, smul_add, add_smul]
      have h1 : (p • a) • (z - y) = p • (a • (z - y)) := smul_assoc _ _ _
      have h2 : (q • b) • (z - y) = q • (b • (z - y)) := smul_assoc _ _ _
      have h3 : y = p • y + q • y := by rw [← add_smul, hpq, one_smul]
      rw [h1, h2]
      nth_rewrite 1 [h3]
      abel
    show l (p • a + q • b) ∈ S
    rw [e]; exact h
  have h0U : (0 : ℂ) ∈ U := by show l 0 ∈ S; simp [hl, hy]
  have h1U : (1 : ℂ) ∈ U := by show l 1 ∈ S; simp [hl, hz]
  have hG : DifferentiableOn ℂ (F ∘ l) U := hF.comp hld.differentiableOn fun s hs => hs
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), (F ∘ l) s = 0 := by
    have h : Tendsto l (𝓝 0) (𝓝 y) := by
      have := hlc.continuousAt (x := (0 : ℂ))
      simpa [ContinuousAt, hl] using this
    exact h.eventually h0
  have := (hG.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc.isPreconnected h0U hev h1U
  simpa [hl] using this

/-- a property that spreads over neighbourhoods and holds on an open set meeting `Ω` holds on `Ω` -/
theorem subset_of_spread {B : Type*} [TopologicalSpace B] {Ω A : Set B} (hΩ : IsPreconnected Ω)
    (hH : ∀ x ∈ Ω, ∃ V ∈ 𝓝 x, (V ∩ interior A).Nonempty → V ⊆ A)
    (hne : (Ω ∩ interior A).Nonempty) : Ω ⊆ A := by
  have key : ∀ x ∈ Ω, x ∈ closure (interior A) → x ∈ interior A := by
    intro x hx hcl
    obtain ⟨V, hV, hVA⟩ := hH x hx
    exact mem_interior_iff_mem_nhds.2 (mem_of_superset hV (hVA (mem_closure_iff_nhds.1 hcl V hV)))
  by_contra hcon
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.1 hcon
  have hsub : Ω ⊆ interior A ∪ (closure (interior A))ᶜ := fun x hx => by
    by_cases h : x ∈ closure (interior A)
    · exact Or.inl (key x hx h)
    · exact Or.inr h
  obtain ⟨u, -, hu1, hu2⟩ := hΩ _ _ isOpen_interior isClosed_closure.isOpen_compl hsub hne
    ⟨x, hx, fun hc => hxA (interior_subset (key x hx hc))⟩
  exact hu2 (subset_closure hu1)

/-- the punctured disc is preconnected -/
theorem isPreconnected_punctured (ε : ℝ) : IsPreconnected {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < ε} := by
  have h : {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < ε} =
      (fun x : ℝ × ℝ => (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)) '' (Set.Ioo 0 ε ×ˢ Set.univ) := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖t‖, Complex.arg t), ⟨⟨h1, h2⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I t⟩
    · rintro ⟨⟨r, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]
      simp only [Set.mem_setOf_eq, this]
      exact ⟨h1, h2⟩
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

/-- the homogenised value `∑_k c_k a^k b^{n-k}` -/
def homEval (P : Polynomial ℂ) (n : ℕ) (a b : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), P.coeff k * a ^ k * b ^ (n - k)

theorem homEval_eq {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree ≤ n) (a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    homEval P n a b = b ^ n * P.eval (a / b) := by
  rw [homEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e : b ^ n = b ^ k * b ^ (n - k) := by rw [← pow_add]; congr 1; omega
  rw [e, div_pow]
  field_simp

/-- polynomials in differentiable functions are differentiable -/
theorem differentiableAt_mvEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type*}
    (P : MvPolynomial σ ℂ) {f : E → σ → ℂ} {x : E} (hf : ∀ o, DifferentiableAt ℂ (fun x => f x o) x) :
    DifferentiableAt ℂ (fun x => MvPolynomial.eval (f x) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact differentiableAt_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p o hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf o)

end S3.GPt
