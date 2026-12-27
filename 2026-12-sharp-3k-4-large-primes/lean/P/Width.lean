import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Leaf (d): additivity of weight extrema under products

PROOF.md §4 (l.296–303, 330–335) and QUARTER.md l.174–181 use the width
`𝒲(P) = max (r + dβ·e) − min (r + dβ·b)` over the monomials `w^r x^β` of `P`, and need
`𝒲(PQ) = 𝒲(P) + 𝒲(Q)` ("additivity of weight extrema"). Both extrema are maxima of a real
linear weight on exponents (the minimum is minus the maximum for the negated weight), so the
whole statement reduces to: over an integral domain, for any real weight `w`, the maximal
weight on the support of `fg` is the sum of the maximal weights on the supports of `f`, `g`.
-/

open MvPolynomial Finsupp

variable {R σ : Type*} [CommRing R]

/-- maximal weight on the support of a nonzero polynomial -/
noncomputable def topWeight (w : σ → ℝ) (f : MvPolynomial σ R) (hf : f ≠ 0) : ℝ :=
  f.support.sup' (support_nonempty.2 hf) (fun d => weight w d)

lemma weight_le_topWeight (w : σ → ℝ) {f : MvPolynomial σ R} (hf : f ≠ 0) {d : σ →₀ ℕ}
    (hd : d ∈ f.support) : weight w d ≤ topWeight w f hf :=
  Finset.le_sup' (fun d => weight w d) hd

lemma exists_topWeight (w : σ → ℝ) {f : MvPolynomial σ R} (hf : f ≠ 0) :
    ∃ d ∈ f.support, weight w d = topWeight w f hf := by
  obtain ⟨d, hd, h⟩ := Finset.exists_mem_eq_sup' (support_nonempty.2 hf) (fun d => weight w d)
  exact ⟨d, hd, h.symm⟩

/-- coefficient of a product at a monomial of extremal weight only sees the top components -/
lemma coeff_mul_top [DecidableEq σ] (w : σ → ℝ) {f g : MvPolynomial σ R} (a b : ℝ)
    (hf : ∀ d ∈ f.support, weight w d ≤ a) (hg : ∀ d ∈ g.support, weight w d ≤ b)
    (n : σ →₀ ℕ) (hn : weight w n = a + b) :
    (f * g).coeff n =
      (weightedHomogeneousComponent w a f * weightedHomogeneousComponent w b g).coeff n := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  have hsum : weight w x.1 + weight w x.2 = a + b := by rw [← map_add, hx, hn]
  by_cases h1 : f.coeff x.1 = 0
  · simp [h1]
  by_cases h2 : g.coeff x.2 = 0
  · simp [h2]
  have ha := hf _ (MvPolynomial.mem_support_iff.2 h1)
  have hb := hg _ (MvPolynomial.mem_support_iff.2 h2)
  have e1 : weight w x.1 = a := by linarith
  have e2 : weight w x.2 = b := by linarith
  simp [e1, e2]

/-- **Leaf (d).** Additivity of the maximal weight. -/
theorem topWeight_mul [IsDomain R] (w : σ → ℝ) {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    topWeight w (f * g) (mul_ne_zero hf hg) = topWeight w f hf + topWeight w g hg := by
  classical
  set a := topWeight w f hf
  set b := topWeight w g hg
  have hfa : ∀ d ∈ f.support, weight w d ≤ a := fun d hd => weight_le_topWeight w hf hd
  have hgb : ∀ d ∈ g.support, weight w d ≤ b := fun d hd => weight_le_topWeight w hg hd
  apply le_antisymm
  · -- every monomial of the product has weight at most `a + b`
    apply Finset.sup'_le
    intro d hd
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul f g hd)
    rw [map_add]; exact add_le_add (hfa x hx) (hgb y hy)
  · -- the product of the top components is nonzero and homogeneous of weight `a + b`
    have hft : weightedHomogeneousComponent w a f ≠ 0 := by
      obtain ⟨d, hd, hda⟩ := exists_topWeight w hf
      intro h0
      have := congrArg (fun p : MvPolynomial σ R => p.coeff d) h0
      exact (MvPolynomial.mem_support_iff.1 hd)
        (by simpa [coeff_weightedHomogeneousComponent, hda, a] using this)
    have hgt : weightedHomogeneousComponent w b g ≠ 0 := by
      obtain ⟨d, hd, hdb⟩ := exists_topWeight w hg
      intro h0
      have := congrArg (fun p : MvPolynomial σ R => p.coeff d) h0
      exact (MvPolynomial.mem_support_iff.1 hd)
        (by simpa [coeff_weightedHomogeneousComponent, hdb, b] using this)
    obtain ⟨n, hn⟩ := ne_zero_iff.1 (mul_ne_zero hft hgt)
    have hhom : IsWeightedHomogeneous w
        (weightedHomogeneousComponent w a f * weightedHomogeneousComponent w b g) (a + b) :=
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) a f).mul
        (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) b g)
    have hwn : weight w n = a + b := hhom hn
    have hmem : n ∈ (f * g).support := by
      rw [MvPolynomial.mem_support_iff, coeff_mul_top w a b hfa hgb n hwn]; exact hn
    rw [← hwn]
    exact weight_le_topWeight w (mul_ne_zero hf hg) hmem

/-- Width additivity: with `max` weight `e` and `min` weight `b` (the min realised as minus the
max of `-b`), the width `max e − min b` is additive under products. -/
theorem width_mul [IsDomain R] (e b : σ → ℝ) {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    topWeight e (f * g) (mul_ne_zero hf hg) + topWeight (-b) (f * g) (mul_ne_zero hf hg) =
      (topWeight e f hf + topWeight (-b) f hf) + (topWeight e g hg + topWeight (-b) g hg) := by
  rw [topWeight_mul e hf hg, topWeight_mul (-b) hf hg]; ring
