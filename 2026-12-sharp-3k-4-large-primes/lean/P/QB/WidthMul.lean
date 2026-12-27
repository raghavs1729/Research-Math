import P.Circle.S4Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# QB/WidthMul — spanning intervals add in products (quarter/reduced.md l.13–14)

For an additive real weight `ω = Finsupp.weight w` on exponents and nonzero `f, g` over a domain, the
largest weight in the support of `f g` is the sum of the largest weights of `f` and `g` (the top
weighted-homogeneous parts multiply to a nonzero polynomial with no cancellation). Applied to the end
weights and to the negated start weights this gives `width_mul'`: `𝒲(fg) = 𝒲(f) + 𝒲(g)`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- the top weight of a product is the sum of the top weights -/
theorem sup'_weight_mul (w : σ → ℝ) (f g : MvPolynomial σ R) (hf : f.support.Nonempty)
    (hg : g.support.Nonempty) (hfg : (f * g).support.Nonempty) :
    (f * g).support.sup' hfg (Finsupp.weight w) =
      f.support.sup' hf (Finsupp.weight w) + g.support.sup' hg (Finsupp.weight w) := by
  classical
  set s := f.support.sup' hf (Finsupp.weight w)
  set t := g.support.sup' hg (Finsupp.weight w)
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun c hc => ?_
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (support_mul f g hc)
    rw [map_add]
    exact add_le_add (Finset.le_sup' _ hc₁) (Finset.le_sup' _ hc₂)
  · set F₁ := weightedHomogeneousComponent w s f
    set G₁ := weightedHomogeneousComponent w t g
    have hne : ∀ (h : MvPolynomial σ R) (hh : h.support.Nonempty),
        weightedHomogeneousComponent w (h.support.sup' hh (Finsupp.weight w)) h ≠ 0 := by
      intro h hh
      obtain ⟨c, hc, hcw⟩ := Finset.exists_mem_eq_sup' hh (Finsupp.weight w)
      intro h0
      have := congrArg (fun p => p.coeff c) h0
      rw [coeff_weightedHomogeneousComponent, if_pos hcw.symm] at this
      simp only [MvPolynomial.coeff_zero] at this
      exact (mem_support_iff.1 hc) this
    have hFG : F₁ * G₁ ≠ 0 := mul_ne_zero (hne f hf) (hne g hg)
    obtain ⟨m, hm⟩ : (F₁ * G₁).support.Nonempty :=
      Finset.ne_empty_iff_nonempty.1 fun h => hFG (MvPolynomial.support_eq_empty.1 h)
    have hmF : (F₁ * G₁).coeff m ≠ 0 := mem_support_iff.1 hm
    have hhom := (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) s f).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) t g)
    have hwm : Finsupp.weight w m = s + t := hhom hmF
    -- no cancellation at weight `s + t`
    have hco : (f * g).coeff m = (F₁ * G₁).coeff m := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
      by_cases h1 : f.coeff x.1 = 0
      · simp [h1]
      by_cases h2 : g.coeff x.2 = 0
      · simp [h2]
      have hx1 : Finsupp.weight w x.1 ≤ s := Finset.le_sup' _ (mem_support_iff.2 h1)
      have hx2 : Finsupp.weight w x.2 ≤ t := Finset.le_sup' _ (mem_support_iff.2 h2)
      have hsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = s + t := by
        rw [← map_add, hx, hwm]
      rw [if_pos (by linarith), if_pos (by linarith)]
    have hmem : m ∈ (f * g).support := mem_support_iff.2 (hco ▸ hmF)
    rw [← hwm]
    exact Finset.le_sup' _ hmem

variable {m₁ m₂ m₃ : ℕ}

/-- the weight vector of `monoWeight p d` -/
def wvec (p : Idx m₁ m₂ m₃ → ℝ) (d : ℕ) : ZX m₁ m₂ m₃ → ℝ := fun o => Option.elim o 1 fun a => d * p a

lemma monoWeight_eq (p : Idx m₁ m₂ m₃ → ℝ) (d : ℕ) (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    monoWeight p d c = Finsupp.weight (wvec p d) c := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fintype.sum_option]
  simp only [monoWeight, wvec, Option.elim, nsmul_eq_mul, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

lemma neg_monoWeight_eq (p : Idx m₁ m₂ m₃ → ℝ) (d : ℕ) (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    -monoWeight p d c = Finsupp.weight (-wvec p d) c := by
  rw [monoWeight_eq, Finsupp.weight_apply, Finsupp.weight_apply, ← Finsupp.sum_neg]
  refine Finsupp.sum_congr fun i _ => ?_
  simp

lemma inf'_eq_neg_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (φ : ι → ℝ) :
    s.inf' hs φ = -s.sup' hs (fun i => -φ i) := by
  apply le_antisymm
  · obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' hs (fun i => -φ i)
    rw [h, neg_neg]
    exact Finset.inf'_le _ hi
  · refine Finset.le_inf' _ _ fun i hi => ?_
    have := Finset.le_sup' (fun i => -φ i) hi
    linarith

/-- **spanning intervals add in products**: `𝒲(f g) = 𝒲(f) + 𝒲(g)` for nonzero `f, g` -/
theorem width_mul' (T : Trio m₁ m₂ m₃) (d : ℕ) (f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : f ≠ 0)
    (hg : g ≠ 0) : width T d (f * g) = width T d f + width T d g := by
  have ne : ∀ h : MvPolynomial (ZX m₁ m₂ m₃) ℂ, h ≠ 0 → h.support.Nonempty := fun h hh =>
    Finset.ne_empty_iff_nonempty.1 fun h' => hh (MvPolynomial.support_eq_empty.1 h')
  have hf' := ne f hf
  have hg' := ne g hg
  have hfg' := ne (f * g) (mul_ne_zero hf hg)
  have key : ∀ (h : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hh : h.support.Nonempty),
      width T d h = h.support.sup' hh (Finsupp.weight (wvec T.endOf d)) +
        h.support.sup' hh (Finsupp.weight (-wvec T.startOf d)) := by
    intro h hh
    simp only [width, dif_pos hh, inf'_eq_neg_sup', sub_neg_eq_add]
    congr 1
    · exact congrArg _ (funext fun c => monoWeight_eq _ _ c)
    · exact congrArg _ (funext fun c => neg_monoWeight_eq _ _ c)
  rw [key _ hfg', key _ hf', key _ hg', sup'_weight_mul _ f g hf' hg' hfg',
    sup'_weight_mul _ f g hf' hg' hfg']
  ring

end Circle.QB
