import Mathlib

/-!
# QD/Count — the zero count behind the norm estimates (`lem:w3-norm`, last two steps)

* `natDegree_le_of_dvd_pow` — if `f ∈ ℂ[T]`, `f ≠ 0`, divides `g^b` for a rational function `g`, with a cofactor `h`
  regular at the roots of `f`, then `deg f ≤ b · (number of zeros of g in ℂ) ≤ b · ratDeg g`, where `ratDeg g`
  (`= max(deg num, deg denom)`) is the number of poles of `g` on `ℙ¹` counted with multiplicity.
* `le_of_forall_eps` — the limits `Q → ∞`, then `ε → 0`: `Q w ≤ (ba + bdε) Q + C` for arbitrarily large `Q`, for
  every small `ε`, gives `w ≤ ba`.
-/

open Polynomial

noncomputable section

namespace Circle.QD

/-- the degree of a rational function as a map `ℙ¹ → ℙ¹` (its number of poles on `ℙ¹`, with multiplicity) -/
def ratDeg (g : RatFunc ℂ) : ℕ := max g.num.natDegree g.denom.natDegree

theorem natDegree_num_le_ratDeg (g : RatFunc ℂ) : g.num.natDegree ≤ ratDeg g := le_max_left _ _

/-- **zeros of `f` are zeros of `g^b`**: `f ∣ g^b` with a cofactor regular at the roots of `f` gives
`deg f ≤ b · deg (num g)` -/
theorem natDegree_le_of_dvd_pow {f : ℂ[X]} (hf : f ≠ 0) {g h : RatFunc ℂ} (hg : g ≠ 0) (b : ℕ)
    (hfgh : g ^ b = algebraMap ℂ[X] (RatFunc ℂ) f * h)
    (hreg : ∀ ξ, f.IsRoot ξ → h.denom.eval ξ ≠ 0) : f.natDegree ≤ b * g.num.natDegree := by
  classical
  set A := g.num
  set B := g.denom
  set C := h.num
  set D := h.denom
  have hA : A ≠ 0 := RatFunc.num_ne_zero hg
  have hB : B ≠ 0 := g.denom_ne_zero
  have hD : D ≠ 0 := h.denom_ne_zero
  have hh : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfgh
    exact pow_ne_zero b hg hfgh
  have hC : C ≠ 0 := RatFunc.num_ne_zero hh
  -- `A^b D = f C B^b`
  have key : A ^ b * D = f * C * B ^ b := by
    apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    have hB' : algebraMap ℂ[X] (RatFunc ℂ) B ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 hB
    have hD' : algebraMap ℂ[X] (RatFunc ℂ) D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 hD
    have eg : algebraMap ℂ[X] (RatFunc ℂ) A = g * algebraMap ℂ[X] (RatFunc ℂ) B :=
      ((eq_div_iff hB').1 (RatFunc.num_div_denom g).symm).symm
    have eh : algebraMap ℂ[X] (RatFunc ℂ) C = h * algebraMap ℂ[X] (RatFunc ℂ) D :=
      ((eq_div_iff hD').1 (RatFunc.num_div_denom h).symm).symm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, eg, eh, mul_pow, hfgh]
    ring
  have hroots : f.roots ≤ b • A.roots := by
    rw [Multiset.le_iff_count]
    intro ξ
    have e : (A ^ b * D).roots.count ξ = (f * C * B ^ b).roots.count ξ := by rw [key]
    rw [roots_mul (mul_ne_zero (pow_ne_zero _ hA) hD), roots_mul (mul_ne_zero (mul_ne_zero hf hC)
      (pow_ne_zero _ hB)), roots_mul (mul_ne_zero hf hC), roots_pow, roots_pow] at e
    simp only [Multiset.count_add, Multiset.count_nsmul] at e
    rw [Multiset.count_nsmul]
    by_cases hξ : f.IsRoot ξ
    · have hD0 : D.roots.count ξ = 0 := by
        rw [Multiset.count_eq_zero, mem_roots hD]
        exact hreg ξ hξ
      omega
    · have : f.roots.count ξ = 0 := by
        rw [Multiset.count_eq_zero, mem_roots hf]; exact hξ
      omega
  have h1 : f.natDegree = Multiset.card f.roots := IsAlgClosed.card_roots_eq_natDegree.symm
  have h2 := Multiset.card_le_card hroots
  rw [Multiset.card_nsmul] at h2
  have h3 := card_roots' A
  calc f.natDegree = Multiset.card f.roots := h1
    _ ≤ b * Multiset.card A.roots := h2
    _ ≤ b * A.natDegree := Nat.mul_le_mul_left _ h3

/-- **the limits `Q → ∞`, then `ε → 0`** -/
theorem le_of_forall_eps {w a b d η : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hη : 0 < η)
    (h : ∀ ε, 0 < ε → ε < η → ∃ C : ℝ, ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧
      (Q : ℝ) * w ≤ (b * a + b * d * ε) * Q + C) : w ≤ b * a := by
  by_contra hlt
  rw [not_le] at hlt
  set δ := w - b * a
  have hδ : 0 < δ := by simp only [δ]; linarith
  -- choose `ε` with `b d ε ≤ δ / 2`
  set ε := min (η / 2) (δ / (2 * (b * d + 1)))
  have hε : 0 < ε := lt_min (by linarith) (div_pos hδ (by positivity))
  have hεη : ε < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hbd : b * d * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * (b * d + 1)) := min_le_right _ _
    have h2 : 0 ≤ b * d := mul_nonneg hb hd
    calc b * d * ε ≤ b * d * (δ / (2 * (b * d + 1))) := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ δ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  obtain ⟨C, hC⟩ := h ε hε hεη
  obtain ⟨Q, hQ, hQ0, hle⟩ := hC (⌈2 * |C| / δ⌉₊ + 1)
  have hQr : (2 * |C| / δ) < Q := by
    have := Nat.le_ceil (2 * |C| / δ)
    have h' : ((⌈2 * |C| / δ⌉₊ + 1 : ℕ) : ℝ) ≤ Q := by exact_mod_cast hQ
    push_cast at h'
    linarith
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have : (Q : ℝ) * (δ / 2) ≤ C := by
    have e : (Q : ℝ) * w = (b * a + δ) * Q := by simp only [δ]; ring
    nlinarith
  have h2 : 2 * |C| < Q * δ := by rwa [div_lt_iff₀ hδ] at hQr
  have := le_abs_self C
  nlinarith

end Circle.QD
