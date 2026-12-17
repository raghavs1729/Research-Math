/-
Lemmas 6, 7, 8 of `largeprime/T63-fourier.md`: Fourier identities in `ZMod p`, the two-moment
inequality for unit vectors, and the omitted-points inequality.  No extremality is used.
-/
import LowDensity.LargePrime.Defs

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Orthogonality: `∑_k e(ku/p) = p [u = 0]`. -/
theorem sum_chi_eq (u : ZMod p) :
    ∑ k : ZMod p, chi k u = if u = 0 then (p : ℂ) else 0 := by
  unfold chi
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p)) u (ZMod.isPrimitive_stdAddChar p)
  rw [this, ZMod.card]
  split_ifs <;> simp

/-- `χ_k(a - b) = χ_k(a) conj χ_k(b)`. -/
theorem four_chi_sub (k a b : ZMod p) : chi k (a - b) = chi k a * (starRingEnd ℂ) (chi k b) := by
  unfold chi
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

/-- `conj χ_k(x) * χ_k(x) = 1`. -/
theorem four_conj_chi_mul (k x : ZMod p) : (starRingEnd ℂ) (chi k x) * chi k x = 1 := by
  rw [Complex.conj_mul', norm_chi]; simp

/-- Plancherel: `∑_k (∑_t f(t) χ_k(t)) conj(∑_t g(t) χ_k(t)) = p ∑_t f(t) conj g(t)`. -/
theorem four_plancherel (f g : ZMod p → ℂ) :
    ∑ k : ZMod p, (∑ t, f t * chi k t) * (starRingEnd ℂ) (∑ t, g t * chi k t) =
      (p : ℂ) * ∑ t, f t * (starRingEnd ℂ) (g t) := by
  have h1 : ∀ k : ZMod p, (∑ t, f t * chi k t) * (starRingEnd ℂ) (∑ t, g t * chi k t) =
      ∑ t, ∑ t', f t * (starRingEnd ℂ) (g t') * chi k (t - t') := by
    intro k
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [map_mul, four_chi_sub]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ t : ZMod p, ∑ k : ZMod p, ∑ t', f t * (starRingEnd ℂ) (g t') * chi k (t - t') =
      (p : ℂ) * (f t * (starRingEnd ℂ) (g t)) := by
    intro t
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_chi_eq, sub_eq_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  simp only [h2, ← Finset.mul_sum]

/-- Lemma 6 (1): `|X̂(k)|² = ∑_t ρ_X(t) e(kt/p)`. -/
theorem normSq_fhat (X : Finset (ZMod p)) (k : ZMod p) :
    ((‖fhat X k‖ ^ 2 : ℝ) : ℂ) = ∑ t : ZMod p, (ovl X t : ℂ) * chi k t := by
  classical
  have h1 : ((‖fhat X k‖ ^ 2 : ℝ) : ℂ) = ∑ w ∈ X ×ˢ X, chi k (w.1 - w.2) := by
    push_cast
    rw [← Complex.mul_conj']
    unfold fhat
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_product]
    simp only [four_chi_sub]
  rw [h1, ← Finset.sum_fiberwise' (X ×ˢ X) (fun w => w.1 - w.2) (chi k)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ovl_eq_card_pairs]

/-- Lemma 6 (2): `∑_k |X̂(k)|² |Ŷ(k)|² = p ∑_t ρ_X(t) ρ_Y(t)`. -/
theorem sum_fhat_sq_mul (X Y : Finset (ZMod p)) :
    ∑ k : ZMod p, ‖fhat X k‖ ^ 2 * ‖fhat Y k‖ ^ 2 =
      (p : ℝ) * ∑ t : ZMod p, (ovl X t : ℝ) * ovl Y t := by
  have hk : ∀ k : ZMod p, ((‖fhat X k‖ ^ 2 * ‖fhat Y k‖ ^ 2 : ℝ) : ℂ) =
      (∑ t, (ovl X t : ℂ) * chi k t) * (starRingEnd ℂ) (∑ t, (ovl Y t : ℂ) * chi k t) := by
    intro k
    rw [Complex.ofReal_mul, normSq_fhat X k, ← normSq_fhat Y k, Complex.conj_ofReal]
  have hc : ((∑ k : ZMod p, ‖fhat X k‖ ^ 2 * ‖fhat Y k‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ t : ZMod p, (ovl X t : ℝ) * ovl Y t : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [hk]
    rw [four_plancherel]
    push_cast
    simp only [map_natCast]
  exact_mod_cast hc

/-- Lemma 6 (3) (Parseval): `∑_k |X̂(k)|² = p |X|`. -/
theorem sum_fhat_sq (X : Finset (ZMod p)) :
    ∑ k : ZMod p, ‖fhat X k‖ ^ 2 = (p : ℝ) * X.card := by
  have hc : ((∑ k : ZMod p, ‖fhat X k‖ ^ 2 : ℝ) : ℂ) = (((p : ℝ) * X.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [normSq_fhat]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_chi_eq, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, ovl_zero]
    push_cast
    ring
  exact_mod_cast hc

/-- Lemma 6 (4): if `A + B ⊆ S` then `∑_k Re(Â(k) B̂(k) conj Ŝ(k)) = p |A| |B|`. -/
theorem sum_fhat_triple (A B S : Finset (ZMod p)) (h : A + B ⊆ S) :
    ∑ k : ZMod p, (fhat A k * fhat B k * (starRingEnd ℂ) (fhat S k)).re =
      (p : ℝ) * ((A.card : ℝ) * B.card) := by
  have h1 : ∀ k : ZMod p, fhat A k * fhat B k * (starRingEnd ℂ) (fhat S k) =
      ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ S, chi k (x + y - z) := by
    intro k
    unfold fhat
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [four_chi_sub, chi_add]
  have hc : ∑ k : ZMod p, fhat A k * fhat B k * (starRingEnd ℂ) (fhat S k) =
      (((p : ℝ) * ((A.card : ℝ) * B.card) : ℝ) : ℂ) := by
    calc ∑ k : ZMod p, fhat A k * fhat B k * (starRingEnd ℂ) (fhat S k)
        = ∑ k : ZMod p, ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ S, chi k (x + y - z) :=
          Finset.sum_congr rfl fun k _ => h1 k
      _ = ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ S, ∑ k : ZMod p, chi k (x + y - z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ x ∈ A, ∑ y ∈ B, (p : ℂ) := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          simp only [sum_chi_eq, sub_eq_zero]
          rw [Finset.sum_ite_eq, ite_eq_left (h (Finset.add_mem_add hx hy))]
      _ = (((p : ℝ) * ((A.card : ℝ) * B.card) : ℝ) : ℂ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          push_cast
          ring
  rw [← Complex.re_sum, hc, Complex.ofReal_re]

/-- Lemma 7: for unit vectors `w_i` (`i ∈ O`), `|m H - D²| ≤ m² - |D|²` where `m = |O|`,
`D = ∑ w_i`, `H = ∑ w_i²`. -/
theorem two_moment {ι : Type*} (O : Finset ι) (w : ι → ℂ) (hw : ∀ i ∈ O, ‖w i‖ = 1) :
    ‖(O.card : ℂ) * ∑ i ∈ O, w i ^ 2 - (∑ i ∈ O, w i) ^ 2‖ ≤
      (O.card : ℝ) ^ 2 - ‖∑ i ∈ O, w i‖ ^ 2 := by
  rcases O.eq_empty_or_nonempty with hO | hO
  · subst hO; simp
  set m : ℕ := O.card with hm
  set D : ℂ := ∑ i ∈ O, w i with hD
  set H : ℂ := ∑ i ∈ O, w i ^ 2 with hH
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hO.card_pos
  have hwc : ∀ i ∈ O, w i * (starRingEnd ℂ) (w i) = 1 := fun i hi => by
    rw [Complex.mul_conj', hw i hi]; simp
  have e1 : ∑ i ∈ O, ((m : ℂ) * w i - D) ^ 2 = (m : ℂ) * ((m : ℂ) * H - D ^ 2) := by
    have : ∀ i ∈ O, ((m : ℂ) * w i - D) ^ 2 =
        (m : ℂ) ^ 2 * w i ^ 2 - 2 * (m : ℂ) * D * w i + D ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hm, ← hD, ← hH]
    ring
  have hDc : ∑ i ∈ O, (starRingEnd ℂ) (w i) = (starRingEnd ℂ) D := by rw [hD, map_sum]
  have e2 : ∑ i ∈ O, ‖(m : ℂ) * w i - D‖ ^ 2 = (m : ℝ) * ((m : ℝ) ^ 2 - ‖D‖ ^ 2) := by
    have hc : ((∑ i ∈ O, ‖(m : ℂ) * w i - D‖ ^ 2 : ℝ) : ℂ) =
        (((m : ℝ) * ((m : ℝ) ^ 2 - ‖D‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      have : ∀ i ∈ O, ((‖(m : ℂ) * w i - D‖ : ℂ)) ^ 2 =
          (m : ℂ) ^ 2 - (m : ℂ) * (starRingEnd ℂ) D * w i
            - (m : ℂ) * D * (starRingEnd ℂ) (w i) + D * (starRingEnd ℂ) D := by
        intro i hi
        rw [← Complex.mul_conj', map_sub, map_mul, map_natCast]
        linear_combination ((m : ℂ) ^ 2) * hwc i hi
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hDc, ← hD,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hm,
        ← Complex.mul_conj']
      ring
    exact_mod_cast hc
  have key : (m : ℝ) * ‖(m : ℂ) * H - D ^ 2‖ ≤ (m : ℝ) * ((m : ℝ) ^ 2 - ‖D‖ ^ 2) := by
    rw [← e2, ← Complex.norm_natCast m, ← norm_mul, ← e1]
    calc ‖∑ i ∈ O, ((m : ℂ) * w i - D) ^ 2‖ ≤ ∑ i ∈ O, ‖((m : ℂ) * w i - D) ^ 2‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ O, ‖(m : ℂ) * w i - D‖ ^ 2 := by simp_rw [norm_pow]
  exact le_of_mul_le_mul_left key hmpos

/-- Lemma 8 (omitted points): if `X + Y ⊆ S` and a probability weight on `Y` has
`∑ ν(y) e(ky/p) = 0`, then `|Ŝ(k)| + |X̂(k)| ≤ |S| - |X|`. -/
theorem omitted_points (k : ZMod p) (X Y S : Finset (ZMod p))
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ S) (ν : ZMod p → ℝ) (hν : IsProb Y ν)
    (h0 : ∑ y ∈ Y, (ν y : ℂ) * chi k y = 0) :
    ‖fhat S k‖ + ‖fhat X k‖ ≤ (S.card : ℝ) - X.card := by
  classical
  obtain ⟨hν0, hν1⟩ := hν
  obtain ⟨y₀, hy₀⟩ : Y.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    simp at hν1
  have hsub : ∀ y ∈ Y, X.image (· + y) ⊆ S := fun y hy z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hXY x hx y hy
  have hcardim : ∀ y : ZMod p, (X.image (· + y)).card = X.card := fun y =>
    Finset.card_image_of_injective _ (add_left_injective y)
  have hcard : X.card ≤ S.card := by
    rw [← hcardim y₀]; exact Finset.card_le_card (hsub y₀ hy₀)
  set m : ℝ := (S.card : ℝ) - X.card with hm
  have hm0 : 0 ≤ m := by rw [hm, sub_nonneg]; exact_mod_cast hcard
  set s : ℂ := fhat S k with hs
  set c : ℂ := fhat X k with hc
  set s₂ : ℂ := ∑ z ∈ S, chi k z ^ 2 with hs₂
  set c₂ : ℂ := ∑ x ∈ X, chi k x ^ 2 with hc₂
  -- the bound of Lemma 7 for the omitted set `S \ (X + y)`
  have key : ∀ y ∈ Y, ‖(m : ℂ) * (s₂ - chi k y ^ 2 * c₂) - (s - chi k y * c) ^ 2‖ ≤
      m ^ 2 - ‖s - chi k y * c‖ ^ 2 := by
    intro y hy
    have hsplit : ∀ f : ZMod p → ℂ, ∑ z ∈ S \ X.image (· + y), f z =
        ∑ z ∈ S, f z - ∑ x ∈ X, f (x + y) := by
      intro f
      rw [← Finset.sum_sdiff (hsub y hy), Finset.sum_image (add_left_injective y).injOn]
      ring
    have hOcardR : ((S \ X.image (· + y)).card : ℝ) = m := by
      rw [Finset.card_sdiff_of_subset (hsub y hy), hcardim y, Nat.cast_sub hcard]
    have hOcard : ((S \ X.image (· + y)).card : ℂ) = (m : ℂ) := by
      rw [← hOcardR, Complex.ofReal_natCast]
    have hD : ∑ z ∈ S \ X.image (· + y), chi k z = s - chi k y * c := by
      rw [hsplit]
      simp only [chi_add]
      rw [← Finset.sum_mul, hs, hc]
      unfold fhat
      ring
    have hH : ∑ z ∈ S \ X.image (· + y), chi k z ^ 2 = s₂ - chi k y ^ 2 * c₂ := by
      rw [hsplit]
      simp only [chi_add, mul_pow]
      rw [← Finset.sum_mul, hs₂, hc₂]
      ring
    have h2m := two_moment (S \ X.image (· + y)) (fun z => chi k z) (fun z _ => norm_chi k z)
    rw [hD, hH, hOcard, hOcardR] at h2m
    exact h2m
  -- average against `ν` after multiplying by `conj η`
  have hY1 : ∑ y ∈ Y, (ν y : ℂ) = 1 := by exact_mod_cast hν1
  have hY0 : ∑ y ∈ Y, (ν y : ℂ) * (starRingEnd ℂ) (chi k y) = 0 := by
    have := congrArg (starRingEnd ℂ) h0
    rw [map_sum, map_zero] at this
    simpa only [map_mul, Complex.conj_ofReal] using this
  have hT : ∑ y ∈ Y, (ν y : ℂ) * ((starRingEnd ℂ) (chi k y) *
      ((m : ℂ) * (s₂ - chi k y ^ 2 * c₂) - (s - chi k y * c) ^ 2)) = 2 * s * c := by
    have hpt : ∀ y ∈ Y, (ν y : ℂ) * ((starRingEnd ℂ) (chi k y) *
        ((m : ℂ) * (s₂ - chi k y ^ 2 * c₂) - (s - chi k y * c) ^ 2)) =
        ((m : ℂ) * s₂ - s ^ 2) * ((ν y : ℂ) * (starRingEnd ℂ) (chi k y))
          - ((m : ℂ) * c₂ + c ^ 2) * ((ν y : ℂ) * chi k y) + 2 * s * c * (ν y : ℂ) := by
      intro y _
      linear_combination
        (-(ν y : ℂ) * chi k y * (m : ℂ) * c₂ + 2 * (ν y : ℂ) * s * c
          - (ν y : ℂ) * chi k y * c ^ 2) * four_conj_chi_mul k y
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hY0, h0, hY1]
    ring
  have hE : ∑ y ∈ Y, ν y * ‖s - chi k y * c‖ ^ 2 = ‖s‖ ^ 2 + ‖c‖ ^ 2 := by
    have hcx : ((∑ y ∈ Y, ν y * ‖s - chi k y * c‖ ^ 2 : ℝ) : ℂ) =
        ((‖s‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hpt : ∀ y ∈ Y, (ν y : ℂ) * ((‖s - chi k y * c‖ : ℂ)) ^ 2 =
          (ν y : ℂ) * (s * (starRingEnd ℂ) s + c * (starRingEnd ℂ) c)
            - s * (starRingEnd ℂ) c * ((ν y : ℂ) * (starRingEnd ℂ) (chi k y))
            - (starRingEnd ℂ) s * c * ((ν y : ℂ) * chi k y) := by
        intro y _
        rw [← Complex.mul_conj', map_sub, map_mul]
        linear_combination ((ν y : ℂ) * c * (starRingEnd ℂ) c) * four_conj_chi_mul k y
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hY0, h0, hY1,
        Complex.mul_conj', Complex.mul_conj']
      ring
    exact_mod_cast hcx
  have hbound : ‖2 * s * c‖ ≤ m ^ 2 - ∑ y ∈ Y, ν y * ‖s - chi k y * c‖ ^ 2 := by
    rw [← hT]
    calc ‖∑ y ∈ Y, (ν y : ℂ) * ((starRingEnd ℂ) (chi k y) *
          ((m : ℂ) * (s₂ - chi k y ^ 2 * c₂) - (s - chi k y * c) ^ 2))‖
        ≤ ∑ y ∈ Y, ‖(ν y : ℂ) * ((starRingEnd ℂ) (chi k y) *
          ((m : ℂ) * (s₂ - chi k y ^ 2 * c₂) - (s - chi k y * c) ^ 2))‖ := norm_sum_le _ _
      _ = ∑ y ∈ Y, ν y * ‖(m : ℂ) * (s₂ - chi k y ^ 2 * c₂) - (s - chi k y * c) ^ 2‖ := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hν0 y hy), RCLike.norm_conj,
            norm_chi, one_mul]
      _ ≤ ∑ y ∈ Y, ν y * (m ^ 2 - ‖s - chi k y * c‖ ^ 2) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (key y hy) (hν0 y hy)
      _ = m ^ 2 - ∑ y ∈ Y, ν y * ‖s - chi k y * c‖ ^ 2 := by
          simp only [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hν1, one_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hE, norm_mul, norm_mul, h2] at hbound
  have ha := norm_nonneg s
  have hb := norm_nonneg c
  nlinarith

end LowDensity

#print axioms LowDensity.sum_chi_eq
#print axioms LowDensity.normSq_fhat
#print axioms LowDensity.sum_fhat_sq_mul
#print axioms LowDensity.sum_fhat_sq
#print axioms LowDensity.sum_fhat_triple
#print axioms LowDensity.two_moment
#print axioms LowDensity.omitted_points
