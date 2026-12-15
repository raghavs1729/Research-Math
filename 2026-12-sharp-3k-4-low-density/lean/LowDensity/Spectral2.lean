/-
The t-dependent spectral bound (milestone 2; working note SHELL, display (1), second term),
directly in ZMod p:   |Ŝ(χ)| ≤ s - a (1 + (t-1)² / (t² + 2(t-1))),   t = b/a.
-/
import LowDensity.Covariance

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem spectral_t_real (a b Δ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hcase : b ≤ Δ ∨ (a ≤ Δ ∧ Δ < b ∧ ((b - Δ) / b) ^ 2 * a ≤ Δ - a)) :
    a * (1 + (b / a - 1) ^ 2 / ((b / a) ^ 2 + 2 * (b / a - 1))) ≤ Δ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = b / a := ⟨_, rfl⟩
  have hb : b = t * a := by rw [ht]; field_simp
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ ha]; linarith
  rw [← ht]
  have hq : 0 < t ^ 2 + 2 * (t - 1) := by nlinarith
  rcases hcase with h1 | ⟨h0, h1, h2⟩
  · have hφ : (t - 1) ^ 2 / (t ^ 2 + 2 * (t - 1)) ≤ t - 1 := by
      rw [div_le_iff₀ hq]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hφ ha.le]
  · have hbpos : 0 < b := by linarith
    have h3 : (b - Δ) ^ 2 * a ≤ (Δ - a) * b ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
      exact h2
    rw [hb] at h3
    have h4 : a * (t - 1) ^ 2 ≤ (Δ - a) * (t ^ 2 + 2 * (t - 1)) := by
      have h5 : a * ((t * a - Δ) ^ 2) ≤ a * ((Δ - a) * t ^ 2 * a) := by nlinarith
      have h6 := le_of_mul_le_mul_left h5 ha
      nlinarith [sq_nonneg (Δ - a), mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr ht1)]
    have h7 : a * ((t - 1) ^ 2 / (t ^ 2 + 2 * (t - 1))) ≤ Δ - a := by
      rw [← mul_div_assoc, div_le_iff₀ hq]; exact h4
    linarith

theorem Extremal.spectral_t {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (P : Prop211 p) (K : KnownSmallExcess p) (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card)
    (k : ZMod p) (hk : k ≠ 0) :
    ‖∑ z ∈ A + B, chi k z‖ ≤ ((A + B).card : ℝ) -
      (A.card : ℝ) * (1 + ((B.card : ℝ) / A.card - 1) ^ 2 /
        (((B.card : ℝ) / A.card) ^ 2 + 2 * ((B.card : ℝ) / A.card - 1))) := by
  classical
  obtain ⟨ha4, hp, hs⟩ := h.card_facts K
  have hAne : A.Nonempty := h.bad.1.1
  have hBne : B.Nonempty := h.bad.1.2.1
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hab' : (A.card : ℝ) ≤ B.card := by exact_mod_cast hab
  have hs' : (A.card : ℝ) + B.card + 1 ≤ (A + B).card := by exact_mod_cast hs
  have hbasic := h.spectral_basic P hab k hk
  set T := ∑ z ∈ A + B, chi k z with hT
  set Δ : ℝ := (A + B).card - ‖T‖ with hΔdef
  suffices hcase : (B.card : ℝ) ≤ Δ ∨ ((A.card : ℝ) ≤ Δ ∧ Δ < B.card ∧
      (((B.card : ℝ) - Δ) / B.card) ^ 2 * A.card ≤ Δ - A.card) by
    have := spectral_t_real A.card B.card Δ ha hab' hcase
    linarith
  rcases le_or_gt (B.card : ℝ) Δ with hbΔ | hΔb
  · exact Or.inl hbΔ
  refine Or.inr ⟨by linarith, hΔb, ?_⟩
  have hTpos : 0 < ‖T‖ := by linarith
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℂ, ω = (starRingEnd ℂ) T / (‖T‖ : ℂ) := ⟨_, rfl⟩
  have hω : ‖ω‖ = 1 := by
    rw [hωdef, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self hTpos.ne'
  have hωT : ω * T = (‖T‖ : ℂ) := by
    rw [hωdef, div_mul_eq_mul_div, Complex.conj_mul']
    have : (‖T‖ : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    field_simp
  have hsum : ∑ z ∈ A + B, (1 - (ω * chi k z).re) ≤ Δ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Complex.re_sum,
      ← Finset.mul_sum, ← hT, hωT, Complex.ofReal_re]
  obtain ⟨u, hu, hA⟩ := arc_of_sum k A B (A + B) ω hω Δ hsum
    (fun x hx y hy => Finset.add_mem_add hx hy) hΔb
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((B.card : ℝ) - Δ) / B.card := ⟨_, rfl⟩
  rw [← hc] at hA
  have hc0 : 0 < c := by rw [hc]; exact div_pos (by linarith) hb
  obtain ⟨Ah, hAh⟩ : ∃ Ah : ℂ, Ah = ∑ x ∈ A, chi k x := ⟨_, rfl⟩
  -- |Â| ≥ c a
  have hAlow : c * A.card ≤ ‖Ah‖ := by
    have h1 : ∑ x ∈ A, c ≤ ∑ x ∈ A, ((starRingEnd ℂ) u * chi k x).re := Finset.sum_le_sum hA
    rw [Finset.sum_const, nsmul_eq_mul, ← Complex.re_sum, ← Finset.mul_sum, ← hAh] at h1
    have h2 := re_conj_mul_le u Ah
    rw [hu, one_mul] at h2
    linarith
  have hApos : 0 < ‖Ah‖ := lt_of_lt_of_le (mul_pos hc0 ha) hAlow
  -- the disk of radius c lies in the hull of χ(B)
  have hdisk : ∀ t : ℂ, ‖t‖ ≤ c → t ∈ hull k B := by
    intro t ht
    apply disk_subset_hull k B c _ t ht
    intro d hd
    by_contra hcon
    push Not at hcon
    obtain ⟨y1, hy1, hmax⟩ := Finset.exists_max_image B
      (fun y => ((starRingEnd ℂ) d * chi k y).re) hBne
    exact h.no_arcs' P k hk u d hu hd c _ (hcon y1 hy1) hA hmax
  set tgt : ℂ := -(c : ℂ) * (starRingEnd ℂ) (ω * Ah) / (‖Ah‖ : ℂ) with htgt
  have htn : ‖tgt‖ = c := by
    rw [htgt, norm_div, norm_mul, norm_neg, RCLike.norm_conj, norm_mul, hω, one_mul,
      Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_of_nonneg hc0.le]
    field_simp
  obtain ⟨ν, ⟨hν0, hν1⟩, hνt⟩ := exists_prob_of_mem_hull k hk (hdisk tgt htn.le)
  have ht' : (ω * tgt * Ah).re = -(c * ‖Ah‖) := by
    have hne : (‖Ah‖ : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
    have e : ω * tgt * Ah = ((-(c * ‖Ah‖) : ℝ) : ℂ) := by
      have e2 : (starRingEnd ℂ) (ω * Ah) * (ω * Ah) = ((‖Ah‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.conj_mul', norm_mul, hω, one_mul]
      have e3 : ω * (-(c : ℂ) * (starRingEnd ℂ) (ω * Ah) / (‖Ah‖ : ℂ)) * Ah =
          -(c : ℂ) * ((starRingEnd ℂ) (ω * Ah) * (ω * Ah)) / (‖Ah‖ : ℂ) := by ring
      rw [htgt, e3, e2]
      push_cast
      field_simp
    rw [e, Complex.ofReal_re]
  have key : ∀ y ∈ B, (A.card : ℝ) - (ω * chi k y * Ah).re ≤ Δ := by
    intro y hy
    have h1 : ∑ x ∈ A, (1 - (ω * chi k (x + y)).re) ≤ ∑ z ∈ A + B, (1 - (ω * chi k z).re) := by
      rw [← Finset.sum_image (f := fun z => 1 - (ω * chi k z).re) (g := fun x => x + y) (s := A)
        (fun a _ b _ hab => add_right_cancel hab)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.add_mem_add hx hy
      · intro z _ _
        linarith [re_mul_chi_le_one ω hω k z]
    have h2 : ∑ x ∈ A, (1 - (ω * chi k (x + y)).re) = A.card - (ω * chi k y * Ah).re := by
      have e : ∑ x ∈ A, ω * chi k (x + y) = ω * chi k y * Ah := by
        rw [hAh, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [chi_add]; ring
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Complex.re_sum, e]
    linarith
  have havg : ∑ y ∈ B, ν y * ((A.card : ℝ) - (ω * chi k y * Ah).re) ≤ ∑ y ∈ B, ν y * Δ :=
    Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (key y hy) (hν0 y hy)
  have hre : ∑ y ∈ B, ν y * (ω * chi k y * Ah).re = (ω * tgt * Ah).re := by
    have e : ω * tgt * Ah = ∑ y ∈ B, (ν y : ℂ) * (ω * chi k y * Ah) := by
      rw [← hνt, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_ofReal_mul]
  have hL : ∑ y ∈ B, ν y * ((A.card : ℝ) - (ω * chi k y * Ah).re) =
      (A.card : ℝ) - ∑ y ∈ B, ν y * (ω * chi k y * Ah).re := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hν1, one_mul]
  have hR : ∑ y ∈ B, ν y * Δ = Δ := by rw [← Finset.sum_mul, hν1, one_mul]
  rw [hL, hR, hre, ht'] at havg
  rw [← hc]
  nlinarith [mul_le_mul_of_nonneg_left hAlow hc0.le]

end LowDensity

#print axioms LowDensity.Extremal.spectral_t
