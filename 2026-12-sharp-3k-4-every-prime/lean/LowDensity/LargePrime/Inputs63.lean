/-
Lemmas 2, 3 and 9 of `largeprime/T63-fourier.md`: the extremality inputs of Theorem 1.
* Lemma 2: pointwise overlap inequality `σ(t) ≥ a - 3 + 2β(t)` (and `≥ b - 3 + 2α(t)`).
* Lemma 3: `|S - S| ≤ 4 min(|A - A|, |B - B|) + 3(b - a + r)`.
* Lemma 9: for each `k ≠ 0`, a probability weight on `B` or on `A` kills `e(k·/p)`.
-/
import LowDensity.LargePrime.Defs
import LowDensity.VosperNeg

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-! ### Auxiliary lemmas -/

/-- If `F ⊆ Y ∩ (Y + t)` then `X + F ⊆ (X + Y) ∩ ((X + Y) + t)`. -/
theorem inputs63_add_inter_subset (X Y : Finset (ZMod p)) (t : ZMod p) :
    X + (Y ∩ Y.image (fun x => x + t)) ⊆ (X + Y) ∩ (X + Y).image (fun x => x + t) := by
  intro z hz
  obtain ⟨x, hx, f, hf, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨hf1, hf2⟩ := Finset.mem_inter.mp hf
  obtain ⟨b', hb', hfb⟩ := Finset.mem_image.mp hf2
  refine Finset.mem_inter.mpr ⟨Finset.add_mem_add hx hf1, Finset.mem_image.mpr
    ⟨x + b', Finset.add_mem_add hx hb', ?_⟩⟩
  rw [← hfb]
  ring

/-- The arithmetic of Lemma 2: from `loss`, `card_add` and the overlap bound. -/
theorem inputs63_lemma2_arith (s a b r f m : ℤ) (hs : s = a + b + r)
    (hl : s - m ≤ b - f + max 0 (r + 3 - f - 1)) (ho : f ≤ r + 3) :
    a - 3 + 2 * f ≤ m := by
  rcases max_cases (0 : ℤ) (r + 3 - f - 1) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hl <;> linarith

/-- The arithmetic of Lemma 3: two applications of signed growth with slope `θ ≤ 2`. -/
theorem inputs63_chain (SS SA nAS AA s a θ : ℚ) (h1 : SS ≤ θ * SA + s - θ * a)
    (h2 : nAS ≤ θ * AA + s - θ * a) (e : SA = nAS) (hθ2 : θ ≤ 2)
    (hAA : a ≤ AA) (hSA : a ≤ SA) : SS ≤ 4 * AA + 3 * s - 6 * a := by
  subst e
  nlinarith [mul_nonneg (sub_nonneg.2 hθ2) (sub_nonneg.2 hSA),
    mul_nonneg (sub_nonneg.2 hθ2) (sub_nonneg.2 hAA)]

/-- The slope `1 + (r + 1)/(x - 1)` is at most `2` when `x ≥ r + 3`. -/
theorem inputs63_slope_le_two (r x : ℚ) (hr : 0 ≤ r) (hx : r + 3 ≤ x) :
    1 + (r + 1) / (x - 1) ≤ 2 := by
  have hpos : (0 : ℚ) < x - 1 := by linarith
  have : (r + 1) / (x - 1) ≤ 1 := by rw [div_le_one hpos]; linarith
  linarith

/-- Averaging the weights realising `t` and `-t` gives a weight realising `0`. -/
theorem inputs63_avg (X : Finset (ZMod p)) (k : ZMod p) (r : ℝ) (hr : 0 ≤ r)
    (H : ∀ t : ℂ, ‖t‖ = r → ∃ ν, IsProb X ν ∧ ∑ y ∈ X, (ν y : ℂ) * chi k y = t) :
    ∃ ν, IsProb X ν ∧ ∑ y ∈ X, (ν y : ℂ) * chi k y = 0 := by
  obtain ⟨ν1, hν1, hs1⟩ := H (r : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr])
  obtain ⟨ν2, hν2, hs2⟩ := H (-(r : ℂ))
    (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr])
  refine ⟨fun y => (ν1 y + ν2 y) / 2, ⟨fun y hy => ?_, ?_⟩, ?_⟩
  · have h1 := hν1.1 y hy
    have h2 := hν2.1 y hy
    show 0 ≤ (ν1 y + ν2 y) / 2
    linarith
  · show ∑ x ∈ X, (ν1 x + ν2 x) / 2 = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, hν1.2, hν2.2]
    norm_num
  · have e : ∑ y ∈ X, (((ν1 y + ν2 y) / 2 : ℝ) : ℂ) * chi k y =
        (∑ y ∈ X, (ν1 y : ℂ) * chi k y + ∑ y ∈ X, (ν2 y : ℂ) * chi k y) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    rw [e, hs1, hs2]
    ring

/-! ### The four statements -/

/-- Lemma 2, first half: if `|B| ≤ |C|`, `t ≠ 0` and `β(t) > 0` then `σ(t) ≥ a - 3 + 2β(t)`. -/
theorem Extremal.ovl_add_ge_B {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hbc : B.card ≤ C.card) (t : ZMod p) (ht : t ≠ 0) (hpos : 0 < ovl B t) :
    (A.card : ℝ) - 3 + 2 * ovl B t ≤ ovl (A + B) t := by
  set F := B ∩ B.image (fun x => x + t)
  have hovl : ovl B t = F.card := rfl
  have hFB : F ⊆ B := Finset.inter_subset_left
  have hFne : F.Nonempty := Finset.card_pos.mp (by rw [← hovl]; exact hpos)
  have hsub : ((A + F).card : ℤ) ≤ ovl (A + B) t := by
    unfold ovl
    exact_mod_cast Finset.card_le_card (inputs63_add_inter_subset A B t)
  have hl := h.loss P F hFB hFne
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  have ho : (F.card : ℤ) ≤ trioR A B C + 3 := by
    have := h.swap.overlap_le P hbc t ht
    rw [hsw] at this
    exact this
  have key : (A.card : ℤ) - 3 + 2 * (ovl B t : ℤ) ≤ (ovl (A + B) t : ℤ) := by
    rw [hovl]
    have k := inputs63_lemma2_arith _ _ _ _ _ _ h.card_add hl ho
    linarith
  exact_mod_cast key

/-- Lemma 2, second half: if `|A| ≤ |C|`, `t ≠ 0` and `α(t) > 0` then `σ(t) ≥ b - 3 + 2α(t)`. -/
theorem Extremal.ovl_add_ge_A {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hac : A.card ≤ C.card) (t : ZMod p) (ht : t ≠ 0) (hpos : 0 < ovl A t) :
    (B.card : ℝ) - 3 + 2 * ovl A t ≤ ovl (A + B) t := by
  set F := A ∩ A.image (fun x => x + t)
  have hovl : ovl A t = F.card := rfl
  have hFA : F ⊆ A := Finset.inter_subset_left
  have hFne : F.Nonempty := Finset.card_pos.mp (by rw [← hovl]; exact hpos)
  have hsub : ((B + F).card : ℤ) ≤ ovl (A + B) t := by
    unfold ovl
    rw [add_comm A B]
    exact_mod_cast Finset.card_le_card (inputs63_add_inter_subset B A t)
  have hl := h.swap.loss P F hFA hFne
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  rw [hsw, add_comm B A] at hl
  have ho : (F.card : ℤ) ≤ trioR A B C + 3 := h.overlap_le P hac t ht
  have hcard : ((A + B).card : ℤ) = B.card + A.card + trioR A B C := by
    rw [h.card_add]; ring
  have key : (B.card : ℤ) - 3 + 2 * (ovl A t : ℤ) ≤ (ovl (A + B) t : ℤ) := by
    rw [hovl]
    have k := inputs63_lemma2_arith _ _ _ _ _ _ hcard hl ho
    linarith
  exact_mod_cast key

/-- Lemma 3: `|S - S| ≤ 4 min(|A - A|, |B - B|) + 3(b - a + r)` (for `a ≤ b`). -/
theorem Extremal.card_SS_le {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) :
    (((A + B) - (A + B)).card : ℝ) ≤
      4 * min ((A - A).card : ℝ) ((B - B).card) + 3 * ((B.card : ℝ) - A.card + trioR A B C) := by
  have hr := h.bad.zero_le_trioR
  have pair := h.growthPair P hr
  obtain ⟨hA, hB, -, -, cA, cB, -⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have dB := delta_nonneg (trioR A B C) B A C
  have hcard : (((A + B).card : ℚ)) = A.card + B.card + (trioR A B C : ℚ) := by
    exact_mod_cast h.card_add
  have hrQ : (0 : ℚ) ≤ (trioR A B C : ℚ) := by exact_mod_cast hr
  have cA' : (trioR A B C : ℚ) + 3 ≤ A.card := by
    have : trioR A B C + 3 ≤ (A.card : ℤ) := by linarith
    exact_mod_cast this
  have cB' : (trioR A B C : ℚ) + 3 ≤ B.card := by
    have : trioR A B C + 3 ≤ (B.card : ℤ) := by linarith
    exact_mod_cast this
  have hab' : (A.card : ℚ) ≤ B.card := by exact_mod_cast hab
  -- the `A` chain
  have gA1 := pair.card_sub_S_le_A (Growth.signed_S A B)
  have gA2 := pair.card_add_S_le_A (Growth.Signed.neg Growth.Signed.left)
  have eA : (((A + B) - A).card : ℚ) = ((-A + (A + B)).card : ℚ) := by
    rw [sub_eq_add_neg, add_comm (A + B) (-A)]
  have eAA : ((-A + A).card : ℚ) = ((A - A).card : ℚ) := by
    rw [sub_eq_add_neg, add_comm A (-A)]
  rw [eAA] at gA2
  have hAA : (A.card : ℚ) ≤ (A - A).card := by exact_mod_cast Finset.card_le_card_sub_self
  have hSA : (A.card : ℚ) ≤ ((A + B) - A).card := by
    have h1 : A.card ≤ (A + B).card := Finset.card_le_card_add_right hB
    have h2 : (A + B).card ≤ ((A + B) - A).card := Finset.card_le_card_sub_right hA
    exact_mod_cast h1.trans h2
  have kA := inputs63_chain _ _ _ _ _ _ _ gA1 gA2 eA
    (inputs63_slope_le_two _ _ hrQ cA') hAA hSA
  -- the `B` chain
  have gB1 := pair.card_sub_S_le_B (Growth.signed_S A B)
  have gB2 := pair.card_add_S_le_B (Growth.Signed.neg Growth.Signed.right)
  have eB : (((A + B) - B).card : ℚ) = ((-B + (A + B)).card : ℚ) := by
    rw [sub_eq_add_neg, add_comm (A + B) (-B)]
  have eBB : ((-B + B).card : ℚ) = ((B - B).card : ℚ) := by
    rw [sub_eq_add_neg, add_comm B (-B)]
  rw [eBB] at gB2
  have hBB : (B.card : ℚ) ≤ (B - B).card := by exact_mod_cast Finset.card_le_card_sub_self
  have hSB : (B.card : ℚ) ≤ ((A + B) - B).card := by
    have h1 : B.card ≤ (A + B).card := Finset.card_le_card_add_left hA
    have h2 : (A + B).card ≤ ((A + B) - B).card := Finset.card_le_card_sub_right hB
    exact_mod_cast h1.trans h2
  have kB := inputs63_chain _ _ _ _ _ _ _ gB1 gB2 eB
    (inputs63_slope_le_two _ _ hrQ cB') hBB hSB
  -- back to integers, then to reals
  have kA' : ((((A + B) - (A + B)).card : ℚ)) ≤
      4 * ((A - A).card : ℚ) + 3 * ((B.card : ℚ) - A.card + (trioR A B C : ℚ)) := by
    rw [hcard] at kA; linarith
  have kB' : ((((A + B) - (A + B)).card : ℚ)) ≤
      4 * ((B - B).card : ℚ) + 3 * ((B.card : ℚ) - A.card + (trioR A B C : ℚ)) := by
    rw [hcard] at kB; linarith
  have zA : ((((A + B) - (A + B)).card : ℤ)) ≤
      4 * ((A - A).card : ℤ) + 3 * ((B.card : ℤ) - A.card + trioR A B C) := by
    exact_mod_cast kA'
  have zB : ((((A + B) - (A + B)).card : ℤ)) ≤
      4 * ((B - B).card : ℤ) + 3 * ((B.card : ℤ) - A.card + trioR A B C) := by
    exact_mod_cast kB'
  have rA : ((((A + B) - (A + B)).card : ℝ)) ≤
      4 * ((A - A).card : ℝ) + 3 * ((B.card : ℝ) - A.card + (trioR A B C : ℝ)) := by
    exact_mod_cast zA
  have rB : ((((A + B) - (A + B)).card : ℝ)) ≤
      4 * ((B - B).card : ℝ) + 3 * ((B.card : ℝ) - A.card + (trioR A B C : ℝ)) := by
    exact_mod_cast zB
  rcases min_cases ((A - A).card : ℝ) ((B - B).card : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
    rw [hm] <;> assumption

/-- Lemma 9: for `k ≠ 0`, `0` is in the convex hull of `e(kB/p)` or of `e(kA/p)`, in the form of a
probability weight. -/
theorem Extremal.zero_mem_hull {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (k : ZMod p) (hk : k ≠ 0) :
    (∃ ν, IsProb B ν ∧ ∑ y ∈ B, (ν y : ℂ) * chi k y = 0) ∨
      (∃ ν, IsProb A ν ∧ ∑ y ∈ A, (ν y : ℂ) * chi k y = 0) := by
  obtain ⟨r, hr0, hgood | hgood⟩ := h.geom P k hk
  · exact Or.inl (inputs63_avg B k r hr0 hgood.2.2)
  · exact Or.inr (inputs63_avg A k r hr0 hgood.2.2)

end LowDensity

#print axioms LowDensity.Extremal.ovl_add_ge_B
#print axioms LowDensity.Extremal.ovl_add_ge_A
#print axioms LowDensity.Extremal.card_SS_le
#print axioms LowDensity.Extremal.zero_mem_hull
