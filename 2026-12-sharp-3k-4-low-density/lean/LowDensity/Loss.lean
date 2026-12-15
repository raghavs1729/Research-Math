/-
Connectivity and loss slopes for an extremal failure, directly in ZMod p
(steps S9, S10 of PROOF-OUTLINE; working note GROWTH "The universal pair", display (1),
with connectivity proved by Cauchy–Davenport instead of rigidity).
-/
import LowDensity.Density
import LowDensity.Growth

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- S9: in an extremal failure, `A` is connected under steps in `B - B`
(if `A` split into `k` classes, the sets `A_i + B` would be disjoint and Cauchy–Davenport
would give `(k-1)(|B|-1) ≤ r+1 ≤ |B|-2`). -/
theorem Extremal.connected {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    Growth.Connected A B := by
  classical
  by_contra hcon
  unfold Growth.Connected at hcon
  push Not at hcon
  obtain ⟨x0, hx0, y0, hy0, hxy⟩ := hcon
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h.bad.1
  have hp := (Fact.out : p.Prime)
  set Y := A.filter (fun y => Relation.ReflTransGen (Growth.Step A B) x0 y) with hY
  set Z := A \ Y with hZ
  have hYne : Y.Nonempty := ⟨x0, by simp [hY, hx0, Relation.ReflTransGen.refl]⟩
  have hZne : Z.Nonempty := ⟨y0, by simp [hZ, hY, hy0, hxy]⟩
  have hYA : Y ⊆ A := Finset.filter_subset _ _
  have hdisj : Disjoint (Y + B) (Z + B) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨y, hy, b, hb, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨z, hz, c, hc, e⟩ := Finset.mem_add.mp hs'
    rw [hZ, Finset.mem_sdiff] at hz
    apply hz.2
    rw [hY, Finset.mem_filter] at hy ⊢
    exact ⟨hz.1, hy.2.tail (Growth.step_iff.mpr ⟨hy.1, hz.1, b, hb, c, hc, e.symm⟩)⟩
  have hunion : A + B = (Y + B) ∪ (Z + B) := by
    rw [← Finset.union_add, hZ, Finset.union_sdiff_of_subset hYA]
  have hcardA : Y.card + Z.card = A.card := by
    rw [hZ, Finset.card_sdiff_of_subset hYA]
    have := Finset.card_le_card hYA
    omega
  have hsum : (A + B).card = (Y + B).card + (Z + B).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have cd1 := ZMod.cauchy_davenport hp hYne hB
  have cd2 := ZMod.cauchy_davenport hp hZne hB
  have hadd := h.card_add
  have d0 := delta_nonneg (trioR A B C) B A C
  have hr : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  have hCpos := hC.card_pos
  have hYpos := hYne.card_pos
  have hZpos := hZne.card_pos
  have hBpos := hB.card_pos
  rcases min_le_iff.mp cd1 with h1 | h1 <;> rcases min_le_iff.mp cd2 with h2 | h2 <;> omega

/-- S10, unsmoothed: deleting from `B` down to a nonempty `F` loses at most
`|B| - |F| + max(0, R - |F| - 1)` sums. -/
theorem Extremal.loss {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (F : Finset (ZMod p)) (hF : F ⊆ B) (hne : F.Nonempty) :
    ((A + B).card : ℤ) - (A + F).card ≤
      (B.card : ℤ) - F.card + max 0 (trioR A B C + 3 - F.card - 1) := by
  classical
  by_cases hFB : F = B
  · subst hFB
    have := le_max_left (0 : ℤ) (trioR A F C + 3 - F.card - 1)
    linarith
  have hav := h.bad.1.2.2.2.1
  have e : Exchange B A C F A (negCompl A F) := by
    refine ⟨hF, hFB, hne, Finset.Subset.refl _, ?_, ?_⟩
    · intro c hc
      unfold negCompl
      rw [Finset.mem_image]
      refine ⟨-c, ?_, neg_neg c⟩
      rw [Finset.mem_compl]
      intro hx
      obtain ⟨a, ha, f, hf, e⟩ := Finset.mem_add.mp hx
      exact hav a ha f (hF hf) c hc (by linear_combination e)
    · intro f hf a ha v hv h0
      unfold negCompl at hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_compl] at hx
      apply hx
      have : a + f = x := by linear_combination h0
      rw [← this]
      exact Finset.add_mem_add ha hf
  have g := h.swap.exchange P e
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  rw [hsw] at g
  unfold gain at g
  have cV := card_negCompl A F
  have cC := card_negCompl A B
  rw [← h.eq_negCompl] at cC
  rcases le_total (1 : ℤ) (trioR A B C + 3 - F.card) with h1 | h1
  · rw [max_eq_right h1] at g
    rw [max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left h1] at g
    rw [max_eq_left (by linarith)]
    linarith

/-- S10, smoothed (GROWTH (1)): slope `1 + (r+1)/(|B|-1)`. -/
theorem Extremal.loss_slope {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (K : KnownSmallExcess p) (F : Finset (ZMod p)) (hF : F ⊆ B) (hne : F.Nonempty) :
    (((A + B).card : ℚ) - (A + F).card) ≤
      (1 + ((trioR A B C : ℚ) + 1) / ((B.card : ℚ) - 1)) * ((B.card : ℚ) - F.card) := by
  have hl := h.loss P F hF hne
  have hr := h.one_le_trioR K
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h.bad.1
  have d0 := delta_nonneg (trioR A B C) B A C
  have hf1 : (1 : ℤ) ≤ F.card := by exact_mod_cast hne.card_pos
  have hfb : (F.card : ℤ) ≤ B.card := by exact_mod_cast Finset.card_le_card hF
  have key : ((A + B).card : ℤ) - (A + F).card - ((B.card : ℤ) - F.card) ≤
      max 0 (trioR A B C + 3 - F.card - 1) := by linarith
  have key2 : (((A + B).card : ℤ) - (A + F).card - ((B.card : ℤ) - F.card)) * ((B.card : ℤ) - 1) ≤
      (trioR A B C + 1) * ((B.card : ℤ) - F.card) := by
    refine le_trans (mul_le_mul_of_nonneg_right key (by linarith)) ?_
    rcases le_total (0 : ℤ) (trioR A B C + 3 - F.card - 1) with h1 | h1
    · rw [max_eq_right h1]
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (F.card : ℤ) - 1)
        (by linarith : (0 : ℤ) ≤ (B.card : ℤ) - trioR A B C - 2)]
    · rw [max_eq_left h1]
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ trioR A B C + 1)
        (by linarith : (0 : ℤ) ≤ (B.card : ℤ) - F.card)]
  have key3 : ((((A + B).card : ℚ) - (A + F).card - ((B.card : ℚ) - F.card))) * ((B.card : ℚ) - 1) ≤
      ((trioR A B C : ℚ) + 1) * ((B.card : ℚ) - F.card) := by exact_mod_cast key2
  have hb1 : (0 : ℚ) < (B.card : ℚ) - 1 := by
    have : (1 : ℤ) < B.card := by linarith
    have : (1 : ℚ) < B.card := by exact_mod_cast this
    linarith
  have key4 : (((A + B).card : ℚ) - (A + F).card - ((B.card : ℚ) - F.card)) ≤
      ((trioR A B C : ℚ) + 1) * ((B.card : ℚ) - F.card) / ((B.card : ℚ) - 1) := by
    rw [le_div_iff₀ hb1]; exact key3
  have : (1 + ((trioR A B C : ℚ) + 1) / ((B.card : ℚ) - 1)) * ((B.card : ℚ) - F.card) =
      ((B.card : ℚ) - F.card) +
        ((trioR A B C : ℚ) + 1) * ((B.card : ℚ) - F.card) / ((B.card : ℚ) - 1) := by ring
  rw [this]
  linarith

/-- The pair `(A, B)` of an extremal failure satisfies the hypotheses of the growth iteration. -/
theorem Extremal.growthPair {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (K : KnownSmallExcess p) :
    Growth.Pair A B (1 + ((trioR A B C : ℚ) + 1) / ((B.card : ℚ) - 1))
      (1 + ((trioR A B C : ℚ) + 1) / ((A.card : ℚ) - 1)) := by
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  refine ⟨h.bad.1.1, h.bad.1.2.1, h.connected, h.swap.connected, ?_, ?_⟩
  · intro F hF hne
    exact h.loss_slope P K F hF hne
  · intro F hF hne
    have := h.swap.loss_slope P K F hF hne
    rw [hsw, add_comm B A, add_comm B F] at this
    exact this

end LowDensity

#print axioms LowDensity.Extremal.growthPair
#print axioms LowDensity.Extremal.loss
