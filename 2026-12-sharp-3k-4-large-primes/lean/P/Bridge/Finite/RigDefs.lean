import P.Bridge.FiniteStatements

/-!
# RIGID (2.1): named inputs, pair hypotheses, periods

w4.tex §`sec:rigid` (l.326–535). Named cited inputs: Vosper's theorem (`VosperHyp`, the form of
`lem:vosper`) and the diameter part of the integer `3k − 4` theorem in the paper's form
(`IntDiamHyp`, `lem:integer`, Bardaji–Grynkiewicz; its correction is `δ = 1` iff the two sets are
translates, see STATE Finding 1). `PairHyp` is eq. `(pairhyp)` in a symmetric form; `pairHyp_of`
derives it for two sides of an extremal failure with `r ≥ 1`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- **Vosper's theorem** (cited; w4.tex `lem:vosper`). -/
def VosperHyp : Prop :=
  ∀ U V : Finset (ZMod p), 2 ≤ U.card → 2 ≤ V.card → (U + V).card + 1 = U.card + V.card →
    (U + V).card + 2 ≤ p → ∃ e u v : ZMod p, e ≠ 0 ∧
      U = (range U.card).image (fun i : ℕ => u + (i : ZMod p) * e) ∧
      V = (range V.card).image (fun i : ℕ => v + (i : ZMod p) * e)

open Classical in
/-- **Integer `3k − 4` theorem, diameter part** (cited; w4.tex `lem:integer`, Bardaji–Grynkiewicz
Theorem A(i), with the paper's correction `δ = 1` iff `V` is a translate of `U`). -/
def IntDiamHyp : Prop :=
  ∀ (U V : Finset ℤ) (hU : U.Nonempty) (hV : V.Nonempty),
    (U - U + (V - V)).gcd id = 1 →
    V.max' hV - V.min' hV ≤ U.max' hU - U.min' hU →
    ((U + V).card : ℤ) ≤ U.card + V.card + min (U.card : ℤ) V.card - 3 -
      (if ∃ t : ℤ, V = U.image (· + t) then 1 else 0) →
    U.max' hU - U.min' hU ≤ (U + V).card - V.card

/-- The pair hypotheses (eq. `(pairhyp)`, symmetric form). -/
def PairHyp (X Y : Finset (ZMod p)) : Prop :=
  4 ≤ X.card ∧ 4 ≤ Y.card ∧ (X + Y).card + 2 ≤ p ∧
    ((X + Y).card : ℤ) ≤ X.card + Y.card + min (X.card : ℤ) Y.card - 3 ∧
    (IsTranslate X Y → ((X + Y).card : ℤ) ≤ X.card + Y.card + min (X.card : ℤ) Y.card - 4)

theorem isTranslate_symm {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : IsTranslate Y X := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨-t, ?_⟩
  rw [image_image]
  conv_lhs => rw [← image_id (s := Y)]
  congr 1
  funext y
  simp

theorem PairHyp.symm {X Y : Finset (ZMod p)} (h : PairHyp X Y) : PairHyp Y X := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h1, by rw [add_comm Y X]; omega, ?_, fun ht => ?_⟩
  · rw [add_comm Y X, min_comm]; linarith
  · have := h5 (isTranslate_symm ht)
    rw [add_comm Y X, min_comm]; linarith

/-- `X + Y` misses `-Z` for a zero-avoiding trio. -/
theorem card_add_le_of_avoids {X Y Z : Finset (ZMod p)} (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x + y + z ≠ 0) :
    (X + Y).card + Z.card ≤ p := by
  have hd : Disjoint (X + Y) (Z.image (fun z => -z)) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
    obtain ⟨z, hz, hze⟩ := mem_image.1 hw'
    exact h x hx y hy z hz (by rw [← hze]; ring)
  have h1 := card_union_of_disjoint hd
  rw [card_image_of_injective _ neg_injective] at h1
  have h2 : ((X + Y) ∪ Z.image (fun z => -z)).card ≤ p := by
    have := card_le_univ ((X + Y) ∪ Z.image (fun z => -z))
    rwa [ZMod.card] at this
  omega

/-- Eq. `(pairhyp)` for the pair `(B, C)` of an extremal failure with `r ≥ 1`. -/
theorem pairHyp_of {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C) :
    PairHyp B C := by
  obtain ⟨⟨hA, hB, hC, hav, hcA, hcB, hcC⟩, -⟩ := h.bad
  have hsum : (B + C).card + A.card ≤ p :=
    card_add_le_of_avoids (fun b hb c hc a ha => by
      have := hav a ha b hb c hc; rwa [show b + c + a = a + b + c by ring])
  have hdB : 0 ≤ delta (trioR A B C) B A C := by unfold delta; split_ifs <;> norm_num
  have hdC : 0 ≤ delta (trioR A B C) C A B := by unfold delta; split_ifs <;> norm_num
  have hdA : 0 ≤ delta (trioR A B C) A B C := by unfold delta; split_ifs <;> norm_num
  have hR : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  refine ⟨by omega, by omega, by omega, ?_, fun ht => ?_⟩
  · rcases le_total (B.card : ℤ) C.card with hle | hle
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hle]; omega
  · have h1 : delta (trioR A B C) B A C = 1 := by
      unfold delta; rw [if_pos (Or.inl ⟨by omega, Or.inr ht⟩)]
    have h2 : delta (trioR A B C) C A B = 1 := by
      unfold delta; rw [if_pos (Or.inl ⟨by omega, Or.inr (isTranslate_symm ht)⟩)]
    rcases le_total (B.card : ℤ) C.card with hle | hle
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hle]; omega

/-- A nonempty proper subset of `ℤ/p` has no nonzero period. -/
theorem period_false {S : Finset (ZMod p)} (hS : S.Nonempty) (hcard : S.card < p) {d : ZMod p}
    (hd : d ≠ 0) (h : ∀ x ∈ S, x + d ∈ S) : False := by
  obtain ⟨s, hs⟩ := hS
  have hk : ∀ k : ℕ, s + (k : ZMod p) * d ∈ S := by
    intro k
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      have := h _ ih
      rwa [show s + (k : ZMod p) * d + d = s + ((k + 1 : ℕ) : ZMod p) * d by push_cast; ring] at this
  have hall : S = univ := by
    ext x
    simp only [mem_univ, iff_true]
    have := hk ((x - s) * d⁻¹).val
    rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one, add_sub_cancel] at this
  rw [hall, card_univ, ZMod.card] at hcard
  exact lt_irrefl _ hcard

end BridgePlan.Finite
