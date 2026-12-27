import P.Bridge.Finite.E0P3
import P.Bridge.Finite.E0A2

/-!
# Prop E0 (a): the periodic sum, type (IV), non-nested images (w4b l.802–825), lemmas

`EP.sepA`, `EP.sepB`: the points of `P` in classes outside `V` number at most `|P ∖ Q| = λ − v`, those of
`Q` outside `U` at most `λ − u`. `EP.one_out`: with the budget, `U ∖ V` and `V ∖ U` have at most one
class each. `EP.kk_close`: when `h = 2`, `β = 0` and the classes of `K = U ∩ V` are full on both
sides, `K + K ⊆ U ∪ V`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace EP

variable {n K : ℤ} {A B : Finset ℤ} (h : EP n A B K)
include h

theorem defP {X : ℤ} (hX : X ∈ resid A K) :
    n / K - ((resid A n).filter (fun x => x % K = X)).card ≤
      (n / K) * (resid A K).card - (resid A n).card := by
  have := def_le (Xs := resid A n) h.Kpos h.hKd h.npos (fun x hx => resid_bd h.npos hx)
    (c := X) (by rw [h.residAK]; exact hX)
  rwa [h.residAK] at this

theorem defQ {Y : ℤ} (hY : Y ∈ resid B K) :
    n / K - ((resid B n).filter (fun x => x % K = Y)).card ≤
      (n / K) * (resid B K).card - (resid B n).card := by
  have := def_le (Xs := resid B n) h.Kpos h.hKd h.npos (fun x hx => resid_bd h.npos hx)
    (c := Y) (by rw [h.residBK]; exact hY)
  rwa [h.residBK] at this

theorem clP (X : ℤ) (h0 : 0 ≤ X) (h1 : X < K) :
    (((resid A n).filter (fun x => x % K = X)).card : ℤ) ≤ n / K :=
  class_le h.Kpos h.hKd h.npos (fun x hx => resid_bd h.npos hx) h0 h1

theorem clQ (Y : ℤ) (h0 : 0 ≤ Y) (h1 : Y < K) :
    (((resid B n).filter (fun x => x % K = Y)).card : ℤ) ≤ n / K :=
  class_le h.Kpos h.hKd h.npos (fun x hx => resid_bd h.npos hx) h0 h1

/-- Points of `P` in classes outside `V`. -/
theorem sepA : (((resid A n).filter (fun x => x % K ∉ resid B K)).card : ℤ) ≤
    (resid A n ∪ resid B n).card - (resid B n).card := by
  have hdisj : Disjoint (resid B n) ((resid A n).filter (fun x => x % K ∉ resid B K)) := by
    rw [disjoint_left]; intro x hxQ hxP
    apply (mem_filter.1 hxP).2; rw [← h.residBK]; exact mem_resid.2 ⟨x, hxQ, rfl⟩
  have := card_le_card (show resid B n ∪ (resid A n).filter (fun x => x % K ∉ resid B K) ⊆
    resid A n ∪ resid B n from union_subset subset_union_right
      ((filter_subset _ _).trans subset_union_left))
  rw [card_union_of_disjoint hdisj] at this
  push_cast at this ⊢; omega

/-- Points of `Q` in classes outside `U`. -/
theorem sepB : (((resid B n).filter (fun x => x % K ∉ resid A K)).card : ℤ) ≤
    (resid A n ∪ resid B n).card - (resid A n).card := by
  have hdisj : Disjoint (resid A n) ((resid B n).filter (fun x => x % K ∉ resid A K)) := by
    rw [disjoint_left]; intro x hxP hxQ
    apply (mem_filter.1 hxQ).2; rw [← h.residAK]; exact mem_resid.2 ⟨x, hxP, rfl⟩
  have := card_le_card (show resid A n ∪ (resid B n).filter (fun x => x % K ∉ resid A K) ⊆
    resid A n ∪ resid B n from union_subset subset_union_left
      ((filter_subset _ _).trans subset_union_right))
  rw [card_union_of_disjoint hdisj] at this
  push_cast at this ⊢; omega

/-- One class outside `V`. -/
theorem sepA1 {X : ℤ} (hXV : X ∉ resid B K) :
    (((resid A n).filter (fun x => x % K = X)).card : ℤ) ≤
      (resid A n ∪ resid B n).card - (resid B n).card := by
  have := card_le_card (show (resid A n).filter (fun x => x % K = X) ⊆
      (resid A n).filter (fun x => x % K ∉ resid B K) from fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h1, by rw [h2]; exact hXV⟩)
  have := h.sepA; push_cast at *; omega

theorem sepB1 {Y : ℤ} (hYU : Y ∉ resid A K) :
    (((resid B n).filter (fun x => x % K = Y)).card : ℤ) ≤
      (resid A n ∪ resid B n).card - (resid A n).card := by
  have := card_le_card (show (resid B n).filter (fun x => x % K = Y) ⊆
      (resid B n).filter (fun x => x % K ∉ resid A K) from fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h1, by rw [h2]; exact hYU⟩)
  have := h.sepB; push_cast at *; omega

/-- Two classes outside `V`. -/
theorem sepA2 {X X' : ℤ} (hXV : X ∉ resid B K) (hX'V : X' ∉ resid B K) (hne : X ≠ X') :
    (((resid A n).filter (fun x => x % K = X)).card : ℤ) +
      ((resid A n).filter (fun x => x % K = X')).card ≤
      (resid A n ∪ resid B n).card - (resid B n).card := by
  have hdisj : Disjoint ((resid A n).filter (fun x => x % K = X))
      ((resid A n).filter (fun x => x % K = X')) := by
    rw [disjoint_left]; intro x h1 h2
    exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have := card_le_card (show (resid A n).filter (fun x => x % K = X) ∪
      (resid A n).filter (fun x => x % K = X') ⊆
      (resid A n).filter (fun x => x % K ∉ resid B K) from fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨h1, by rw [h2]; exact hXV⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨h1, by rw [h2]; exact hX'V⟩)
  rw [card_union_of_disjoint hdisj] at this
  have := h.sepA; push_cast at *; omega

theorem sepB2 {Y Y' : ℤ} (hYU : Y ∉ resid A K) (hY'U : Y' ∉ resid A K) (hne : Y ≠ Y') :
    (((resid B n).filter (fun x => x % K = Y)).card : ℤ) +
      ((resid B n).filter (fun x => x % K = Y')).card ≤
      (resid A n ∪ resid B n).card - (resid A n).card := by
  have hdisj : Disjoint ((resid B n).filter (fun x => x % K = Y))
      ((resid B n).filter (fun x => x % K = Y')) := by
    rw [disjoint_left]; intro x h1 h2
    exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have := card_le_card (show (resid B n).filter (fun x => x % K = Y) ∪
      (resid B n).filter (fun x => x % K = Y') ⊆
      (resid B n).filter (fun x => x % K ∉ resid A K) from fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨h1, by rw [h2]; exact hYU⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨h1, by rw [h2]; exact hY'U⟩)
  rw [card_union_of_disjoint hdisj] at this
  have := h.sepB; push_cast at *; omega

/-- The non-nested numerics: `i ≤ 1`, `j + t ≤ 1`, `u' = v'`, `t + j = i`, one class on each side. -/
theorem one_out (hK : KneserRes) {X0 Y0 : ℤ} (hX0U : X0 ∈ resid A K) (hX0V : X0 ∉ resid B K)
    (hY0V : Y0 ∈ resid B K) (hY0U : Y0 ∉ resid A K) :
    (n / K) * (resid A K).card - (resid A n).card ≤ 1 ∧
    (resid A K).card = (resid B K).card ∧
    ((n / K) * (resid B K).card - (resid B n).card) + ((resid B n).card - (resid A n).card) =
      (n / K) * (resid A K).card - (resid A n).card ∧
    (∀ X ∈ resid A K, X ∉ resid B K → X = X0) ∧ (∀ Y ∈ resid B K, Y ∉ resid A K → Y = Y0) := by
  obtain ⟨-, hij, hbud⟩ := h.sizes hK
  have hβ0 := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  have hh2 := h.h2; have huv := h.ed.huv; have hvu := h.ed.hvu
  have hA := h.sepA1 hX0V; have hB := h.sepB1 hY0U
  have dA := h.defP hX0U; have dB := h.defQ hY0V
  have hAU := h.AU; have hBV := h.BV
  have hi1 : (n / K) * (resid A K).card - (resid A n).card ≤ 1 := by omega
  have hjt : ((n / K) * (resid B K).card - (resid B n).card) +
      ((resid B n).card - (resid A n).card) ≤ 1 := by omega
  have hd : (n / K) * (((resid B K).card : ℤ) - (resid A K).card) =
      ((n / K) * (resid B K).card - (resid B n).card) + ((resid B n).card - (resid A n).card) -
      ((n / K) * (resid A K).card - (resid A n).card) := by ring
  have hd0 : ((resid B K).card : ℤ) - (resid A K).card = 0 := by
    rcases lt_trichotomy (((resid B K).card : ℤ) - (resid A K).card) 0 with h' | h' | h'
    · have : (n / K) * (((resid B K).card : ℤ) - (resid A K).card) ≤ (n / K) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · exact h'
    · have : (n / K) * 1 ≤ (n / K) * (((resid B K).card : ℤ) - (resid A K).card) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  rw [hd0, mul_zero] at hd
  refine ⟨hi1, by omega, by omega, ?_, ?_⟩
  · intro X hX hXV
    by_contra hne
    have h2 := h.sepA2 hXV hX0V hne
    have d2 := h.defP2 hX hX0U hne
    omega
  · intro Y hY hYU
    by_contra hne
    have h2 := h.sepB2 hYU hY0U hne
    have d2 := h.defQ2 hY hY0V hne
    omega

end EP

end BridgePlan.Finite
