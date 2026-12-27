import P.Bridge.Finite.E0P2
import P.Bridge.Finite.LPQ5

/-!
# Prop E0 (a): the periodic sum, type (IV) of the images: cost, nested images (w4b l.795–802)

In type (IV), `K = u' + v'` and every class of `W` has two representations `(X₁, Y₁)`, `(X₂, Y₂)` with
`X₁ ≠ X₂`, `Y₁ ≠ Y₂`; their missing points add up to at most `i + j`, so a class of `W` outside
`U ∪ V` costs at least `h − 1 − (i + j)/2` (`EP.cost`; summed in `EP.cost_sum`). Nested images:
`v' − 1 ≥ 2` such classes force `h ≤ 2`, and `h = 2` (so `v' ≥ 6`, `i + j ≤ 1`) is impossible.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace EP

variable {n K : ℤ} {A B : Finset ℤ} (h : EP n A B K)
include h

/-- Type (IV) of the images. -/
def IV (n K : ℤ) (A B : Finset ℤ) : Prop :=
  ∀ x ∈ resid A K, ∀ y ∈ resid B K,
    ∃ x' ∈ resid A K, ∃ y' ∈ resid B K, x' ≠ x ∧ (x' + y') % K = (x + y) % K

theorem mem_W {c : ℤ} (hc : c ∈ resid (A + B) K) :
    ∃ X ∈ resid A K, ∃ Y ∈ resid B K, (X + Y) % K = c := by
  rw [h.W_eq] at hc
  obtain ⟨t, ht, rfl⟩ := mem_resid.1 hc
  obtain ⟨X, hX, Y, hY, rfl⟩ := mem_add.1 ht
  exact ⟨X, hX, Y, hY, rfl⟩

theorem W_mem {X Y : ℤ} (hX : X ∈ resid A K) (hY : Y ∈ resid B K) :
    (X + Y) % K ∈ resid (A + B) K := by
  rw [h.W_eq]; exact mem_resid.2 ⟨X + Y, add_mem_add hX hY, rfl⟩

/-- Two missing-point counts in distinct classes of `P`. -/
theorem defP2 {X X' : ℤ} (hX : X ∈ resid A K) (hX' : X' ∈ resid A K) (hne : X ≠ X') :
    (n / K - ((resid A n).filter (fun x => x % K = X)).card) +
      (n / K - ((resid A n).filter (fun x => x % K = X')).card) ≤
      (n / K) * (resid A K).card - (resid A n).card := by
  have := def_le2 (Xs := resid A n) h.Kpos h.hKd h.npos (fun x hx => resid_bd h.npos hx)
    (c := X) (c' := X') (by rw [h.residAK]; exact hX) (by rw [h.residAK]; exact hX') hne
  rwa [h.residAK] at this

theorem defQ2 {Y Y' : ℤ} (hY : Y ∈ resid B K) (hY' : Y' ∈ resid B K) (hne : Y ≠ Y') :
    (n / K - ((resid B n).filter (fun x => x % K = Y)).card) +
      (n / K - ((resid B n).filter (fun x => x % K = Y')).card) ≤
      (n / K) * (resid B K).card - (resid B n).card := by
  have := def_le2 (Xs := resid B n) h.Kpos h.hKd h.npos (fun x hx => resid_bd h.npos hx)
    (c := Y) (c' := Y') (by rw [h.residBK]; exact hY) (by rw [h.residBK]; exact hY') hne
  rwa [h.residBK] at this

/-- The cost of a class of `W` outside `U ∪ V`, type (IV). -/
theorem cost (hIV : IV n K A B) {c : ℤ} (hc : c ∈ resid (A + B) K) :
    2 * (n / K) - 2 - (((n / K) * (resid A K).card - (resid A n).card) +
      ((n / K) * (resid B K).card - (resid B n).card)) ≤
      2 * ((((A + B).filter (fun t => t % K = c)).card : ℤ) - n / K) := by
  have hK0 := h.Kpos
  obtain ⟨X, hX, Y, hY, rfl⟩ := h.mem_W hc
  obtain ⟨X', hX', Y', hY', hne, e⟩ := hIV X hX Y hY
  have hneY : Y' ≠ Y := by
    intro hYY; rw [hYY] at e
    have : X' % K = X % K := by
      have := Int.ModEq.add_right_cancel' Y (show X' + Y ≡ X + Y [ZMOD K] from e); exact this
    rw [Int.emod_eq_of_lt (resid_bd hK0 hX').1 (resid_bd hK0 hX').2,
      Int.emod_eq_of_lt (resid_bd hK0 hX).1 (resid_bd hK0 hX).2] at this
    exact hne this
  have f1 := fibreT (n := n) h.hKd hX hY
  have f2 := fibreT (n := n) h.hKd hX' hY'
  rw [e] at f2
  have d1 := h.defP2 hX hX' (Ne.symm hne)
  have d2 := h.defQ2 hY hY' (Ne.symm hneY)
  omega

/-- The costs summed over a set of classes of `W` outside `U ∪ V`. -/
theorem cost_sum (hIV : IV n K A B) (C : Finset ℤ) (hCW : C ⊆ resid (A + B) K)
    (hCU : ∀ c ∈ C, c ∉ resid A K) (hCV : ∀ c ∈ C, c ∉ resid B K) :
    (C.card : ℤ) * (2 * (n / K) - 2 - (((n / K) * (resid A K).card - (resid A n).card) +
      ((n / K) * (resid B K).card - (resid B n).card))) ≤
      2 * betaR (A + B) n (resid A n ∪ resid B n) := by
  have hK0 := h.Kpos
  have hb := beta_ge (A + B) (resid A n ∪ resid B n) C h.npos hK0 h.hKd
    (fun c hc => resid_bd hK0 (hCW hc))
    (fun c hc s hs e => by
      rcases mem_union.1 hs with hs | hs
      · apply hCU c hc; rw [← e, ← h.residAK]; exact mem_resid.2 ⟨s, hs, rfl⟩
      · apply hCV c hc; rw [← e, ← h.residBK]; exact mem_resid.2 ⟨s, hs, rfl⟩)
  have := sum_le_sum (s := C) (fun c hc => h.cost hIV (hCW hc))
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at this
  linarith

set_option maxHeartbeats 1600000 in
/-- Nested images, `V ⊆ U`, are impossible in type (IV). -/
theorem nestedVU (hK : KneserRes) (hIV : IV n K A B) (hv3 : 3 ≤ (resid B K).card)
    (hVU : resid B K ⊆ resid A K) : False := by
  obtain ⟨hW, hij, hbud⟩ := h.sizes hK
  have hAU := h.AU; have hBV := h.BV; have hh2 := h.h2
  have hβ0 := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  have hkk := h.ed.hk; have huv := h.ed.huv; have hu := h.ed.hu
  set C := resid (A + B) K \ resid A K
  have hC := h.cost_sum hIV C sdiff_subset (fun c hc => (mem_sdiff.1 hc).2)
    (fun c hc h' => (mem_sdiff.1 hc).2 (hVU h'))
  have hCc : ((resid B K).card : ℤ) - 1 ≤ C.card := by
    have e1 := card_sdiff_add_card_inter (resid (A + B) K) (resid A K)
    have e2 := card_le_card (show resid (A + B) K ∩ resid A K ⊆ resid A K from inter_subset_right)
    have e3 : ((C.card : ℕ) : ℤ) + ((resid (A + B) K ∩ resid A K).card : ℕ) =
        (resid (A + B) K).card := by exact_mod_cast e1
    have e4 : (((resid (A + B) K ∩ resid A K).card : ℕ) : ℤ) ≤ (resid A K).card := by
      exact_mod_cast e2
    omega
  set hh := n / K
  set s := (hh * (resid A K).card - (resid A n).card) + (hh * (resid B K).card - (resid B n).card)
  have hs0 : 0 ≤ s := by
    have : ((resid A n).card : ℤ) ≤ hh * (resid A K).card := hAU
    have : ((resid B n).card : ℤ) ≤ hh * (resid B K).card := hBV
    omega
  have hpos : 0 ≤ 2 * hh - 2 - s := by omega
  have hm := mul_le_mul_of_nonneg_right hCc hpos
  by_cases h3 : 3 ≤ hh
  · have : 2 * (2 * hh - 2 - s) ≤ ((resid B K).card - 1) * (2 * hh - 2 - s) :=
      mul_le_mul_of_nonneg_right (by omega) hpos
    nlinarith
  · have hh2' : hh = 2 := by omega
    have hv6 : 6 ≤ ((resid B K).card : ℤ) := by
      have : ((resid B n).card : ℤ) ≤ 2 * (resid B K).card := by rw [← hh2']; exact hBV
      omega
    have : 5 * (2 * hh - 2 - s) ≤ ((resid B K).card - 1) * (2 * hh - 2 - s) :=
      mul_le_mul_of_nonneg_right (by omega) hpos
    nlinarith

set_option maxHeartbeats 1600000 in
/-- Nested images, `U ⊆ V`, are impossible in type (IV). -/
theorem nestedUV (hK : KneserRes) (hIV : IV n K A B) (hu3 : 3 ≤ (resid A K).card)
    (hUV : resid A K ⊆ resid B K) : False := by
  obtain ⟨hW, hij, hbud⟩ := h.sizes hK
  have hAU := h.AU; have hBV := h.BV; have hh2 := h.h2
  have hβ0 := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  have hkk := h.ed.hk; have huv := h.ed.huv; have hu := h.ed.hu
  set C := resid (A + B) K \ resid B K
  have hC := h.cost_sum hIV C sdiff_subset (fun c hc h' => (mem_sdiff.1 hc).2 (hUV h'))
    (fun c hc => (mem_sdiff.1 hc).2)
  have hCc : ((resid A K).card : ℤ) - 1 ≤ C.card := by
    have e1 := card_sdiff_add_card_inter (resid (A + B) K) (resid B K)
    have e2 := card_le_card (show resid (A + B) K ∩ resid B K ⊆ resid B K from inter_subset_right)
    have e3 : ((C.card : ℕ) : ℤ) + ((resid (A + B) K ∩ resid B K).card : ℕ) =
        (resid (A + B) K).card := by exact_mod_cast e1
    have e4 : (((resid (A + B) K ∩ resid B K).card : ℕ) : ℤ) ≤ (resid B K).card := by
      exact_mod_cast e2
    omega
  set hh := n / K
  set s := (hh * (resid A K).card - (resid A n).card) + (hh * (resid B K).card - (resid B n).card)
  have hs0 : 0 ≤ s := by
    have : ((resid A n).card : ℤ) ≤ hh * (resid A K).card := hAU
    have : ((resid B n).card : ℤ) ≤ hh * (resid B K).card := hBV
    omega
  have hpos : 0 ≤ 2 * hh - 2 - s := by omega
  have hm := mul_le_mul_of_nonneg_right hCc hpos
  by_cases h3 : 3 ≤ hh
  · have : 2 * (2 * hh - 2 - s) ≤ ((resid A K).card - 1) * (2 * hh - 2 - s) :=
      mul_le_mul_of_nonneg_right (by omega) hpos
    nlinarith
  · have hh2' : hh = 2 := by omega
    have hu6 : 6 ≤ ((resid A K).card : ℤ) := by
      have : ((resid A n).card : ℤ) ≤ 2 * (resid A K).card := by rw [← hh2']; exact hAU
      omega
    have : 5 * (2 * hh - 2 - s) ≤ ((resid A K).card - 1) * (2 * hh - 2 - s) :=
      mul_le_mul_of_nonneg_right (by omega) hpos
    nlinarith

end EP

end BridgePlan.Finite
