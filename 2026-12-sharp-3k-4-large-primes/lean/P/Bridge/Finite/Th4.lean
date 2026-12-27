import P.Bridge.Finite.Th3

/-!
# THRESHOLD: equal diameters (`d = 1`), Steps 1–2 of `thm:minimum`

For a rigid normalized lift of loss `e ≥ 2` with `l = m`, `a ≤ b` and `a ≥ R' = r + e + 2`
(`SE.eq_count`): with `Λ = P ∪ Q` every class of `Λ` has two representatives in `T` and `0` has
three, so `|D| + β ≤ a + b + r + e − |Λ| − 1`. If `|Λ| = R' − 1`, then `P = Q`, `A = B` and
`a = R'` (the translate case, `lem:identical`). Otherwise Prop Q (`κ = R' − 1`) excludes
`|D| ≤ m − 2` (a height modulo a divisor of `m`), and the counts force `A = B`, `a = R' + 1`,
`b = c = a`, `m = 2a − 2`, `|D| = m − 1`, `p = 2m − e + 1` and `β = 0`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

namespace SE

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m e : ℤ}

set_option maxHeartbeats 1600000 in
/-- **The counts at equal diameters.** -/
theorem eq_count (hK : KneserRes) (hKem : KempermanHyp) (h : SE X Y Z A B m m e)
    (hab : X.card ≤ Y.card) (he2 : 2 ≤ e) (hR : trioR X Y Z + e + 2 ≤ X.card)
    (hRig : Rigid A B) :
    (A = B ∧ (X.card : ℤ) = trioR X Y Z + e + 2) ∨
    (A = B ∧ (X.card : ℤ) = trioR X Y Z + e + 3 ∧ Y.card = X.card ∧ Z.card = X.card ∧
      m = 2 * X.card - 2 ∧ (p : ℤ) = 2 * m - e + 1 ∧
      ((resid (A + B) m).card : ℤ) = m - 1 ∧ betaR (A + B) m (resid A m) = 0 ∧
      ((A + B).card : ℤ) = 3 * X.card - 3) := by
  have hr1 := h.hr
  have hsz := h.sizes
  have hT := h.T_le
  have hel := h.e_le (by omega)
  have hp := h.hp
  have hZY := h.hZY
  have hcA := h.cA; have hcB := h.cB
  set r := trioR X Y Z with hr
  have hm : 0 < m := by
    have hsub : A ⊆ Icc 0 m := fun x hx => mem_Icc.2 (h.bA x hx)
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  set P := resid A m with hP
  set Q := resid B m with hQ
  have hPc : (P.card : ℤ) = X.card - 1 := by
    rw [hP, card_resid_ends hm h.bA h.h0A h.hlA, hcA]
  have hQc : (Q.card : ℤ) = Y.card - 1 := by
    rw [hQ, card_resid_ends hm h.bB h.h0B h.hmB, hcB]
  set Λ := P ∪ Q with hΛ
  have hΛP : (P.card : ℤ) ≤ Λ.card := by exact_mod_cast card_le_card subset_union_left
  have hΛQ : (Q.card : ℤ) ≤ Λ.card := by exact_mod_cast card_le_card subset_union_right
  have hΛeq : ∀ S ⊆ Λ, (S.card : ℤ) = Λ.card → S = Λ := fun S hS hc =>
    eq_of_subset_of_card_le hS (by omega)
  have hAB_of : P = Q → A = B := fun he => eq_of_resid_eq hm h.bA h.bB h.h0A h.hlA h.h0B h.hmB he
  -- the count
  have hΛD : Λ ⊆ resid (A + B) m := by
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
      exact mem_resid.2 ⟨x + 0, add_mem_add hx h.h0B, by simp⟩
    · obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
      exact mem_resid.2 ⟨0 + y, add_mem_add h.h0A hy, by simp⟩
  have two : ∀ s ∈ Λ, 2 ≤ (fib (A + B) m s).card := by
    intro s hs
    obtain ⟨u, hu, w, hw, hne, e1, e2⟩ : ∃ u ∈ A + B, ∃ w ∈ A + B, u ≠ w ∧ u % m = s ∧ w % m = s := by
      rcases mem_union.1 hs with hs | hs
      · obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
        exact ⟨x + 0, add_mem_add hx h.h0B, x + m, add_mem_add hx h.hmB, by omega, by simp,
          by simp⟩
      · obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
        exact ⟨0 + y, add_mem_add h.h0A hy, m + y, add_mem_add h.hlA hy, by omega, by simp,
          by simp⟩
    have := card_le_card (show ({u, w} : Finset ℤ) ⊆ fib (A + B) m s by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      unfold fib; rw [mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨hu, e1⟩
      · exact ⟨hw, e2⟩)
    rwa [card_pair hne] at this
  have h0Λ : (0 : ℤ) ∈ Λ := mem_union_left _ (mem_resid.2 ⟨0, h.h0A, by simp⟩)
  have three : ∀ s ∈ ({0} : Finset ℤ), 3 ≤ (fib (A + B) m s).card := by
    intro s hs
    rw [mem_singleton.1 hs]
    have := card_le_card (show ({0, m, m + m} : Finset ℤ) ⊆ fib (A + B) m 0 by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      unfold fib; rw [mem_filter]
      rcases hz with rfl | rfl | rfl
      · exact ⟨by simpa using add_mem_add h.h0A h.h0B, by simp⟩
      · exact ⟨by simpa using add_mem_add h.hlA h.h0B, by simp⟩
      · exact ⟨add_mem_add h.hlA h.hmB, by simp⟩)
    rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
    exact this
  have hcnt := card_ge_fibers (A + B) m Λ {0} hΛD two (singleton_subset_iff.2 h0Λ) three
  simp only [card_singleton, Nat.cast_one] at hcnt
  have hβ := betaR_nonneg' (A + B) m Λ
  have hDm : ((resid (A + B) m).card : ℤ) ≤ m := by
    have hsub : resid (A + B) m ⊆ Ico 0 m := fun s hs => mem_Ico.2 (resid_bd hm hs)
    have := card_le_card hsub
    rw [Int.card_Ico] at this
    omega
  by_cases hΛs : (Λ.card : ℤ) ≤ r + e + 1
  · left
    have e1 := hΛeq P subset_union_left (by omega)
    have e2 := hΛeq Q subset_union_right (by omega)
    exact ⟨hAB_of (e1.trans e2.symm), by omega⟩
  right
  have hD1 : m - 1 ≤ ((resid (A + B) m).card : ℤ) := by
    by_contra hc
    obtain ⟨k, hkm, hH⟩ := propQ_proof hK hKem (quotLemma_proof hK) (twoSing_proof hK) m A B
      (r + e + 1) (by omega) (mem_resid.2 ⟨0, h.h0A, by simp⟩) (mem_resid.2 ⟨0, h.h0B, by simp⟩)
      (by have : (2 : ℤ) ≤ P.card := by omega
          exact_mod_cast this)
      (by have : (2 : ℤ) ≤ Q.card := by omega
          exact_mod_cast this)
      (gen_of_gcd h.hgcd) (by show r + e + 1 ≤ (P.card : ℤ); omega)
      (by show r + e + 1 ≤ (Q.card : ℤ); omega) (by show r + e + 1 + 1 ≤ (Λ.card : ℤ); omega)
      (by show ((resid (A + B) m).card : ℤ) + betaR (A + B) m Λ ≤
            P.card + Q.card - 1 - (Λ.card - (r + e + 1) - 1)
          omega) (by omega)
    exact lemmaNoHeight m A B k hm h.h0A h.hlA hkm hRig hH
  have ha3 : (X.card : ℤ) = r + e + 3 := by omega
  have hΛa : (Λ.card : ℤ) = P.card := by omega
  have e1 := hΛeq P subset_union_left hΛa.symm
  have hQP : (Q.card : ℤ) = P.card := by omega
  have e2 := hΛeq Q subset_union_right (by omega)
  have hAB := hAB_of (e1.trans e2.symm)
  have hβ0 : betaR (A + B) m P = 0 := by
    have : betaR (A + B) m Λ = 0 := by omega
    rwa [← e1] at this
  refine ⟨hAB, ha3, by exact_mod_cast (show (Y.card : ℤ) = X.card by omega),
    by exact_mod_cast (show (Z.card : ℤ) = X.card by omega), by omega, by omega, by omega, hβ0,
    by omega⟩

end SE

end BridgePlan.Finite
