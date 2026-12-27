import P.Bridge.HalfB.PopB

/-!
# Block `HalfB`: Lemma w8b-populated, step (3) (small deficits of `Y` and `Z`)

w8b-s4.tex, Lemma w8b-populated (3). For `v ∈ H_A` (`A ∈ {Y, Z}`) with `v ≤ n/2`, the sums `v + v'`,
`v' ∈ H_X ∩ [0, h_X]`, above `D_B + b` (`B` the third set) are distinct holes of `B` counted by `a_B`; as
`H_X` contains all but `O(ζ)` of `[0, h_X]` and `D_B = h_X + O(ζ)`, this forces `v ≤ 21ζ` once
`h_X ≥ 15ζ`.
-/

open Finset

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

/-- Two high deficits of two sides give a non-element of the third. -/
theorem H_hole2 {n : ℤ} {X A B : Fin 3} (hXA : X ≠ A) (hXB : X ≠ B) (hAB : A ≠ B) {v w : ℤ}
    (hv : v ∈ K.H n X) (hw : w ∈ K.H n A) : v + w - K.m B ∉ K.S B := by
  intro hs
  rcases others hXB.symm hXA hAB.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hv; rw [h2] at hw
    exact K.highsum_hole B hv hw hs (by ring)
  · rw [h1] at hv; rw [h2] at hw
    exact K.highsum_hole B hw hv hs (by ring)

/-- **Lemma w8b-populated (3)**, finite form. -/
theorem deficit_small {n ζ : ℤ} {X A B : Fin 3} (hXA : X ≠ A) (hXB : X ≠ B) (hAB : A ≠ B)
    (hD : K.D B ≤ K.h n X + 3 * ζ - 3) (hb : K.bq ≤ 3 * ζ) (haB : K.aH n B ≤ 3 * ζ - 2)
    (hmiss : (((Icc 0 (K.h n X)) \ K.H n X).card : ℤ) ≤ 12 * ζ + 1) (hhX : 15 * ζ ≤ K.h n X)
    (hhn : 2 * K.h n X ≤ n) {v : ℤ} (hv : v ∈ K.H n A) (hvn : 2 * v ≤ n) : v ≤ 21 * ζ := by
  classical
  have hv0 := H_nonneg hv
  set lo := max 0 (K.D B + K.bq - v + 1)
  set I := (Icc lo (K.h n X)).filter (· ∈ K.H n X)
  -- `I` injects into the holes counted by `a_B`
  have hinj : (I.card : ℤ) ≤ K.aH n B := by
    unfold aH
    have : I.card ≤ ((Icc (max K.q (-1) + 1) (n - K.m B)) \ K.S B).card := by
      apply card_le_card_of_injOn (fun v' => v' + v - K.m B)
      · intro v' hv'
        obtain ⟨hv'1, hv'H⟩ := mem_filter.1 (mem_coe.1 hv')
        rw [mem_Icc] at hv'1
        have h2 : K.D B + K.bq - v + 1 ≤ lo := le_max_right _ _
        have hkey : max K.q (-1) ≤ K.q + K.bq :=
          max_le (by linarith [K.bq_nonneg]) (by have : -1 - K.q ≤ K.bq := le_max_left _ _; linarith)
        have hm : K.m B = K.D B - K.q := rfl
        simp only [mem_coe, mem_sdiff, mem_Icc]
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [show v' + v - K.m B = v' + v - K.m B from rfl]
        exact K.H_hole2 hXA hXB hAB hv'H hv
      · intro a _ b _ e; simp only at e; linarith
    exact_mod_cast this
  -- `I` is most of `[lo, h_X]`
  have hcov : Icc lo (K.h n X) ⊆ I ∪ ((Icc 0 (K.h n X)) \ K.H n X) := by
    intro w hw
    have := le_max_left 0 (K.D B + K.bq - v + 1)
    rw [mem_Icc] at hw
    by_cases hwH : w ∈ K.H n X
    · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 hw, hwH⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, hw.2⟩, hwH⟩)
  have c1 := (card_le_card hcov).trans (card_union_le _ _)
  rw [Int.card_Icc] at c1
  have c1' : ((K.h n X + 1 - lo).toNat : ℤ) ≤ I.card + ((Icc 0 (K.h n X)) \ K.H n X).card := by
    exact_mod_cast c1
  have hlo := le_max_left 0 (K.D B + K.bq - v + 1)
  have hlo' := le_max_right 0 (K.D B + K.bq - v + 1)
  have e : K.h n X + 1 - lo ≤ ((K.h n X + 1 - lo).toNat : ℤ) := Int.self_le_toNat _
  -- the two cases of `lo`
  rcases max_choice 0 (K.D B + K.bq - v + 1) with h | h
  · have hl : lo = 0 := h
    linarith
  · have hl : lo = K.D B + K.bq - v + 1 := h
    linarith

end BridgePlan.HalfB.Config
