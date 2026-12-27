import P.Bridge.Finite2.Runs3.ContactTable
import P.Bridge.Finite2.Runs3.Sym

/-!
# Rows and columns of the gap table (Lemma `w9-rowcol`)

If a row `j` of the gap table takes one value modulo `3` (`γ = 3`), the translate `S_B j + C` lies in the
residues of one gap of `W = -A` and `W` in their complement, so `diam C + diam A ≤ p - 2`, against
`diam_pair` (`row_contra`). Likewise for a column (`col_contra`).
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

section

variable {W : Finset (ZMod p)} (RW : RunLift W 3) (i₀ : ℤ)

/-- Length of the gap before run `i₀`. -/
def gapLen : ℤ := RW.S i₀ - (RW.S (i₀ - 1) + RW.L (i₀ - 1))
/-- First element of the gap before run `i₀`. -/
def gapStart : ℤ := RW.S (i₀ - 1) + RW.L (i₀ - 1)

theorem gapLen_pos : 1 ≤ gapLen RW i₀ := by
  unfold gapLen; have := RW.gap (i₀ - 1); rw [show i₀ - 1 + 1 = i₀ by ring] at this; omega

theorem gapLen_lt : gapLen RW i₀ < p := by
  unfold gapLen
  have h1 := RW.perS (i₀ - 1)
  have h2 := RW.S_le_iff.2 (show i₀ ≤ i₀ - 1 + 3 by omega)
  have := RW.pos (i₀ - 1)
  push_cast at h1; omega

/-- A point of a gap with index `≡ i₀ (mod 3)` has its residue in the gap before run `i₀`. -/
theorem mem_gapRes {v n : ℤ} (hv : v % 3 = i₀ % 3) (h1 : RW.S (v - 1) + RW.L (v - 1) ≤ n)
    (h2 : n < RW.S v) :
    (n : ZMod p) ∈ (range (gapLen RW i₀).toNat).image (fun i : ℕ => ((gapStart RW i₀ : ℤ) : ZMod p) + i) := by
  obtain ⟨q, hq⟩ : ∃ q, v = i₀ + 3 * q := ⟨(v - i₀) / 3, by omega⟩
  have hS := RW.perS_mul i₀ q
  have hS' := RW.perS_mul (i₀ - 1) q
  have hL' := RW.perL_mul (i₀ - 1) q
  simp only [Nat.cast_ofNat] at hS hS' hL'
  rw [hq, show i₀ + 3 * q - 1 = i₀ - 1 + 3 * q by ring] at h1
  rw [hq] at h2
  rw [hS', hL'] at h1
  rw [hS] at h2
  rw [mem_image]
  refine ⟨(n - p * q - gapStart RW i₀).toNat, mem_range.2 ?_, ?_⟩
  · unfold gapLen gapStart at *; omega
  · rw [show (((n - p * q - gapStart RW i₀).toNat : ℕ) : ZMod p) =
        ((n - p * q - gapStart RW i₀ : ℤ) : ZMod p) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by unfold gapStart at *; omega)]]
    push_cast; simp

/-- `W` avoids the residues of a gap. -/
theorem W_not_gapRes {w : ZMod p} (hw : w ∈ W) :
    w ∉ (range (gapLen RW i₀).toNat).image (fun i : ℕ => ((gapStart RW i₀ : ℤ) : ZMod p) + i) := by
  intro hm
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
  rw [mem_range] at hi
  have hW : (((gapStart RW i₀ + i : ℤ)) : ZMod p) ∈ W := by push_cast; exact hw
  obtain ⟨i', h1, h2⟩ := (RW.mem _).1 hW
  unfold gapLen gapStart at *
  rcases lt_or_ge i' i₀ with h | h
  · rcases lt_or_eq_of_le (show i' ≤ i₀ - 1 by omega) with h' | h'
    · have := RW.gap i'
      have := RW.S_le_iff.2 (show i' + 1 ≤ i₀ - 1 by omega)
      have := RW.pos (i₀ - 1); omega
    · subst h'; omega
  · have := RW.S_le_iff.2 h; omega

/-- `W` lies in a progression of `p - gapLen` terms. -/
theorem W_covered : CoveredBy 1 (p - gapLen RW i₀) (W.image (fun x => -x)) := by
  have hg := gapLen_pos RW i₀
  have hg' := gapLen_lt RW i₀
  refine ⟨-((gapStart RW i₀ + p - 1 : ℤ) : ZMod p), (p - gapLen RW i₀).toNat, by omega, ?_⟩
  intro x hx
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
  obtain ⟨n, h0, h1, rfl⟩ := exists_rep (p := p) (gapStart RW i₀) w
  have hn : gapStart RW i₀ + gapLen RW i₀ ≤ n := by
    by_contra hc; push Not at hc
    apply W_not_gapRes RW i₀ hw
    rw [mem_image]
    refine ⟨(n - gapStart RW i₀).toNat, mem_range.2 (by omega), ?_⟩
    rw [show (((n - gapStart RW i₀).toNat : ℕ) : ZMod p) = ((n - gapStart RW i₀ : ℤ) : ZMod p) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
    push_cast; ring
  rw [mem_image]
  refine ⟨(gapStart RW i₀ + p - 1 - n).toNat, mem_range.2 (by omega), ?_⟩
  rw [show (((gapStart RW i₀ + p - 1 - n).toNat : ℕ) : ZMod p) =
      ((gapStart RW i₀ + p - 1 - n : ℤ) : ZMod p) by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
  push_cast; ring

end

variable {A B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
  (RB : RunLift B b) (RC : RunLift C c)

theorem avoid_of_extremal (h : Extremal A B C) : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x) := by
  intro x hx y hy hm
  obtain ⟨a, ha, e⟩ := mem_image.1 hm
  exact avoids_of h a ha x hx y hy (by linear_combination -e)

/-- **A row constant modulo `3`** contradicts `diam_pair`. -/
theorem row_contra (hD : DiamPairH) (h : Extremal A B C) (j i₀ : ℤ)
    (hrow : ∀ l : ℤ, gtab RW RB RC (by norm_num) j l % 3 = i₀ % 3) : False := by
  have hav := avoid_of_extremal h
  have hg := gapLen_pos RW i₀
  have hg' := gapLen_lt RW i₀
  -- `C` is covered by `g` terms
  have hC : CoveredBy 1 (gapLen RW i₀) C := by
    refine ⟨((gapStart RW i₀ : ℤ) : ZMod p) - ((RB.S j : ℤ) : ZMod p), (gapLen RW i₀).toNat,
      by omega, ?_⟩
    intro z hz
    obtain ⟨n, -, -, rfl⟩ := exists_rep (p := p) 0 z
    obtain ⟨l, h1, h2⟩ := (RC.mem n).1 hz
    have hlo := gtab_lo RW RB RC (by norm_num) hav j l
    have hhi := gtab_hi RW RB RC (by norm_num) hav j l
    have hpB := RB.pos j
    have hm := mem_gapRes RW i₀ (hrow l) (n := RB.S j + n) (by omega) (by omega)
    obtain ⟨i, hi, e⟩ := mem_image.1 hm
    refine mem_image.2 ⟨i, hi, ?_⟩
    push_cast at e ⊢
    linear_combination e
  have h1 : DiamLE 1 C (gapLen RW i₀ - 1).toNat := by
    unfold DiamLE; exact coveredBy_mono hC le_rfl (by omega)
  have h2 : DiamLE 1 A (p - gapLen RW i₀ - 1).toNat := by
    unfold DiamLE
    have := W_covered RW i₀
    have hAA : A ⊆ (A.image (fun x => -x)).image (fun x => -x) := by
      intro a ha; simp only [mem_image]; exact ⟨-a, ⟨a, ha, rfl⟩, neg_neg a⟩
    exact coveredBy_mono this hAA (by omega)
  have := hD p B C A h.swap12.swap23 1 one_ne_zero _ _ h1 h2
  omega

/-- **A column constant modulo `3`** contradicts `diam_pair`. -/
theorem col_contra (hD : DiamPairH) (h : Extremal A B C) (l i₀ : ℤ)
    (hcol : ∀ j : ℤ, gtab RW RB RC (by norm_num) j l % 3 = i₀ % 3) : False := by
  have hav := avoid_of_extremal h
  have hav' : ∀ x ∈ C, ∀ y ∈ B, x + y ∉ A.image (fun x => -x) := fun x hx y hy => by
    rw [add_comm]; exact hav y hy x hx
  refine row_contra RW RC RB hD h.swap23 l i₀ fun j => ?_
  rw [gtab_swap]
  exact hcol j

end BridgePlan.Finite2
