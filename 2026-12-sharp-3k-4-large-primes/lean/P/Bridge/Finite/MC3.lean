import P.Bridge.Finite.MC2

/-!
# The missing class: all choices outer (w4.tex l.738–754)

If every choice is outer, `Z ⊆ Y − q − m`, so `Z` is a translate of `Y` (`MC.outer_translate`), and
the corrections give `|Y| ≥ R + 2` (`MC.outer_size`, Lemma `lem:wraptranslate`: the second correction
for `r ≥ 2`, `p = 15` for `r = 1`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

namespace MC

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m : ℤ} (h : MC X Y Z A B m)
include h

/-- Residues of `B` in `[1, m − 1]` are elements of `B`. -/
theorem memB {y : ℤ} (hyQ : y ∈ resid B m) (hy1 : 1 ≤ y) (hym : y < m) : y ∈ B := by
  obtain ⟨b, hb, eb⟩ := mem_resid.1 hyQ
  have hbb := h.wd.hB b hb
  by_cases hbm : b = m
  · rw [hbm, Int.emod_self] at eb; omega
  · rw [Int.emod_eq_of_lt hbb.1 (by omega)] at eb; rw [← eb]; exact hb

/-- **All outer: `Z` is a translate of `Y`.** -/
theorem outer_translate {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m)
    (hout : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∉ A + B) :
    Z = Y.image (· + (-(q : ZMod p) - m)) := by
  have hYmem : ∀ b ∈ B, (b : ZMod p) ∈ Y := fun b hb => by
    rw [← h.hB.1]; exact mem_image_of_mem _ hb
  have hsub : Z ⊆ Y.image (· + (-(q : ZMod p) - m)) := by
    intro z hz
    rw [mem_image]
    rcases h.zcases hq0 hqm hqD hDall hz with rfl | rfl | ⟨y, hyB, hy1, hym, hc⟩
    · exact ⟨(m : ZMod p), by exact_mod_cast hYmem m h.wd.hmB, by ring⟩
    · exact ⟨0, by exact_mod_cast hYmem 0 h.wd.h0B, by ring⟩
    · rcases hc with ⟨-, rfl⟩ | ⟨hin, -⟩ | ⟨hin, -⟩
      · exact ⟨(y : ZMod p), hYmem y (h.memB hyB hy1 hym), by ring⟩
      · exact absurd hin (hout y hyB hy1)
      · exact absurd hin (hout y hyB hy1)
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_image_of_injective _ (add_left_injective _), h.hZc]

/-- **`|Y| ≥ R + 2`** when `Z` is a translate of `Y` (`lem:wraptranslate`). -/
theorem outer_size (hT : IsTranslate Z Y) : trioR X Y Z + 5 ≤ (Y.card : ℤ) := by
  obtain ⟨⟨-, -, -, -, hcX, hcY, -⟩, -⟩ := h.ext.bad
  have hr := h.hr
  have hYZ : IsTranslate Y Z := isTranslate_symm hT
  have hdY : delta (trioR X Y Z) Y X Z = 1 := by
    unfold delta; rw [if_pos (Or.inl ⟨by omega, Or.inr hYZ⟩)]
  have haE := h.haE
  by_contra hcon
  have hY4 : (Y.card : ℤ) = trioR X Y Z + 4 := by omega
  rcases lt_or_ge (trioR X Y Z) 2 with hr2 | hr2
  · -- `r = 1`: `p = 15`
    have hr1 : trioR X Y Z = 1 := by omega
    have e : (p : ℤ) = X.card + Y.card + Z.card + trioR X Y Z := by unfold trioR; ring
    have hZ := h.hZc
    have hp15 : (p : ℤ) = 15 := by rw [e, hZ]; push_cast; omega
    have hp15' : p = 15 := by exact_mod_cast hp15
    have := (Fact.out : p.Prime)
    rw [hp15'] at this
    exact absurd this (by norm_num)
  · have hdX : delta (trioR X Y Z) X Y Z = 1 := by
      unfold delta
      rw [if_pos (Or.inr ⟨hr2, hYZ, hY4, by rw [h.hZc]; exact hY4⟩)]
    omega

end MC

end BridgePlan.Finite
