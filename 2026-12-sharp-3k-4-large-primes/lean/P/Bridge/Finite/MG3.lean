import P.Bridge.Finite.MG2
import P.Bridge.Finite.MC2
import P.Bridge.Finite.LQL5

/-!
# The general missing class: all inner, and outer choices on both sides of `q`

(w4.tex `thm:minimum`, Step 4.) With `p = 2m − k`, `k ≤ q ≤ m − k`:
* `MG.inner_cover`: if every choice is inner, `Z + q` lies in `[0, m − k]` modulo `p` (the points
  `0`, `−m ≡ m − k`, `y` for `y < q` and `y − 2m ≡ y − k` for `y > q`);
* `MG.inner_false0`: if moreover `A` is a full lift of `X`, the two `1`-diameters add up to
  `(m − 1) + (m − k) < p`, against `diam_pair` (`DiamPairHyp`);
* `MG.outer_sum`: an outer `x` and `y ∈ B` with `q < x + y ≤ q + m` give `x + y ∈ Q` modulo `m`
  (avoidance at `t = x + y − m`);
* `MG.outer_split_false`: if every choice is outer and `Q` meets both `[1, q)` and `(q, m)`, then
  `Q₋ = Q ∩ [0, q)` and `Q₊ ∪ {0}` form a critical pair with sum `Q`, excluded by `MG.crit_false`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

namespace MG

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m a E : ℤ} (h : MG X Y Z A B m a E)
include h

/-- `Q ⊆ D` (as `0 ∈ P`). -/
theorem Q_sub_D {y : ℤ} (hy : y ∈ resid B m) : y ∈ resid (A + B) m := by
  obtain ⟨b, hb, rfl⟩ := mem_resid.1 hy
  exact mem_resid.2 ⟨0 + b, add_mem_add h.wd.h0A hb, by simp⟩

/-- **All inner: `Z + q ⊆ [0, m − k]`.** -/
theorem inner_cover {k q : ℤ} (hk : (p : ℤ) = 2 * m - k) (hqk : k ≤ q) (hqm' : q ≤ m - k)
    (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m)
    (hin : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∈ A + B) : DiamLE 1 Z (m - k).toNat := by
  have hm := h.mpos
  have hpc : 2 * (m : ZMod p) - k = 0 := by
    have : ((2 * m - k : ℤ) : ZMod p) = 0 := by rw [← hk]; simp
    push_cast at this; exact this
  refine ⟨-(q : ZMod p), (m - k + 1).toNat, by omega, fun z hz => ?_⟩
  rw [mem_image]
  rcases h.zcases hq0 hqm hqD hDall hz with rfl | rfl | ⟨y, hyB, hy1, hym, hc⟩
  · exact ⟨0, mem_range.2 (by omega), by simp⟩
  · refine ⟨(m - k).toNat, mem_range.2 (by omega), ?_⟩
    rw [show (((m - k).toNat : ℕ) : ZMod p) = ((m - k : ℤ) : ZMod p) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
    push_cast
    linear_combination hpc
  · rcases hc with ⟨hout, -⟩ | ⟨-, hyq, rfl⟩ | ⟨-, hyq, rfl⟩
    · exact absurd (hin y hyB hy1) hout
    · refine ⟨y.toNat, mem_range.2 (by omega), ?_⟩
      rw [show ((y.toNat : ℕ) : ZMod p) = ((y : ℤ) : ZMod p) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
      ring
    · refine ⟨(y - k).toNat, mem_range.2 (by omega), ?_⟩
      rw [show (((y - k).toNat : ℕ) : ZMod p) = ((y - k : ℤ) : ZMod p) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
      push_cast
      linear_combination hpc

/-- **All inner is impossible when `A` lifts all of `X`** (`d = 0`). -/
theorem inner_false0 (hDP : DiamPairHyp p) (hXA : ∀ x ∈ X, ∃ s ∈ A, ((s : ℤ) : ZMod p) = x)
    {k q : ℤ} (hk : (p : ℤ) = 2 * m - k) (hqk : k ≤ q) (hqm' : q ≤ m - k)
    (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m)
    (hin : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∈ A + B) : False := by
  have hm := h.mpos
  have hZcov := h.inner_cover hk hqk hqm' hq0 hqm hqD hDall hin
  have hXcov : DiamLE 1 X (m - 1).toNat := by
    refine ⟨0, m.toNat, by omega, fun x hx => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hXA x hx
    have := h.wd.hA s hs
    refine mem_image.2 ⟨s.toNat, mem_range.2 (by omega), ?_⟩
    rw [show ((s.toNat : ℕ) : ZMod p) = ((s : ℤ) : ZMod p) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg this.1]]
    ring
  have := hDP Y X Z h.ext.swap12 1 one_ne_zero _ _ hXcov hZcov
  omega

/-- **Outer sums.** -/
theorem outer_sum {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m) {x y : ℤ}
    (hx1 : 1 ≤ x) (hxm : x < m) (hxo : q - x + m ∉ A + B) (hyB : y ∈ B) (h1 : q < x + y)
    (h2 : x + y ≤ q + m) : (x + y) % m ∈ resid B m := by
  have hz := h.point_outer hq0 hqm hx1 hxm hxo
  have := h.avoid hq0 hqm hqD (t := x + y - m) (by omega) (by omega) hz hyB (by push_cast; ring)
  rwa [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl m)] at this

/-- **All outer with `Q` on both sides of `q` is impossible.** -/
theorem outer_split_false (hK : KneserRes) (hKem : KempermanHyp) {q : ℤ}
    (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m)
    (hout : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∉ A + B)
    {y1 y2 : ℤ} (hy1 : y1 ∈ resid B m) (hy11 : 1 ≤ y1) (hy1q : y1 < q)
    (hy2 : y2 ∈ resid B m) (hy2q : q < y2) : False := by
  have hm := h.mpos
  set Q := resid B m with hQdef
  have hQb : ∀ y ∈ Q, 0 ≤ y ∧ y < m := fun y hy => resid_bd hm hy
  have hqQ : q ∉ Q := fun hq => hqD (h.Q_sub_D hq)
  set U' := Q.filter (· < q) with hU'
  set V' := insert (0 : ℤ) (Q.filter (q < ·)) with hV'
  have h0Q : (0 : ℤ) ∈ Q := h.wd.zeroQ
  have h0U : (0 : ℤ) ∈ U' := mem_filter.2 ⟨h0Q, by omega⟩
  have h0V : (0 : ℤ) ∈ V' := mem_insert_self _ _
  have h0n : (0 : ℤ) ∉ Q.filter (q < ·) := fun h0 => by have := (mem_filter.1 h0).2; omega
  have hU'b : ∀ x ∈ U', 0 ≤ x ∧ x < m := fun x hx => hQb x (mem_filter.1 hx).1
  have hV'b : ∀ x ∈ V', 0 ≤ x ∧ x < m := by
    intro x hx; rcases mem_insert.1 hx with rfl | hx
    · exact ⟨le_rfl, hm⟩
    · exact hQb x (mem_filter.1 hx).1
  have hid : resid (U' + V') m = Q := by
    apply Subset.antisymm
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
      obtain ⟨huQ, huq⟩ := mem_filter.1 hu
      have hub := hQb u huQ
      rcases mem_insert.1 hv with rfl | hv
      · rw [add_zero, Int.emod_eq_of_lt hub.1 hub.2]; exact huQ
      obtain ⟨hvQ, hvq⟩ := mem_filter.1 hv
      have hvb := hQb v hvQ
      by_cases hu0 : u = 0
      · rw [hu0, zero_add, Int.emod_eq_of_lt hvb.1 hvb.2]; exact hvQ
      have hu1 : 1 ≤ u := by omega
      exact h.outer_sum hq0 hqm hqD hu1 hub.2 (hout u huQ hu1) (h.memB hvQ (by omega) hvb.2)
        (by omega) (by omega)
    · intro y hy
      have hyb := hQb y hy
      rcases lt_trichotomy y q with hyq | rfl | hyq
      · exact mem_resid.2 ⟨y + 0, add_mem_add (mem_filter.2 ⟨hy, hyq⟩) h0V,
          by rw [add_zero, Int.emod_eq_of_lt hyb.1 hyb.2]⟩
      · exact absurd hy hqQ
      · exact mem_resid.2 ⟨0 + y, add_mem_add h0U (mem_insert_of_mem (mem_filter.2 ⟨hy, hyq⟩)),
          by rw [zero_add, Int.emod_eq_of_lt hyb.1 hyb.2]⟩
  have hsplit := card_filter_add_card_filter_not (s := Q) (p := (· < q))
  have e2 : Q.filter (fun y => ¬ y < q) = Q.filter (q < ·) := by
    apply filter_congr
    intro y hy
    constructor
    · intro h1; rcases lt_or_eq_of_le (not_lt.1 h1) with h2 | h2
      · exact h2
      · exact absurd (h2 ▸ hy) hqQ
    · intro h1; omega
  rw [e2] at hsplit
  have hV'c : V'.card = (Q.filter (q < ·)).card + 1 := card_insert_of_notMem h0n
  have hU2 : 2 ≤ U'.card := by
    have := card_le_card (show ({0, y1} : Finset ℤ) ⊆ U' by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h0U
      · exact mem_filter.2 ⟨hy1, hy1q⟩)
    rwa [card_pair (by omega)] at this
  have hV2 : 2 ≤ V'.card := by
    have := card_le_card (show ({0, y2} : Finset ℤ) ⊆ V' by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h0V
      · exact mem_insert_of_mem (mem_filter.2 ⟨hy2, hy2q⟩))
    rwa [card_pair (by omega)] at this
  exact h.crit_false hK hKem (quotLemma_proof hK) hq0 hqm hqD hDall U' V' hU'b hV'b h0U h0V hid
    (by have h3 : U'.card + (Q.filter (q < ·)).card = Q.card := hsplit
        show (U'.card : ℤ) + V'.card = Q.card + 1
        rw [hV'c]; push_cast; exact_mod_cast (by omega : U'.card + ((Q.filter (q < ·)).card + 1) = Q.card + 1)) hU2 hV2

end MG

end BridgePlan.Finite
