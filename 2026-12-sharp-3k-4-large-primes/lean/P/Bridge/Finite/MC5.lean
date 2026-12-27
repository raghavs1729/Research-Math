import P.Bridge.Finite.MC4

/-!
# The missing class: mixed choices, the identity and the shape (w4.tex `lem:wrapmixed`)

With `I`, `J` the outer and inner `y ∈ Q ∖ {0}`, `U' = I ∪ {0}`, `V' = J ∪ {0}`:
`(U' + V') mod m = Q` (`MC.mix_identity`, by avoidance), `Q` is aperiodic (`MC.Q_aper`), and
`|U'| + |V'| = |Q| + 1`. A proper quasi-period of Kemperman's theorem for `(U', V')` makes `Q`, hence
`P = ∁(q − Q)`, full off one class, which `WD.shape_false` excludes (`MC.mix_quasi`).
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

/-- **The identity `(U' + V') mod m = Q`.** -/
theorem mix_identity {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m) :
    resid (insert 0 ((resid B m).filter (fun y => 1 ≤ y ∧ q - y + m ∉ A + B)) +
      insert 0 ((resid B m).filter (fun y => 1 ≤ y ∧ q - y + m ∈ A + B))) m = resid B m := by
  have hm := h.mpos
  have hp := h.hp
  have hpm : 2 * (m : ZMod p) - 1 = 0 := by
    have : ((p : ℤ) : ZMod p) = ((2 * m - 1 : ℤ) : ZMod p) := by rw [hp]
    push_cast at this; rw [← this]; exact ZMod.natCast_self p
  have hQb : ∀ y ∈ resid B m, 0 ≤ y ∧ y < m := fun y hy => resid_bd hm hy
  apply Subset.antisymm
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    rcases mem_insert.1 hx with rfl | hx
    · rcases mem_insert.1 hy with rfl | hy
      · simpa using h.wd.zeroQ
      · have := (mem_filter.1 hy).1; rw [zero_add, Int.emod_eq_of_lt (hQb y this).1 (hQb y this).2]
        exact this
    rcases mem_insert.1 hy with rfl | hy
    · have := (mem_filter.1 hx).1; rw [add_zero, Int.emod_eq_of_lt (hQb x this).1 (hQb x this).2]
      exact this
    obtain ⟨hxQ, hx1, hxo⟩ := mem_filter.1 hx
    obtain ⟨hyQ, hy1, hyi⟩ := mem_filter.1 hy
    have hxb := hQb x hxQ; have hyb := hQb y hyQ
    have hxB := h.memB hxQ hx1 hxb.2
    have hyB := h.memB hyQ hy1 hyb.2
    rcases le_or_gt (x + y) q with hle | hgt
    · -- `y < q`: the inner point `y − q`
      have hz := h.point_inner_lt hq0 hqm hqD hyQ hy1 (by omega) hyi
      have := h.avoid hq0 hqm hqD (t := x + y) (by omega) hle hz hxB (by push_cast; ring)
      exact this
    rcases le_or_gt (x + y) (q + m) with hle' | hgt'
    · -- the outer point `x − m − q`
      have hz := h.point_outer hq0 hqm hx1 hxb.2 hxo
      have := h.avoid hq0 hqm hqD (t := x + y - m) (by omega) (by omega) hz hyB (by push_cast; ring)
      rwa [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl m)] at this
    · -- `y > q`: the inner point `y − 2m − q`
      have hz := h.point_inner_gt hq0 hqm hqD hyQ (by omega) hyb.2 hyi
      have := h.avoid hq0 hqm hqD (t := x + y - 2 * m) (by omega) (by omega) hz hxB
        (by push_cast; ring)
      rwa [show x + y - 2 * m = x + y + m * (-2) by ring, Int.add_mul_emod_self_left] at this
  · intro y hy
    have hyb := hQb y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact mem_resid.2 ⟨0 + 0, add_mem_add (mem_insert_self _ _) (mem_insert_self _ _),
        by simp⟩
    by_cases hyo : q - y + m ∈ A + B
    · exact mem_resid.2 ⟨0 + y, add_mem_add (mem_insert_self _ _)
        (mem_insert_of_mem (mem_filter.2 ⟨hy, by omega, hyo⟩)),
        by rw [zero_add, Int.emod_eq_of_lt hyb.1 hyb.2]⟩
    · exact mem_resid.2 ⟨y + 0, add_mem_add (mem_insert_of_mem (mem_filter.2 ⟨hy, by omega, hyo⟩))
        (mem_insert_self _ _), by rw [add_zero, Int.emod_eq_of_lt hyb.1 hyb.2]⟩

/-- **`Q` is aperiodic.** -/
theorem Q_aper {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m) : Aper m (resid B m) := by
  have hm := h.mpos
  intro g hg0 hgm
  by_contra hno
  push Not at hno
  have hs0 : (q - g) % m ≠ q := by
    intro e
    have e1 := Int.emod_add_mul_ediv (q - g) m
    rw [e] at e1
    rcases le_or_gt ((q - g) / m) (-1) with ht | ht
    · nlinarith
    · have : 0 ≤ (q - g) / m := by omega
      nlinarith
  have hsD := hDall _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm) hs0
  rw [← resid_add A B m] at hsD
  obtain ⟨t, ht, et⟩ := mem_resid.1 hsD
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
  have hy' := hno y hy
  apply hqD
  rw [← resid_add A B m]
  refine mem_resid.2 ⟨x + (y + g) % m, add_mem_add hx hy', ?_⟩
  rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, ← add_assoc,
    Int.add_emod, et, ← Int.add_emod, sub_add_cancel, Int.emod_eq_of_lt hq0 hqm]

end MC

end BridgePlan.Finite
