import P.Bridge.Finite.TC11

/-!
# THRESHOLD, `lem:th2u`, case (c): tools (pigeonhole in a coset, holes)

`cover`: if the fibres of `P ⊆ [0, m)` over the classes `X, Y` modulo `K ∣ m` have more than `m/K` points
together, `P + P` contains the whole class `X + Y` (pigeonhole in the coset of `X`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Two fibres with more than `h` points cover their sum class. -/
theorem cover {P : Finset ℤ} {m K X Y : ℤ} (hm : 0 < m) (hK : 0 < K) (hKd : K ∣ m)
    (hPb : ∀ x ∈ P, 0 ≤ x ∧ x < m)
    (hbig : m / K < ((P.filter (fun x => x % K = X)).card : ℤ) + (P.filter (fun y => y % K = Y)).card)
    {r : ℤ} (hr0 : 0 ≤ r) (hrm : r < m) (hr : r % K = (X + Y) % K) : r ∈ resid (P + P) m := by
  set PX := P.filter (fun x => x % K = X)
  set PY := P.filter (fun y => y % K = Y)
  have hPYle : (PY.card : ℤ) ≤ m / K := by
    by_cases hY : 0 ≤ Y ∧ Y < K
    · exact class_le hK hKd hm hPb hY.1 hY.2
    · have : PY = ∅ := by
        apply eq_empty_of_forall_notMem; intro y hy
        obtain ⟨-, e⟩ := mem_filter.1 hy
        exact hY ⟨e ▸ Int.emod_nonneg y hK.ne', e ▸ Int.emod_lt_of_pos y hK⟩
      rw [this, card_empty]; push_cast
      exact (Int.ediv_pos_of_pos_of_dvd hm hK.le hKd).le
  have hX0 : PX.Nonempty := by
    by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
    rw [h0, card_empty] at hbig; push_cast at hbig; omega
  obtain ⟨x0, hx0⟩ := hX0
  have hXb : 0 ≤ X ∧ X < K := by
    obtain ⟨-, e⟩ := mem_filter.1 hx0
    exact ⟨e ▸ Int.emod_nonneg x0 hK.ne', e ▸ Int.emod_lt_of_pos x0 hK⟩
  set RY := PY.image (fun y => (r - y) % m)
  have hRYc : RY.card = PY.card := by
    apply card_image_of_injOn
    intro y hy y' hy' e
    have hyb := hPb y (mem_filter.1 hy).1; have hy'b := hPb y' (mem_filter.1 hy').1
    have e' : r - y ≡ r - y' [ZMOD m] := e
    have := e'.sub_left r; simp only [sub_sub_cancel] at this
    have : y % m = y' % m := this
    rwa [Int.emod_eq_of_lt hyb.1 hyb.2, Int.emod_eq_of_lt hy'b.1 hy'b.2] at this
  have hcls : PX ∪ RY ⊆ (Ico 0 m).filter (fun z => z % K = X) := by
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨mem_Ico.2 (hPb z hz1), hz2⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      obtain ⟨-, ey⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩, ?_⟩
      rw [Int.emod_emod_of_dvd _ hKd, Int.sub_emod, hr, ey, Int.sub_emod,
        Int.emod_emod_of_dvd _ (dvd_refl K), ← Int.sub_emod, show X + Y - Y = X by ring,
        Int.emod_eq_of_lt hXb.1 hXb.2]
  have hcl := card_class (l := m) hK (Int.ediv_pos_of_pos_of_dvd hm hK.le hKd)
    (Int.mul_ediv_cancel' hKd).symm hXb.1 hXb.2
  have hnd : ¬ Disjoint PX RY := by
    intro hdj
    have := card_le_card hcls
    rw [card_union_of_disjoint hdj, hRYc] at this
    push_cast at hcl; omega
  rw [not_disjoint_iff] at hnd
  obtain ⟨x, hxX, hxR⟩ := hnd
  obtain ⟨y, hy, e⟩ := mem_image.1 hxR
  refine mem_resid.2 ⟨x + y, add_mem_add (mem_filter.1 hxX).1 (mem_filter.1 hy).1, ?_⟩
  rw [← e, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, sub_add_cancel,
    Int.emod_eq_of_lt hr0 hrm]

end BridgePlan.Finite
