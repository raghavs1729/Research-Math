import P.Bridge.Finite.UqFinal
import P.Bridge.Finite.CutsPair

/-!
# Lemma `lem:uneqcuts` (two simultaneous cuts): `Uq.CutsConf`

w4.tex, proof of `lem:uneqcuts`. With `|D| = a + b − 1`, `β = 0` and `m = a + b + 1`, `D` misses exactly
two classes `q₁`, `q₂ ≡ q₁ + h` (`1 ≤ h ≤ m/2`). The maps `x ↦ q₁ − x`, `x ↦ q₂ − x` send `P = A` into
`Q^c` (`a + 2` classes) and `Q` into `P^c` (`b + 1` classes), so `A` has at least `a − 2` and `Q` at least
`b − 3` pairs `{x, x + h}` modulo `m` (`pair_count`). With
`X' = {x : x, x + h ∈ A}`, `Y' = {0 ≤ y < h : y, y + m − h ∈ A}`, `U' = {w : w, w + h ∈ B}`,
`S = {0, h} ∪ {0 < w < h : w, w + m − h ∈ B}`: `|X'| + |Y'| ≥ a − 2`, `|U'| + |S| ≥ b − 1`,
`X' + S ⊆ A`, `Y' + U' ⊆ A` (`β = 0`), and the size bounds; one of the two pairs is then excluded by
`Cuts.cuts_pair`. External input: `IntegerAP` (Lemma `lem:integer`), a named hypothesis.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Cuts

set_option linter.unusedSectionVars false

/-- Two shifted reflections of `X ⊆ [0, m)` into `Z` force `2|X| − |Z|` pairs `{x, x + h}` mod `m`. -/
theorem pair_count {m q1 q2 h : ℤ} (hm : 0 < m) (X Z : Finset ℤ) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < m)
    (hq1 : 0 ≤ q1 ∧ q1 < m) (hq2 : 0 ≤ q2 ∧ q2 < m) (hh : 0 ≤ h ∧ h < m)
    (hrel : q2 = q1 + h ∨ q2 = q1 + h - m)
    (hZ1 : ∀ x ∈ X, (q1 - x) % m ∈ Z) (hZ2 : ∀ x ∈ X, (q2 - x) % m ∈ Z) :
    2 * (X.card : ℤ) - Z.card ≤ (X.filter (fun x => (x + h) % m ∈ X)).card := by
  classical
  set I1 := X.image (fun x => (q1 - x) % m)
  set I2 := X.image (fun x => (q2 - x) % m)
  have hI1 : I1.card = X.card := by
    apply card_image_of_injOn
    intro x hx x' hx' e
    have h1 := hX x hx; have h2 := hX x' hx'
    simp only at e
    rcases emod_spec (t := q1 - x) hm (by omega) (by omega) with c | c | c <;>
    rcases emod_spec (t := q1 - x') hm (by omega) (by omega) with c' | c' | c' <;> omega
  have hI2 : I2.card = X.card := by
    apply card_image_of_injOn
    intro x hx x' hx' e
    have h1 := hX x hx; have h2 := hX x' hx'
    simp only at e
    rcases emod_spec (t := q2 - x) hm (by omega) (by omega) with c | c | c <;>
    rcases emod_spec (t := q2 - x') hm (by omega) (by omega) with c' | c' | c' <;> omega
  have hU : (I1 ∪ I2).card ≤ Z.card := by
    apply card_le_card
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hc; exact hZ1 x hx
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hc; exact hZ2 x hx
  have hUI := card_union_add_card_inter I1 I2
  have hI : (I1 ∩ I2).card ≤ (X.filter (fun x => (x + h) % m ∈ X)).card := by
    apply card_le_card_of_injOn (fun c => (q1 - c) % m)
    · intro c hc
      rw [coe_inter, Set.mem_inter_iff, mem_coe, mem_coe] at hc
      obtain ⟨x, hx, hcx⟩ := mem_image.1 hc.1
      obtain ⟨x', hx', hcx'⟩ := mem_image.1 hc.2
      have h1 := hX x hx; have h2 := hX x' hx'
      have hc0 := emod_spec (t := q1 - x) hm (by omega) (by omega)
      have hc1 := emod_spec (t := q2 - x') hm (by omega) (by omega)
      have r1 : (q1 - c) % m = x := by
        have := emod_spec (t := q1 - c) hm (by omega) (by omega)
        omega
      have r2 : (x + h) % m = x' := by
        have := emod_spec (t := x + h) hm (by omega) (by omega)
        omega
      simp only [mem_coe, mem_filter]; rw [r1, r2]; exact ⟨hx, hx'⟩
    · intro c hc c' hc' e
      rw [mem_coe, mem_inter] at hc hc'
      obtain ⟨x, -, rfl⟩ := mem_image.1 hc.1
      obtain ⟨x', -, rfl⟩ := mem_image.1 hc'.1
      have b1 : 0 ≤ (q1 - x) % m ∧ (q1 - x) % m < m := ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩
      have b2 : 0 ≤ (q1 - x') % m ∧ (q1 - x') % m < m :=
        ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩
      simp only at e
      generalize (q1 - x) % m = c at b1 e ⊢
      generalize (q1 - x') % m = c' at b2 e ⊢
      rcases emod_spec (t := q1 - c) hm (by omega) (by omega) with d | d | d <;>
      rcases emod_spec (t := q1 - c') hm (by omega) (by omega) with d' | d' | d' <;> omega
  omega


open Uq

/-- **Lemma `lem:uneqcuts`** (`Uq.CutsConf`), from the named input `IntegerAP`. -/
theorem cutsConf_proof (hAP : IntegerAP) : Uq.CutsConf := by
  intro m l a b A B h hrun hD hb0 hm
  classical
  have hmpos := h.mpos
  have hAb := h.Ab
  have ha := h.ha; have hab := h.hab; have hcA := h.cA; have hcB := h.cB; have hcQ := h.cQ
  have hbA := h.bA; have hbB := h.bB; have hlm := h.hlm
  have h0B := h.h0B; have hmB := h.hmB
  -- `β = 0`: a class with two representatives `z, z + m` in `A + B` lies in `A`
  have key : ∀ z, 0 ≤ z → z < m → z ∈ A + B → z + m ∈ A + B → z ∈ A := by
    intro s h0 h1 hs1 hs2
    by_contra hsA
    have hdbl := card_double_le (A + B) m A
    rw [hb0] at hdbl
    have hmem : s ∈ ((resid (A + B) m) \ A).filter (fun s => 2 ≤ (fib (A + B) m s).card) := by
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨s, hs1, Int.emod_eq_of_lt h0 h1⟩, hsA⟩, ?_⟩
      have : ({s, s + m} : Finset ℤ) ⊆ fib (A + B) m s := by
        intro w hw
        rw [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.2 ⟨hs1, Int.emod_eq_of_lt h0 h1⟩
        · exact mem_filter.2 ⟨hs2, by rw [Int.add_emod_right, Int.emod_eq_of_lt h0 h1]⟩
      have := card_le_card this
      rwa [card_pair (by omega)] at this
    have := card_pos.2 ⟨s, hmem⟩
    omega
  -- `Q = B ∩ [0, m)`
  have hQB : ∀ y ∈ resid B m, y ∈ B ∧ 0 ≤ y ∧ y < m := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hy
    have hx' := hbB x hx
    rcases lt_or_eq_of_le hx'.2 with e | e
    · rw [Int.emod_eq_of_lt hx'.1 e]; exact ⟨hx, hx'.1, e⟩
    · rw [e, Int.emod_self]; exact ⟨h0B, le_refl _, hmpos⟩
  have hBQ : ∀ y ∈ B, y < m → y ∈ resid B m := fun y hy hym =>
    mem_resid.2 ⟨y, hy, Int.emod_eq_of_lt (hbB y hy).1 hym⟩
  -- `D` misses exactly two classes
  set D := resid (A + B) m with hDdef
  have hDsub : D ⊆ Ico 0 m := fun s hs => by
    have := resid_bd hmpos hs; rw [mem_Ico]; exact this
  have hM : ((Ico 0 m) \ D).card = 2 := by
    rw [card_sdiff_of_subset hDsub, Int.card_Ico]
    omega
  obtain ⟨q, q', hqq, hMe⟩ := card_eq_two.1 hM
  have hq : q ∈ (Ico 0 m) \ D := by rw [hMe]; simp
  have hq' : q' ∈ (Ico 0 m) \ D := by rw [hMe]; simp
  rw [mem_sdiff, mem_Ico] at hq hq'
  have notD : ∀ c, c ∉ D → ∀ x ∈ A, ∀ y ∈ B, (x + y) % m ≠ c := fun c hc x hx y hy e =>
    hc (mem_resid.2 ⟨x + y, add_mem_add hx hy, e⟩)
  -- the two missing classes `q₁`, `q₂ ≡ q₁ + h`
  obtain ⟨q1, q2, hh, ⟨hq1, hq1D⟩, ⟨hq2, hq2D⟩, hrel, h1, h2⟩ : ∃ q1 q2 hh : ℤ,
      ((0 ≤ q1 ∧ q1 < m) ∧ q1 ∉ D) ∧ ((0 ≤ q2 ∧ q2 < m) ∧ q2 ∉ D) ∧
      (q2 = q1 + hh ∨ q2 = q1 + hh - m) ∧ 1 ≤ hh ∧ 2 * hh ≤ m := by
    have gen : ∀ r r' : ℤ, ((0 ≤ r ∧ r < m) ∧ r ∉ D) → ((0 ≤ r' ∧ r' < m) ∧ r' ∉ D) → r < r' →
        ∃ q1 q2 hh : ℤ, ((0 ≤ q1 ∧ q1 < m) ∧ q1 ∉ D) ∧ ((0 ≤ q2 ∧ q2 < m) ∧ q2 ∉ D) ∧
          (q2 = q1 + hh ∨ q2 = q1 + hh - m) ∧ 1 ≤ hh ∧ 2 * hh ≤ m := by
      intro r r' hr hr' e
      by_cases hd : 2 * (r' - r) ≤ m
      · exact ⟨r, r', r' - r, hr, hr', Or.inl (by ring), by omega, hd⟩
      · exact ⟨r', r, m - (r' - r), hr', hr, Or.inr (by ring), by omega, by omega⟩
    rcases lt_or_gt_of_ne hqq with e | e
    · exact gen q q' hq hq' e
    · exact gen q' q hq' hq e
  have hhm : hh < m := by omega
  -- pairs in `A` and in `Q`
  have pairA : 2 * (A.card : ℤ) - (a + 2) ≤ (A.filter (fun x => (x + hh) % m ∈ A)).card := by
    have hZc : (((Ico 0 m) \ resid B m).card : ℤ) = a + 2 := by
      rw [card_sdiff_of_subset (fun y hy => by have := hQB y hy; rw [mem_Ico]; exact this.2), Int.card_Ico]
      omega
    have := pair_count hmpos A ((Ico 0 m) \ resid B m) hAb hq1 hq2 ⟨by omega, hhm⟩ hrel
      (fun x hx => ?_) (fun x hx => ?_)
    · omega
    all_goals
      rw [mem_sdiff, mem_Ico]
      refine ⟨⟨Int.emod_nonneg _ hmpos.ne', Int.emod_lt_of_pos _ hmpos⟩, fun hy => ?_⟩
      have hy' := hQB _ hy
      have := hAb x hx
    · refine notD q1 hq1D x hx _ hy'.1 ?_
      have := emod_spec (t := q1 - x) hmpos (by omega) (by omega)
      have := emod_spec (t := x + (q1 - x) % m) hmpos (by omega) (by omega)
      omega
    · refine notD q2 hq2D x hx _ hy'.1 ?_
      have := emod_spec (t := q2 - x) hmpos (by omega) (by omega)
      have := emod_spec (t := x + (q2 - x) % m) hmpos (by omega) (by omega)
      omega
  have pairQ : 2 * ((resid B m).card : ℤ) - (b + 1) ≤
      ((resid B m).filter (fun y => (y + hh) % m ∈ resid B m)).card := by
    have hZc : (((Ico 0 m) \ A).card : ℤ) = b + 1 := by
      rw [card_sdiff_of_subset (fun y hy => by have := hAb y hy; rw [mem_Ico]; exact this), Int.card_Ico]
      omega
    have := pair_count hmpos (resid B m) ((Ico 0 m) \ A) (fun y hy => (hQB y hy).2) hq1 hq2
      ⟨by omega, hhm⟩ hrel (fun y hy => ?_) (fun y hy => ?_)
    · omega
    all_goals
      rw [mem_sdiff, mem_Ico]
      refine ⟨⟨Int.emod_nonneg _ hmpos.ne', Int.emod_lt_of_pos _ hmpos⟩, fun hx => ?_⟩
      have hy' := hQB y hy
      have := hAb _ hx
    · refine notD q1 hq1D _ hx y hy'.1 ?_
      have := emod_spec (t := q1 - y) hmpos (by omega) (by omega)
      have := emod_spec (t := (q1 - y) % m + y) hmpos (by omega) (by omega)
      omega
    · refine notD q2 hq2D _ hx y hy'.1 ?_
      have := emod_spec (t := q2 - y) hmpos (by omega) (by omega)
      have := emod_spec (t := (q2 - y) % m + y) hmpos (by omega) (by omega)
      omega
  -- the four sets
  set X' := A.filter (fun x => x + hh ∈ A) with hX'
  set Y' := A.filter (fun y => y < hh ∧ y + m - hh ∈ A) with hY'
  set U' := B.filter (fun w => w + hh ∈ B) with hU'
  set S' := B.filter (fun w => 0 < w ∧ w < hh ∧ w + m - hh ∈ B) with hS'
  set S := insert 0 (insert hh S') with hS
  have hXY : a - 2 ≤ (X'.card : ℤ) + Y'.card := by
    have hsub : A.filter (fun x => (x + hh) % m ∈ A) ⊆ X' ∪ Y'.image (· + (m - hh)) := by
      intro x hx
      rw [mem_filter] at hx
      have := hAb x hx.1
      rcases emod_spec (t := x + hh) hmpos (by omega) (by omega) with e | e | e
      · rw [e.2.2] at hx; exact mem_union_left _ (mem_filter.2 hx)
      · rw [e.2] at hx
        have := hAb _ hx.2
        refine mem_union_right _ (mem_image.2 ⟨x + hh - m, mem_filter.2 ⟨hx.2, by omega, ?_⟩, by ring⟩)
        rw [show x + hh - m + m - hh = x by ring]; exact hx.1
      · omega
    have := card_le_card hsub
    have := card_union_le X' (Y'.image (· + (m - hh)))
    have := card_image_le (s := Y') (f := (· + (m - hh)))
    omega
  have hUS : b - 3 ≤ (U'.card : ℤ) + S'.card := by
    have hsub : (resid B m).filter (fun y => (y + hh) % m ∈ resid B m) ⊆
        U' ∪ S'.image (· + (m - hh)) := by
      intro y hy
      rw [mem_filter] at hy
      have hy1 := hQB y hy.1
      rcases emod_spec (t := y + hh) hmpos (by omega) (by omega) with e | e | e
      · rw [e.2.2] at hy; exact mem_union_left _ (mem_filter.2 ⟨hy1.1, (hQB _ hy.2).1⟩)
      · rcases eq_or_lt_of_le e.1 with e' | e'
        · exact mem_union_left _ (mem_filter.2 ⟨hy1.1, by rw [← e']; exact hmB⟩)
        · rw [e.2] at hy
          have := hQB _ hy.2
          refine mem_union_right _ (mem_image.2 ⟨y + hh - m, mem_filter.2 ⟨this.1, by omega, by omega,
            ?_⟩, by ring⟩)
          rw [show y + hh - m + m - hh = y by ring]; exact hy1.1
      · omega
    have := card_le_card hsub
    have := card_union_le U' (S'.image (· + (m - hh)))
    have := card_image_le (s := S') (f := (· + (m - hh)))
    omega
  have hY2 : 2 * (Y'.card : ℤ) ≤ a := by
    have hsub : Y' ∪ Y'.image (· + (m - hh)) ⊆ A := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · exact (mem_filter.1 hz).1
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        rw [show y + (m - hh) = y + m - hh by ring]; exact (mem_filter.1 hy).2.2
    have hdisj : Disjoint Y' (Y'.image (· + (m - hh))) := by
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz'
      have := (mem_filter.1 hy).2.1; have := (mem_filter.1 hz).2.1
      have := hAb y (mem_filter.1 hy).1
      omega
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective _)] at this
    omega
  have hS2 : 2 * (S'.card : ℤ) ≤ b - 2 := by
    have hsub : S' ∪ S'.image (· + (m - hh)) ⊆ (B.erase 0).erase m := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · have := mem_filter.1 hz
        exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, this.1⟩⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        have := mem_filter.1 hy
        exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega,
          by rw [show y + (m - hh) = y + m - hh by ring]; exact this.2.2.2⟩⟩
    have hdisj : Disjoint S' (S'.image (· + (m - hh))) := by
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz'
      have := (mem_filter.1 hy).2; have := (mem_filter.1 hz).2
      omega
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective _),
      card_erase_of_mem (mem_erase.2 ⟨by omega, hmB⟩), card_erase_of_mem h0B] at this
    omega
  have hX4 : (X'.card : ℤ) ≤ a - 4 :=
    pairs_le hcA (fun d h1 h2 => (hrun d h1 h2).1) X' h1 (by omega) (filter_subset _ _)
      (fun z hz => (mem_filter.1 hz).2)
  have hSc : (S.card : ℤ) = S'.card + 2 := by
    have e1 : hh ∉ S' := fun e => by have := (mem_filter.1 e).2; omega
    have e2 : (0 : ℤ) ∉ insert hh S' := by
      rw [mem_insert]; push Not
      exact ⟨by omega, fun e => by have := (mem_filter.1 e).2; omega⟩
    rw [hS, card_insert_of_notMem e2, card_insert_of_notMem e1]; push_cast; ring
  have hXS : X' + S ⊆ A := by
    intro t ht
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_add.1 ht
    have hx' := mem_filter.1 hx
    rw [hS, mem_insert, mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · rw [add_zero]; exact hx'.1
    · exact hx'.2
    · have hw' := mem_filter.1 hw
      have := hAb x hx'.1; have := hAb _ hx'.2
      refine key _ (by omega) (by omega) (add_mem_add hx'.1 hw'.1) ?_
      have := add_mem_add hx'.2 hw'.2.2.2
      rwa [show x + hh + (w + m - hh) = x + w + m by ring] at this
  have hYU : Y' + U' ⊆ A := by
    intro t ht
    obtain ⟨y, hy, w, hw, rfl⟩ := mem_add.1 ht
    have hy' := mem_filter.1 hy
    have hw' := mem_filter.1 hw
    have := hAb y hy'.1; have := hbB w hw'.1; have := hbB _ hw'.2
    refine key _ (by omega) (by omega) (add_mem_add hy'.1 hw'.1) ?_
    have := add_mem_add hy'.2.2 hw'.2
    rwa [show y + m - hh + (w + hh) = y + w + m by ring] at this
  have hrunA : ∀ d, 1 ≤ d → d ≤ m → 3 < zruns A d := fun d h1 h2 => (hrun d h1 h2).1
  by_cases hc : a - 1 ≤ (X'.card : ℤ) + S.card
  · exact cuts_pair hAP hcA (by omega) hAb hrunA (W1 := X') (W2 := S) (by omega) (by omega) hXS hc
  · exact cuts_pair hAP hcA (by omega) hAb hrunA (W1 := Y') (W2 := U') (by omega) (by omega) hYU
      (by omega)

end Cuts

end BridgePlan.Finite
