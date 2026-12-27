import P.Bridge.Finite.SH4

/-!
# `lem:thshort`, one missing class: a missing neighbour

`OM.nb_false` (w4.tex l.1402–1410): if `1 ∉ A`, then `1 ∉ T`, so the loss count forces
`p = 2m − e` with every `j ∈ [0, e] ∖ {1}` colliding (`j, p + j ∈ T`); `p` odd makes `e ≥ 3` odd,
so `2, 3, 2m − 1 ∈ T` and `2, 3, m − 1 ∈ A`; then `7 ≤ q ≤ m − 3`, `q − 1 ∈ A`, `q + 1 ∉ A`, the
hole `q + 1 + m` and the least `y ∈ A ∩ [q + 1, m − 1]` give `y − 1 = t`, `2t = q + m`, and the class
`q + 2 ∉ P` is doubled (`q + 2 ∈ T`, `q + 2 + m = 2y`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace OM

variable {A : Finset ℤ} {m a q t : ℤ} (h : OM A m a q t)
include h

theorem T_bd {s : ℤ} (hs : s ∈ A + A) : 0 ≤ s ∧ s ≤ 2 * m := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
  have := h.tc.hA x hx; have := h.tc.hA y hy
  constructor <;> omega

set_option maxHeartbeats 1600000 in
/-- **A missing neighbour is impossible.** -/
theorem nb_false {p e : ℤ} (hpo : p % 2 = 1) (hp1 : 2 * m - e ≤ p) (hp2 : p ≤ 2 * m - e + 1)
    (he2 : 2 ≤ e)
    (hcoll : (((A + A).filter (fun s => p ≤ s ∧ s - p ∈ A + A)).card : ℤ) = e)
    (h1A : (1 : ℤ) ∉ A) : False := by
  have hm0 := h.mpos
  have hm := h.hm
  have ha := h.tc.ha
  have hA := h.tc.hA
  have h0A := h.tc.h0
  have hmA := h.tc.hmA
  set T := A + A with hT
  set F := T.filter (fun s => p ≤ s ∧ s - p ∈ T) with hF
  have h1T : (1 : ℤ) ∉ T := by
    intro h1
    obtain ⟨x, hx, y, hy, exy⟩ := mem_add.1 h1
    have := hA x hx; have := hA y hy
    rcases (show x = 1 ∨ y = 1 by omega) with e1 | e1
    · exact h1A (e1 ▸ hx)
    · exact h1A (e1 ▸ hy)
  have hFsub : F ⊆ (Icc p (2 * m)).erase (p + 1) := by
    intro s hs
    obtain ⟨hsT, hps, hsp⟩ := mem_filter.1 hs
    refine mem_erase.2 ⟨fun e1 => h1T ?_, mem_Icc.2 ⟨hps, (h.T_bd hsT).2⟩⟩
    rw [e1, show p + 1 - p = 1 by ring] at hsp; exact hsp
  have hIcc : (((Icc p (2 * m)).erase (p + 1)).card : ℤ) = 2 * m - p := by
    rw [card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
    have : 1 ≤ (2 * m + 1 - p).toNat := by omega
    push_cast [Nat.cast_sub this]
    omega
  have hcardle := card_le_card hFsub
  have hpe : p = 2 * m - e := by
    have : (F.card : ℤ) ≤ 2 * m - p := by rw [← hIcc]; exact_mod_cast hcardle
    omega
  have hFeq : F = (Icc p (2 * m)).erase (p + 1) := eq_of_subset_of_card_le hFsub (by
    have : (((Icc p (2 * m)).erase (p + 1)).card : ℤ) ≤ F.card := by rw [hIcc]; omega
    exact_mod_cast this)
  have hcol : ∀ j, 0 ≤ j → j ≤ e → j ≠ 1 → j ∈ T ∧ p + j ∈ T := by
    intro j h0 h1 hj
    have : p + j ∈ F := by rw [hFeq]; exact mem_erase.2 ⟨by omega, mem_Icc.2 ⟨by omega, by omega⟩⟩
    obtain ⟨hs, -, hsp⟩ := mem_filter.1 this
    rw [show p + j - p = j by ring] at hsp
    exact ⟨hsp, hs⟩
  have he3 : 3 ≤ e := by omega
  have h2T := (hcol 2 (by omega) (by omega) (by omega)).1
  have h3T := (hcol 3 (by omega) (by omega) (by omega)).1
  have h2mT : 2 * m - 1 ∈ T := by
    have := (hcol (e - 1) (by omega) (by omega) (by omega)).2
    rwa [show p + (e - 1) = 2 * m - 1 by omega] at this
  have h2A : (2 : ℤ) ∈ A := by
    obtain ⟨x, hx, y, hy, exy⟩ := mem_add.1 h2T
    have := hA x hx; have := hA y hy
    rcases (show x = 2 ∨ y = 2 ∨ x = 1 by omega) with e1 | e1 | e1
    · exact e1 ▸ hx
    · exact e1 ▸ hy
    · exact absurd (e1 ▸ hx) h1A
  have h3A : (3 : ℤ) ∈ A := by
    obtain ⟨x, hx, y, hy, exy⟩ := mem_add.1 h3T
    have := hA x hx; have := hA y hy
    rcases (show x = 3 ∨ y = 3 ∨ x = 1 ∨ y = 1 by omega) with e1 | e1 | e1 | e1
    · exact e1 ▸ hx
    · exact e1 ▸ hy
    · exact absurd (e1 ▸ hx) h1A
    · exact absurd (e1 ▸ hy) h1A
  have hm1A : m - 1 ∈ A := by
    obtain ⟨x, hx, y, hy, exy⟩ := mem_add.1 h2mT
    have := hA x hx; have := hA y hy
    rcases (show x = m - 1 ∨ y = m - 1 by omega) with e1 | e1
    · exact e1 ▸ hx
    · exact e1 ▸ hy
  -- the class `q`
  have hq0 := h.hq0; have hqm := h.hqm
  have nq : ∀ x ∈ A, ∀ y ∈ A, ∀ s, s = x + y → 0 ≤ s → s < 2 * m → s % m ≠ q := by
    intro x hx y hy s hs _ _; rw [hs]; exact h.sum_ne hx hy
  have q7 : 7 ≤ q := by
    have c0 := h.sum_ne h0A h0A
    have c1 := h.sum_ne hm1A h2A
    have c2 := h.sum_ne h0A h2A
    have c3 := h.sum_ne h0A h3A
    have c4 := h.sum_ne h2A h2A
    have c5 := h.sum_ne h2A h3A
    have c6 := h.sum_ne h3A h3A
    rw [show m - 1 + 2 = 1 + m * 1 by ring, Int.add_mul_emod_self_left] at c1
    simp only [add_zero, zero_add] at c0 c2 c3
    norm_num at c4 c5 c6
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at c0 c1 c2 c3 c4 c5 c6
    omega
  have qm3 : q ≤ m - 3 := by
    have c1 := h.sum_ne h0A hm1A
    have c2 := h.sum_ne hm1A hm1A
    rw [zero_add, Int.emod_eq_of_lt (by omega) (by omega)] at c1
    rw [show m - 1 + (m - 1) = (m - 2) + m * 1 by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)] at c2
    omega
  -- `q − 1 ∈ A`
  have ht1 : t ≠ 1 := by
    intro e1; have := h.h2t; rw [e1, Int.emod_eq_of_lt (by omega) (by omega)] at this; omega
  have h1P : (1 : ℤ) ∉ resid A m := fun hP => h1A ((h.memPA (by omega) (by omega)).1 hP)
  have hq1 : q - 1 ∈ A := by
    have := h.comp (z := 1) (by omega) (by omega) h1P (Ne.symm ht1)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact (h.memPA (by omega) (by omega)).1 this
  have hq1T : q + 1 ∈ T := by
    have := add_mem_add hq1 h2A; rwa [show q - 1 + 2 = q + 1 by ring] at this
  have hq2T : q + 2 ∈ T := by
    have := add_mem_add hq1 h3A; rwa [show q - 1 + 3 = q + 2 by ring] at this
  have hq1A : q + 1 ∉ A := by
    intro hA'
    have := h.sum_ne hA' hm1A
    rw [show q + 1 + (m - 1) = q + m * 1 by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hq0 hqm] at this
    exact this rfl
  have hq1P : q + 1 ∉ resid A m := fun hP => hq1A ((h.memPA (by omega) (by omega)).1 hP)
  have hH : q + 1 + m ∉ T := fun hH => h.hdb (c := q + 1) (by omega) (by omega) hq1P ⟨hq1T, hH⟩
  -- the least element of `A` above `q`
  set S := A.filter (fun x => q + 1 ≤ x ∧ x ≤ m - 1) with hS
  have hSne : S.Nonempty := ⟨m - 1, mem_filter.2 ⟨hm1A, by omega, le_rfl⟩⟩
  set y := S.min' hSne with hy
  have hyS : y ∈ S := min'_mem S hSne
  obtain ⟨hyA, hy1, hy2⟩ := mem_filter.1 hyS
  have hymin : ∀ x ∈ S, y ≤ x := fun x hx => min'_le S x hx
  have hyq2 : q + 2 ≤ y := by
    rcases (show y = q + 1 ∨ q + 2 ≤ y by omega) with e1 | e1
    · exact absurd (e1 ▸ hyA) hq1A
    · exact e1
  have hr := h.hole (H := q + 1 + m) (y := y) (by omega) hH hyA (by omega) (by omega)
  rw [show q - (q + 1 + m) + y = (y - 1) + m * (-1) by ring, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)] at hr
  have hyt : y - 1 = t := by
    rcases hr with hr | hr
    · exfalso
      have hA' := (h.memPA (by omega) (by omega)).1 hr
      have := hymin (y - 1) (mem_filter.2 ⟨hA', by omega, by omega⟩)
      omega
    · exact hr
  have h2t := h.h2t
  rw [← hyt] at h2t
  have hge : m ≤ 2 * (y - 1) := by
    by_contra hc
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2t
    omega
  have e2 : (2 * (y - 1)) % m = 2 * (y - 1) - m := emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩
  rw [e2] at h2t
  have hyq3 : q + 3 ≤ y := by omega
  have hq2A : q + 2 ∉ A := fun hA' => by
    have := hymin (q + 2) (mem_filter.2 ⟨hA', by omega, by omega⟩); omega
  have hq2P : q + 2 ∉ resid A m := fun hP => hq2A ((h.memPA (by omega) (by omega)).1 hP)
  have hq2mT : q + 2 + m ∈ T := by
    have := add_mem_add hyA hyA; rwa [show y + y = q + 2 + m by omega] at this
  exact h.hdb (c := q + 2) (by omega) (by omega) hq2P ⟨hq2T, hq2mT⟩

end OM

end BridgePlan.Finite
