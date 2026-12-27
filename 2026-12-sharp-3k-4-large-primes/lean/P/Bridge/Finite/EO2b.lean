import P.Bridge.Finite.EO2a

/-!
# Prop E0 (b), odd case, one missing residue: lemmas (w4b l.866–874)

With `|2Λ| = m − 1`: `β₂ = 0`, so no residue outside `Λ` has two representatives in `2W`
(`EO.single2W`); for `z ∈ W ∖ A`, `2z ∉ T` (`EO.twoz`), `q' = 2z mod m ∉ Λ` (`EO.q'_out`), and the
reflections `q − Λ ⊆ Λᶜ` (`EO.refl_q`), `q' − (Λ ∖ {z}) ⊆ Λᶜ` (`EO.refl_q'`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace EO

variable {m a b : ℤ} {A B : Finset ℤ} (h : EO m a b A B)
include h

/-- A point of `W` below `m` and its translate by `m` lie in `T`. -/
theorem lam_T {s : ℤ} (hs : s ∈ A ∪ B) (hsm : s ≠ m) : s ∈ A + B ∧ s + m ∈ A + B := by
  rcases mem_union.1 hs with hs | hs
  · exact ⟨mem_add.2 ⟨s, hs, 0, h.h0B, by ring⟩, mem_add.2 ⟨s, hs, m, h.hmB, rfl⟩⟩
  · exact ⟨mem_add.2 ⟨0, h.h0A, s, hs, by ring⟩, mem_add.2 ⟨m, h.hmA, s, hs, by ring⟩⟩

theorem memΛ {s : ℤ} : s ∈ resid (A ∪ B) m ↔ s ∈ A ∪ B ∧ s ≠ m := by
  rw [h.Λe, mem_erase]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

theorem hA1 : ((A ∪ B) \ A).card ≤ 1 := by have := h.WA1; omega

theorem hB1 : ((A ∪ B) \ B).card ≤ 1 := by have := h.WB1; have := h.hab; omega

variable (hD1 : ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) = 2 * a)
include hD1

theorem beta2 : betaR ((A ∪ B) + (A ∪ B)) m (resid (A ∪ B) m) = 0 := by
  have := h.count; have := betaR_nonneg' ((A ∪ B) + (A ∪ B)) m (resid (A ∪ B) m); omega

/-- No residue outside `Λ` has two representatives in `2W`. -/
theorem single2W {t t' : ℤ} (ht : t ∈ (A ∪ B) + (A ∪ B)) (ht' : t' ∈ (A ∪ B) + (A ∪ B))
    (e : t % m = t' % m) (hout : t % m ∉ resid (A ∪ B) m) : t = t' := by
  by_contra hne
  have hdbl := card_double_le ((A ∪ B) + (A ∪ B)) m (resid (A ∪ B) m)
  rw [h.beta2 hD1] at hdbl
  have hmem : t % m ∈ ((resid ((A ∪ B) + (A ∪ B)) m) \ resid (A ∪ B) m).filter
      (fun s => 2 ≤ (fib ((A ∪ B) + (A ∪ B)) m s).card) := by
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨t, ht, rfl⟩, hout⟩, ?_⟩
    have := card_le_card (show ({t, t'} : Finset ℤ) ⊆ fib ((A ∪ B) + (A ∪ B)) m (t % m) by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.2 ⟨ht, rfl⟩
      · exact mem_filter.2 ⟨ht', e.symm⟩)
    rwa [card_pair hne] at this
  have := card_pos.2 ⟨_, hmem⟩
  omega

/-- `2z ∉ T` for `z ∈ W ∖ A`. -/
theorem twoz {z : ℤ} (hz : z ∈ (A ∪ B) \ A) : 2 * z ∉ A + B := by
  intro h2z
  have hc := count_E0 h.mpos h.Wb h.Wb h.h0W h.h0W h.hmW h.hmW
  rw [union_self] at hc
  have hβ := h.beta2 hD1
  have hΛc := h.Λcard
  have hWA : (A ∪ B) \ A = {z} := by
    obtain ⟨z0, hz0⟩ := card_eq_one.1 (show ((A ∪ B) \ A).card = 1 by have := h.WA1; omega)
    rw [hz0] at hz ⊢; rw [mem_singleton.1 hz]
  have hsub : (A ∪ B) + (A ∪ B) ⊆ (A + B) ∪ ((A ∪ B) \ B).image (2 * ·) := by
    intro t ht
    rcases mem_union.1 (twoW_sub h.hA1 h.hB1 ht) with h' | h'
    · exact mem_union_left _ h'
    · rcases mem_union.1 h' with h' | h'
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h'
        rw [hWA, mem_singleton] at hy; rw [hy]; exact mem_union_left _ h2z
      · exact mem_union_right _ h'
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h5 := card_image_le (s := (A ∪ B) \ B) (f := (2 * ·))
  have := h.WB1; have := h.hT
  push_cast at *
  omega

/-- `2z mod m ∉ Λ`. -/
theorem q'_out {z : ℤ} (hz : z ∈ (A ∪ B) \ A) : (2 * z) % m ∉ resid (A ∪ B) m := by
  intro hq
  obtain ⟨hzW, hzA⟩ := mem_sdiff.1 hz
  have hz0 : z ≠ 0 := fun e => hzA (e ▸ h.h0A)
  have hzm : z ≠ m := fun e => hzA (e ▸ h.hmA)
  have hzb := h.Wb z hzW
  have hm0 := h.mpos
  obtain ⟨hqW, hqm⟩ := (h.memΛ).1 hq
  have hqT := h.lam_T hqW hqm
  have hqb : 0 ≤ (2 * z) % m ∧ (2 * z) % m < m :=
    ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
  have hdecomp := Int.emod_add_mul_ediv (2 * z) m
  have hq0 : (2 * z) / m = 0 ∨ (2 * z) / m = 1 := by
    have h1 : 0 ≤ (2 * z) / m := Int.ediv_nonneg (by omega) hm0.le
    have h2 : (2 * z) / m < 2 := by
      rw [Int.ediv_lt_iff_lt_mul hm0]; omega
    omega
  apply h.twoz hD1 hz
  rcases hq0 with e | e
  · rw [e, mul_zero, add_zero] at hdecomp; rw [← hdecomp]; exact hqT.1
  · rw [e, mul_one] at hdecomp; rw [← hdecomp]; exact hqT.2

/-- `q − Λ ⊆ Λᶜ` for the missing residue `q`. -/
theorem refl_q {q : ℤ} (hq : q ∉ resid ((A ∪ B) + (A ∪ B)) m) (hqb : 0 ≤ q ∧ q < m)
    {x : ℤ} (hx : x ∈ resid (A ∪ B) m) : (q - x) % m ∉ resid (A ∪ B) m := by
  intro hy
  apply hq
  rw [← h.sumΛ]
  refine mem_resid.2 ⟨x + (q - x) % m, add_mem_add hx hy, ?_⟩
  rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, add_sub_cancel,
    Int.emod_eq_of_lt hqb.1 hqb.2]

/-- `q' − x ∉ Λ` for `x ∈ Λ ∖ {z}`. -/
theorem refl_q' {z : ℤ} (hz : z ∈ (A ∪ B) \ A) {x : ℤ} (hx : x ∈ resid (A ∪ B) m) (hxz : x ≠ z) :
    ((2 * z) % m - x) % m ∉ resid (A ∪ B) m := by
  intro hy
  set y := ((2 * z) % m - x) % m
  have hm0 := h.mpos
  obtain ⟨hxW, hxm⟩ := (h.memΛ).1 hx
  obtain ⟨hyW, hym⟩ := (h.memΛ).1 hy
  have hzW := (mem_sdiff.1 hz).1
  have e : (x + y) % m = (2 * z) % m := by
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, add_sub_cancel,
      Int.emod_emod_of_dvd _ (dvd_refl m)]
  have hxy := h.single2W hD1 (add_mem_add hxW hyW) (add_mem_add hzW hzW)
    (by rw [e, show z + z = 2 * z by ring]) (by rw [e]; exact h.q'_out hD1 hz)
  have hne : x ≠ y := by
    intro hxy'; rw [← hxy'] at hxy; apply hxz; linarith
  apply h.twoz hD1 hz
  rw [show 2 * z = x + y by linarith]
  exact pair_T h.hA1 h.hB1 hxW hyW hne

end EO

end BridgePlan.Finite
