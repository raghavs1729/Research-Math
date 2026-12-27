import P.Bridge.Finite.E3Half

/-!
# Lemma E3, mixed case: one missing residue odd, the other even with one fixed point in `Λ`

`κ_o` odd, `κ_e` even, `α` the fixed point of `κ_e` in `Λ` (after swapping `A, B`), `γ = α + m/2` the
other one (not in `Λ`). Reflection in `κ_e` holds off `{α, γ}`, and with `d = κ_e − κ_o`:
every `v ∈ Λ ∖ {α}` has `v − d ∈ Λ`, while `α − d ∉ Λ` (`Λ + d = (Λ ∖ {α}) ∪ {γ}` in the source).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Building a height on reductions modulo `n` from functions on integer residues. -/
theorem hasHeightMod_of {A B : Finset ℤ} (n : ℕ) (hn : 0 < n) (φ ψ : ℤ → ℚ)
    (hadd : ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, (x + y) % n = (x' + y') % n →
      φ (x % n) + ψ (y % n) = φ (x' % n) + ψ (y' % n))
    (hnc : ∃ x ∈ A, ∃ x' ∈ A, φ (x % n) ≠ φ (x' % n)) : HasHeightMod A B n := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun z => φ (z.val : ℤ), fun z => ψ (z.val : ℤ), ?_, ?_⟩
  · intro x hx x' hx' y hy y' hy' e
    simp only [ZMod.val_intCast]
    exact hadd x hx x' hx' y hy y' hy' ((ZMod.intCast_eq_intCast_iff' _ _ n).1 e)
  · left
    obtain ⟨x, hx, x', hx', hne⟩ := hnc
    exact ⟨x, hx, x', hx', by simpa only [ZMod.val_intCast] using hne⟩

namespace E3P

variable {m α β q q' : ℤ} {W : Finset ℤ} (h : E3P m α β q q' W)
include h

/-- Reflection in an even missing residue with exactly one fixed point (`α`) in `Λ`. -/
theorem refl_mixed {κ : ℤ} (hκ : κ = q ∨ κ = q') (hfix : m ∣ 2 * α - κ) (hβ : ¬ m ∣ 2 * β - κ) :
    (α + m / 2) % m ∉ W.erase m ∧
      ∀ s, s % m ≠ α → s % m ≠ (α + m / 2) % m → (inR W m s ↔ ¬ inR W m (κ - s)) := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm0 := h.mpos; have hevm := h.even
  have hα1 := h.α1; have hα2 := h.α2
  have hcR := h.Rf_card κ
  set L := W.erase m
  set R := Rf m κ L
  set γ := (α + m / 2) % m with hγ
  have hγb : 0 ≤ γ ∧ γ < m := ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
  have hγα : γ ≠ α := by
    intro e
    have := dvd_sub_emod m (α + m / 2); rw [← hγ, e] at this
    obtain ⟨c, hc⟩ := this
    have h2 : m / 2 = m * c := by linarith
    have hm2 : m = 2 * (m / 2) := by omega
    rcases lt_trichotomy c 0 with h' | h' | h'
    · nlinarith
    · rw [h'] at h2; omega
    · nlinarith
  have hγfix : m ∣ 2 * γ - κ := by
    have := dvd_sub_emod m (α + m / 2); rw [← hγ] at this
    have e : 2 * γ - κ = (2 * α - κ) + m - 2 * (α + m / 2 - γ) := by omega
    rw [e]; exact dvd_sub (dvd_add hfix (dvd_refl m)) (dvd_mul_of_dvd_right this 2)
  have hinter : ∀ w ∈ L ∩ R, w = α := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := h.F_fix hκ hw
    rcases hw1 with e | e
    · exact e
    · exact absurd (e ▸ hw2) hβ
  have hγL : γ ∉ L := by
    intro hγL
    exact hγα (hinter γ (h.fix_mem_F hγL hγfix))
  have hγR : γ ∉ R := by
    intro hγR
    obtain ⟨v, hv, hd⟩ := h.Rf_pair κ hγR
    have hvb := hLb v hv
    have : v = γ := by
      apply eq_of_dvd_of_bounds hvb.1 hvb.2 hγb.1 hγb.2
      have := dvd_sub hd hγfix
      rwa [show γ + v - κ - (2 * γ - κ) = v - γ by ring] at this
    exact hγL (this ▸ hv)
  have hinter1 : (L ∩ R).card ≤ 1 := card_le_one.2 (fun a ha b hb => by
    rw [hinter a ha, hinter b hb])
  have hcU := card_union_add_card_inter L R
  have hIcc : (Icc 0 (m - 1)).card = m.toNat := by rw [Int.card_Icc]; omega
  have hLRe : L ∪ R = (Icc 0 (m - 1)).erase γ := by
    apply eq_of_subset_of_card_le
    · intro w hw
      refine mem_erase.2 ⟨fun e => ?_, ?_⟩
      · rcases mem_union.1 hw with hw | hw
        · exact hγL (e ▸ hw)
        · exact hγR (e ▸ hw)
      · rcases mem_union.1 hw with hw | hw
        · have := hLb w hw; exact mem_Icc.2 ⟨this.1, by omega⟩
        · have := h.Rf_bound κ hw; exact mem_Icc.2 ⟨this.1, by omega⟩
    · rw [card_erase_of_mem (mem_Icc.2 ⟨hγb.1, by omega⟩)]; omega
  refine ⟨hγL, ?_⟩
  intro s hsα hsγ
  have hs0 := Int.emod_nonneg s hm0.ne'; have hs1 := Int.emod_lt_of_pos s hm0
  rw [hinR, hinR]
  constructor
  · intro h1 h2
    have hR : s % m ∈ R := mem_image.2 ⟨(κ - s) % m, h2, by
      apply emod_eq_of_dvd hs0 hs1
      have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (κ - s)
      have := dvd_add d2 d1
      rwa [show κ - s - (κ - s) % m + (s - s % m) = κ - (κ - s) % m - s % m by ring] at this⟩
    exact hsα (hinter _ (mem_inter.2 ⟨h1, hR⟩))
  · intro h2
    have hmem : s % m ∈ L ∪ R := by rw [hLRe]; exact mem_erase.2 ⟨hsγ, mem_Icc.2 ⟨hs0, by omega⟩⟩
    rcases mem_union.1 hmem with h' | h'
    · exact h'
    · exfalso
      obtain ⟨v, hv, e⟩ := mem_image.1 h'
      apply h2
      have hvb := hLb v hv
      rw [emod_eq_of_dvd hvb.1 hvb.2 (by
        have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (κ - v)
        rw [e] at d2
        have := dvd_sub d2 d1
        rwa [show κ - v - s % m - (s - s % m) = κ - s - v by ring] at this)]
      exact hv

/-- The two structural facts of the mixed case. -/
theorem mixed_shift {κo κe : ℤ} (hκo : κo = q ∨ κo = q') (hκe : κe = q ∨ κe = q')
    (hodd : κo % 2 = 1) (hfix : m ∣ 2 * α - κe) (hβ : ¬ m ∣ 2 * β - κe) :
    (∀ v ∈ W.erase m, v ≠ α → (v - (κe - κo)) % m ∈ W.erase m) ∧
      (α - (κe - κo)) % m ∉ W.erase m := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm0 := h.mpos
  obtain ⟨hγL, hre⟩ := h.refl_mixed hκe hfix hβ
  have hro := h.refl_odd hκo hodd
  constructor
  · intro v hv hvα
    have hvb := hLb v hv
    have hvγ : v ≠ (α + m / 2) % m := fun e => hγL (e ▸ hv)
    have h1 := (hre v (by rwa [Int.emod_eq_of_lt hvb.1 hvb.2])
      (by rwa [Int.emod_eq_of_lt hvb.1 hvb.2])).1 (by rw [hinR, Int.emod_eq_of_lt hvb.1 hvb.2]; exact hv)
    have h2 := (hro (v - (κe - κo))).2 (by rwa [show κo - (v - (κe - κo)) = κe - v by ring])
    rwa [hinR] at h2
  · intro hc
    have hα := h.α1; have hα2 := h.α2
    have h1 := (hro (α - (κe - κo))).1 (by rw [hinR]; exact hc)
    apply h1
    rw [show κo - (α - (κe - κo)) = κe - α by ring]
    show (κe - α) % m ∈ W
    rw [emod_eq_of_dvd (r := α) (by omega) (by omega) (by
      rw [show κe - α - α = -(2 * α - κe) by ring]; exact dvd_neg.2 hfix)]
    exact h.αW

end E3P

end BridgePlan.Finite
