import P.Bridge.Finite.TC20

/-!
# THRESHOLD, `lem:th2uend`: the case `|K| = 4`, `k = 7` (w4.tex l.1649–1655)

`F = K ∖ {κ} = {α', y, z}`. The five sums of `F` other than `2α'` lie in `K` (four residues), so two
coincide modulo `7`; as `α', y, z` are distinct, `2y ≡ α' + z` or `2z ≡ α' + y`: `F` is a progression of
difference `d`, and `K = {2α' + jd : 1 ≤ j ≤ 4}`. Positions along `K` give a height (`end_seven`).
(The source uses Vosper's theorem for `M = K − κ`.)
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- A four-term progression modulo `7` carries positions. -/
theorem ap4_seven {K : Finset ℤ} {c d : ℤ} (hd : d % 7 ≠ 0)
    (hK : K = {(c + d) % 7, (c + 2 * d) % 7, (c + 3 * d) % 7, (c + 4 * d) % 7}) :
    ResHeight 7 K K := by
  have hg : Int.gcd d 7 = 1 := by
    have h1 : (Int.gcd d 7 : ℤ) ∣ 7 := Int.gcd_dvd_right d 7
    have h2 : (Int.gcd d 7 : ℤ) ∣ d := Int.gcd_dvd_left d 7
    have h3 : (Int.gcd d 7 : ℤ) ≤ 7 := Int.le_of_dvd (by norm_num) h1
    have h0 : 0 < (Int.gcd d 7 : ℤ) := by
      have : Int.gcd d 7 ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
      omega
    by_contra hne
    have : (Int.gcd d 7 : ℤ) ≠ 1 := by exact_mod_cast hne
    obtain ⟨t, ht⟩ := h1
    have : (Int.gcd d 7 : ℤ) = 7 := by
      interval_cases (Int.gcd d 7 : ℤ) <;> omega
    rw [this] at h2; exact hd (Int.emod_eq_zero_of_dvd h2)
  set d' := Int.gcdA d 7
  have hd' : d * d' ≡ 1 [ZMOD 7] := by
    have hb := Int.gcd_eq_gcd_ab d 7
    rw [hg] at hb
    show (d * d') % 7 = 1 % 7
    rw [show d * d' = 1 + 7 * (-(Int.gcdB d 7)) by push_cast at hb; linarith,
      Int.add_mul_emod_self_left]
  have hKb : ∀ x ∈ K, 0 ≤ x ∧ x < 7 := by
    intro x hx; rw [hK] at hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hidx : ∀ x ∈ K, (((c + 4 * d) % 7 - x) * d') % 7 < 4 := by
    intro x hx
    rw [hK] at hx; simp only [mem_insert, mem_singleton] at hx
    have key : ∀ j : ℤ, 0 ≤ j → j ≤ 3 → (((c + 4 * d) % 7 - (c + (4 - j) * d) % 7) * d') % 7 = j := by
      intro j hj0 hj3
      have : ((c + 4 * d) % 7 - (c + (4 - j) * d) % 7) * d' ≡ j [ZMOD 7] := by
        calc ((c + 4 * d) % 7 - (c + (4 - j) * d) % 7) * d'
            ≡ ((c + 4 * d) - (c + (4 - j) * d)) * d' [ZMOD 7] :=
              ((Int.mod_modEq _ 7).sub (Int.mod_modEq _ 7)).mul_right d'
          _ = j * (d * d') := by ring
          _ ≡ j * 1 [ZMOD 7] := hd'.mul_left j
          _ = j := by ring
      rw [this, Int.emod_eq_of_lt hj0 (by omega)]
    rcases hx with rfl | rfl | rfl | rfl
    · have := key 3 (by norm_num) le_rfl; ring_nf at this ⊢; omega
    · have := key 2 (by norm_num) (by norm_num); ring_nf at this ⊢; omega
    · have := key 1 (by norm_num) (by norm_num); ring_nf at this ⊢; omega
    · have := key 0 le_rfl (by norm_num); ring_nf at this ⊢; omega
  have hK2 : ∃ x ∈ K, ∃ x' ∈ K, x ≠ x' := by
    refine ⟨(c + d) % 7, by rw [hK]; simp, (c + 2 * d) % 7, by rw [hK]; simp, ?_⟩
    intro e
    have : d ≡ 0 [ZMOD 7] := by
      have e' : c + d ≡ c + 2 * d [ZMOD 7] := e
      have := e'.add_left_cancel' c
      have := (this.sub_right d); ring_nf at this; exact this.symm
    exact hd this
  exact pos_height (by norm_num) hd' hKb hidx (by norm_num) subset_rfl subset_rfl hK2

set_option maxHeartbeats 3200000 in
/-- **The case `k = 7`.** -/
theorem end_seven {K : Finset ℤ} {κ α' : ℤ} (hKb : ∀ x ∈ K, 0 ≤ x ∧ x < 7) (hκ : κ ∈ K)
    (hα' : α' ∈ K) (hα'κ : α' ≠ κ) (hK4 : K.card = 4)
    (hcl : ∀ X ∈ K, X ≠ κ → ∀ Y ∈ K, Y ≠ κ → ¬ (X = α' ∧ Y = α') → (X + Y) % 7 ∈ K) :
    ResHeight 7 K K := by
  classical
  have hF3 : (K.erase κ).card = 3 := by rw [card_erase_of_mem hκ, hK4]
  have hα'F : α' ∈ K.erase κ := mem_erase.2 ⟨hα'κ, hα'⟩
  have hF2 : ((K.erase κ).erase α').card = 2 := by rw [card_erase_of_mem hα'F, hF3]
  obtain ⟨y, z, hyz, hF2e⟩ := card_eq_two.1 hF2
  have hy : y ∈ (K.erase κ).erase α' := by rw [hF2e]; simp
  have hz : z ∈ (K.erase κ).erase α' := by rw [hF2e]; simp
  obtain ⟨hyα, hy'⟩ := mem_erase.1 hy; obtain ⟨hyκ, hyK⟩ := mem_erase.1 hy'
  obtain ⟨hzα, hz'⟩ := mem_erase.1 hz; obtain ⟨hzκ, hzK⟩ := mem_erase.1 hz'
  have hab := hKb α' hα'; have hyb := hKb y hyK; have hzb := hKb z hzK
  have s1 := hcl α' hα' hα'κ y hyK hyκ (fun e => hyα e.2)
  have s2 := hcl α' hα' hα'κ z hzK hzκ (fun e => hzα e.2)
  have s3 := hcl y hyK hyκ y hyK hyκ (fun e => hyα e.1)
  have s4 := hcl z hzK hzκ z hzK hzκ (fun e => hzα e.1)
  have s5 := hcl y hyK hyκ z hzK hzκ (fun e => hyα e.1)
  -- two of the five sums coincide
  have hcoin : (2 * y) % 7 = (α' + z) % 7 ∨ (2 * z) % 7 = (α' + y) % 7 := by
    by_contra hno; push Not at hno
    have hsub : ({(α' + y) % 7, (α' + z) % 7, (y + y) % 7, (z + z) % 7, (y + z) % 7} : Finset ℤ) ⊆ K := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    rw [hK4, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_singleton] at this
    · omega
    all_goals simp only [mem_insert, mem_singleton, not_or]
    all_goals omega
  -- `K` is a four-term progression
  rcases hcoin with e | e
  · apply ap4_seven (c := 2 * α') (d := y - α') (by omega)
    symm
    apply eq_of_subset_of_card_le
    · intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [show 2 * α' + (y - α') = α' + y by ring]; exact s1
      · rw [show (2 * α' + 2 * (y - α')) % 7 = (y + y) % 7 by ring_nf]; exact s3
      · rw [show (2 * α' + 3 * (y - α')) % 7 = (y + z) % 7 by omega]; exact s5
      · rw [show (2 * α' + 4 * (y - α')) % 7 = (z + z) % 7 by omega]; exact s4
    · rw [hK4, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      all_goals simp only [mem_insert, mem_singleton, not_or]
      all_goals omega
  · apply ap4_seven (c := 2 * α') (d := z - α') (by omega)
    symm
    apply eq_of_subset_of_card_le
    · intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [show 2 * α' + (z - α') = α' + z by ring]; exact s2
      · rw [show (2 * α' + 2 * (z - α')) % 7 = (z + z) % 7 by ring_nf]; exact s4
      · rw [show (2 * α' + 3 * (z - α')) % 7 = (y + z) % 7 by omega]; exact s5
      · rw [show (2 * α' + 4 * (z - α')) % 7 = (y + y) % 7 by omega]; exact s3
    · rw [hK4, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      all_goals simp only [mem_insert, mem_singleton, not_or]
      all_goals omega

end BridgePlan.Finite
