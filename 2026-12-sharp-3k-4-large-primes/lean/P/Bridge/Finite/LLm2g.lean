import P.Bridge.Finite.LLm2a
import P.Bridge.Finite.LLm2e

/-!
# Lemma L, the case `l = m − 2`: the aperiodic end, first part (w4b l.1259–1264)

With `|A''| + |B''| ≤ |S| + 1` (Kneser without period): `ε = 2`, `b = a`, `|S| = n − 2`, `ρ₁(B) = 4`
(`aper_data`). For two residues `q₁ ≠ q₂` missing from the sum of a pair of sizes adding to `n − 1`,
the second set has at most one `d`-end, `d = q₂ − q₁` (`ends_le_one`). `B'' = B mod n` has at most two
cyclic `1`-starts and two cyclic `1`-ends (`cstarts_le`, `cends_le`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem sub_sub_emod_self {n : ℤ} (q y : ℤ) (hy0 : 0 ≤ y) (hy1 : y < n) : (q - (q - y) % n) % n = y := by
  rw [Int.emod_def (q - y) n, show q - (q - y - n * ((q - y) / n)) = y + n * ((q - y) / n) by ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt hy0 hy1]

/-- Two missing residues of a pair of sizes adding to `n − 1`: at most one `d`-end. -/
theorem ends_le_one {P Q : Finset ℤ} {n q1 q2 : ℤ} (hn : 0 < n) (hP : ∀ x ∈ P, 0 ≤ x ∧ x < n)
    (hQ : ∀ y ∈ Q, 0 ≤ y ∧ y < n) (hc : (P.card : ℤ) + Q.card + 1 = n)
    (hq1 : 0 ≤ q1 ∧ q1 < n) (hq2 : 0 ≤ q2 ∧ q2 < n)
    (hm1 : ∀ x ∈ P, ∀ y ∈ Q, (x + y) % n ≠ q1) (hm2 : ∀ x ∈ P, ∀ y ∈ Q, (x + y) % n ≠ q2) :
    (cends Q n ((q2 - q1) % n)).card ≤ 1 := by
  set C := Ico 0 n \ P
  have hPI : P ⊆ Ico 0 n := fun x hx => mem_Ico.2 (hP x hx)
  have hC : (C.card : ℤ) = n - P.card := by
    have := card_sdiff_add_card_eq_card hPI
    rw [Int.card_Ico, sub_zero] at this
    have : ((C.card + P.card : ℕ) : ℤ) = ((n.toNat : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; omega
  have hinj : ∀ q : ℤ, Set.InjOn (fun y => (q - y) % n) (Q : Set ℤ) := by
    intro q y hy y' hy' e
    have hy := hQ y hy; have hy' := hQ y' hy'
    have e1 := sub_sub_emod_self (n := n) q y hy.1 hy.2
    have e2 := sub_sub_emod_self (n := n) q y' hy'.1 hy'.2
    simp only at e
    rw [← e1, ← e2, e]
  have hsubC : ∀ q : ℤ, 0 ≤ q → q < n → (∀ x ∈ P, ∀ y ∈ Q, (x + y) % n ≠ q) →
      Q.image (fun y => (q - y) % n) ⊆ C := by
    intro q h0 h1 hm z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    refine mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, fun hx => ?_⟩
    apply hm _ hx y hy
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.add_emod,
      show q - y + y = q by ring, Int.emod_eq_of_lt h0 h1]
  set I1 := Q.image (fun y => (q1 - y) % n)
  set I2 := Q.image (fun y => (q2 - y) % n)
  have hI1 : I1.card = Q.card := card_image_of_injOn (hinj q1)
  have hI2 : I2.card = Q.card := card_image_of_injOn (hinj q2)
  have hU : (I1 ∪ I2).card ≤ C.card := card_le_card (union_subset (hsubC q1 hq1.1 hq1.2 hm1) (hsubC q2 hq2.1 hq2.2 hm2))
  have hUI := card_union_add_card_inter I1 I2
  have hmap : (I1 ∩ I2).image (fun z => (q1 - z) % n) ⊆
      Q.filter (fun y => (y + (q2 - q1) % n) % n ∈ Q) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz1
    obtain ⟨y', hy', e⟩ := mem_image.1 hz2
    have hyb := hQ y hy; have hyb' := hQ y' hy'
    rw [sub_sub_emod_self q1 y hyb.1 hyb.2]
    refine mem_filter.2 ⟨hy, ?_⟩
    have : (y + (q2 - q1) % n) % n = y' := by
      have e2 := sub_sub_emod_self (n := n) q2 y' hyb'.1 hyb'.2
      rw [e] at e2
      rw [← e2]
      have h1 : y + (q2 - q1) % n ≡ y + (q2 - q1) [ZMOD n] :=
        Int.ModEq.add_left y (Int.mod_modEq (q2 - q1) n)
      have h2 : q2 - (q1 - y) % n ≡ q2 - (q1 - y) [ZMOD n] :=
        Int.ModEq.sub_left q2 (Int.mod_modEq (q1 - y) n)
      have h3 : y + (q2 - q1) = q2 - (q1 - y) := by ring
      exact h1.trans (h3 ▸ h2.symm)
    rw [this]; exact hy'
  have hinj2 : Set.InjOn (fun z => (q1 - z) % n) ((I1 ∩ I2 : Finset ℤ) : Set ℤ) := by
    intro z hz z' hz' e
    have hb : ∀ w ∈ I1, 0 ≤ w ∧ w < n := fun w hw => by
      obtain ⟨y, -, rfl⟩ := mem_image.1 hw
      exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
    have hz1 := hb z (mem_inter.1 hz).1; have hz1' := hb z' (mem_inter.1 hz').1
    have e1 := sub_sub_emod_self (n := n) q1 z hz1.1 hz1.2
    have e2 := sub_sub_emod_self (n := n) q1 z' hz1'.1 hz1'.2
    simp only at e
    rw [← e1, ← e2, e]
  have hcm := card_le_card hmap
  rw [card_image_of_injOn hinj2] at hcm
  have hsp := card_filter_add_card_filter_not (s := Q) (p := fun y => (y + (q2 - q1) % n) % n ∈ Q)
  have : cends Q n ((q2 - q1) % n) = Q.filter (fun y => ¬ (y + (q2 - q1) % n) % n ∈ Q) := rfl
  rw [this]
  omega

namespace M2

variable {l m a b p : ℤ} {A B : Finset ℤ} (h : M2 l m a b p A B)
include h

/-- Kneser without period: the sizes. -/
theorem aper_data
    (hb : ((resid A (m - 3)).card : ℤ) + (resid B (m - 3)).card ≤ (resid (A + B) (m - 3)).card + 1) :
    b = a ∧ (3 : ℤ) ∈ B ∧ m - 3 ∈ B ∧ ((resid (A + B) (m - 3)).card : ℤ) = m - 5 ∧ zruns B 1 = 4 := by
  obtain ⟨ha, hab, hm, hl, hm26⟩ := h.basics
  have hA := h.cardA; have hB := h.cardB; have hSle := h.S_le; have hloss := h.loss
  have hT := h.hT; have hρ := h.rho.1
  have hε2 : ((({0, 3} : Finset ℤ)).filter (fun y => y ∈ B ∧ y + (m - 3) ∈ B)).card ≤ 2 := by
    have := card_filter_le ({0, 3} : Finset ℤ) (fun y => y ∈ B ∧ y + (m - 3) ∈ B)
    rw [card_pair (by norm_num)] at this; exact this
  have hε : ((({0, 3} : Finset ℤ)).filter (fun y => y ∈ B ∧ y + (m - 3) ∈ B)).card = 2 := by omega
  have hmem : ∀ y ∈ ({0, 3} : Finset ℤ), y ∈ B ∧ y + (m - 3) ∈ B := by
    have heq := eq_of_subset_of_card_le (filter_subset (fun y => y ∈ B ∧ y + (m - 3) ∈ B)
      ({0, 3} : Finset ℤ)) (by rw [card_pair (by norm_num)]; omega)
    intro y hy
    rw [← heq] at hy; exact (mem_filter.1 hy).2
  refine ⟨by omega, (hmem 3 (by simp)).1, by simpa using (hmem 0 (by simp)).2, by omega, by omega⟩

/-- Points of `B mod n` are points of `B`, except possibly `1` (when `3 ∈ B`). -/
theorem memB' (h3B : (3 : ℤ) ∈ B) {r : ℤ} (hr : r ∈ resid B (m - 3)) (h0 : 0 ≤ r)
    (h1 : r < m - 3) (hr1 : r ≠ 1) : r ∈ B := by
  obtain ⟨y, hy, e⟩ := mem_resid.1 hr
  have hyb := h.hBb y hy; have := h.basics
  by_cases hyn : y < m - 3
  · rw [Int.emod_eq_of_lt hyb.1 hyn] at e; rw [← e]; exact hy
  · have e' : y % (m - 3) = y - (m - 3) := by
      rw [show y = (y - (m - 3)) + (m - 3) * 1 by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]; ring
    rw [e'] at e
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with e1 | e1 | e1 | e1
    · rw [e1]; exact h.ld.h0B
    · exact absurd e1 hr1
    · exact absurd (by rw [show m - 1 = y by omega]; exact hy) h.hm1B
    · rw [e1]; exact h3B

theorem memB_resid {y : ℤ} (hy : y ∈ B) (h0 : 0 ≤ y) (h1 : y < m - 3) : y ∈ resid B (m - 3) :=
  mem_resid.2 ⟨y, hy, Int.emod_eq_of_lt h0 h1⟩

/-- At most two cyclic `1`-starts of `B mod n`. -/
theorem cstarts_le (h3B : (3 : ℤ) ∈ B) (hnB : m - 3 ∈ B) (hρ : zruns B 1 = 4) :
    (cstarts (resid B (m - 3)) (m - 3) 1).card ≤ 2 := by
  obtain ⟨ha, hab, hm, hl, hm26⟩ := h.basics
  have hnp : 0 < m - 3 := by omega
  set St := B.filter (fun x => x - 1 ∉ B)
  have hSt : St.card = 4 := hρ
  have hmSt : m ∈ St := mem_filter.2 ⟨h.ld.hmB, h.hm1B⟩
  have h0St : (0 : ℤ) ∈ St := mem_filter.2 ⟨h.ld.h0B, fun h' => by have := h.hBb _ h'; omega⟩
  have key : ∀ x ∈ cstarts (resid B (m - 3)) (m - 3) 1, x ∈ St ∧ x < m - 3 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have hxb := resid_bd hnp hx1
    have hx1' : x ≠ 1 := by
      rintro rfl; apply hx2; simpa using memB_resid h h.ld.h0B le_rfl hnp
    have hxB := h.memB' h3B hx1 hxb.1 hxb.2 hx1'
    refine ⟨mem_filter.2 ⟨hxB, fun h' => hx2 ?_⟩, hxb.2⟩
    have := h.hBb _ h'
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact memB_resid h h' (by omega) (by omega)
  by_cases h0c : (0 : ℤ) ∈ cstarts (resid B (m - 3)) (m - 3) 1
  · have hnSt : m - 3 ∈ St := mem_filter.2 ⟨hnB, fun h' => by
      apply (mem_filter.1 h0c).2
      rw [show (0 : ℤ) - 1 = (m - 3 - 1) + (m - 3) * (-1) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      exact memB_resid h h' (by omega) (by omega)⟩
    have hsub : cstarts (resid B (m - 3)) (m - 3) 1 ⊆ (St.erase m).erase (m - 3) := by
      intro x hx
      obtain ⟨h1, h2⟩ := key x hx
      exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, h1⟩⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨by omega, hnSt⟩), card_erase_of_mem hmSt, hSt] at this
    omega
  · have hsub : cstarts (resid B (m - 3)) (m - 3) 1 ⊆ (St.erase m).erase 0 := by
      intro x hx
      obtain ⟨h1, h2⟩ := key x hx
      exact mem_erase.2 ⟨fun e => h0c (e ▸ hx), mem_erase.2 ⟨by omega, h1⟩⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨by omega, h0St⟩), card_erase_of_mem hmSt, hSt] at this
    omega

/-- At most two cyclic `1`-ends of `B mod n`. -/
theorem cends_le (h3B : (3 : ℤ) ∈ B) (hnB : m - 3 ∈ B) (hρ : zruns B 1 = 4) :
    (cends (resid B (m - 3)) (m - 3) 1).card ≤ 2 := by
  classical
  obtain ⟨ha, hab, hm, hl, hm26⟩ := h.basics
  have hnp : 0 < m - 3 := by omega
  set En := B.filter (fun x => x + 1 ∉ B)
  have hEn : En.card = 4 := by rw [← hρ, zruns_eq_zends]; rfl
  have hmEn : m ∈ En := mem_filter.2 ⟨h.ld.hmB, fun h' => by have := h.hBb _ h'; omega⟩
  have h0En : (0 : ℤ) ∈ En := mem_filter.2 ⟨h.ld.h0B, by simpa using h.h1B⟩
  set φ : ℤ → ℤ := fun x => if x ∈ B then x else m - 2
  have key : ∀ x ∈ cends (resid B (m - 3)) (m - 3) 1, φ x ∈ En ∧ φ x ≠ m ∧
      (φ x = x ∨ (φ x = m - 2 ∧ x = 1)) ∧ (x ∈ B → φ x = x) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have hxb := resid_bd hnp hx1
    by_cases hxB : x ∈ B
    · have hφ : φ x = x := if_pos hxB
      rw [hφ]
      refine ⟨mem_filter.2 ⟨hxB, fun h' => hx2 ?_⟩, by omega, Or.inl rfl, fun _ => rfl⟩
      by_cases hx3 : x + 1 = m - 3
      · rw [hx3, Int.emod_self]; exact memB_resid h h.ld.h0B le_rfl hnp
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]
        exact memB_resid h h' (by omega) (by omega)
    · have hφ : φ x = m - 2 := if_neg hxB
      rw [hφ]
      have hx1' : x = 1 := by
        by_contra hc; exact hxB (h.memB' h3B hx1 hxb.1 hxb.2 hc)
      obtain ⟨y, hy, e⟩ := mem_resid.1 hx1
      have hyb := h.hBb y hy
      have hy' : y = m - 2 := by
        by_cases hyn : y < m - 3
        · rw [Int.emod_eq_of_lt hyb.1 hyn] at e; exact absurd (e ▸ hy) (hx1' ▸ hxB)
        · have : y % (m - 3) = y - (m - 3) := by
            rw [show y = (y - (m - 3)) + (m - 3) * 1 by ring, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by omega)]; ring
          omega
      refine ⟨mem_filter.2 ⟨hy' ▸ hy, by rw [show m - 2 + 1 = m - 1 by ring]; exact h.hm1B⟩,
        by omega, Or.inr ⟨rfl, hx1'⟩, fun h' => absurd h' hxB⟩
  have hinj : Set.InjOn φ (cends (resid B (m - 3)) (m - 3) 1 : Set ℤ) := by
    intro x hx x' hx' e
    have hxb := resid_bd hnp (mem_filter.1 hx).1
    have hxb' := resid_bd hnp (mem_filter.1 hx').1
    rcases (key x hx).2.2.1 with e1 | ⟨e1, f1⟩ <;> rcases (key x' hx').2.2.1 with e2 | ⟨e2, f2⟩ <;>
      omega
  by_cases h0c : (0 : ℤ) ∈ cends (resid B (m - 3)) (m - 3) 1
  · have hnEn : m - 3 ∈ En := mem_filter.2 ⟨hnB, fun h' => by
      apply (mem_filter.1 h0c).2
      rw [show (0 : ℤ) + 1 = (m - 3 + 1) + (m - 3) * (-1) by ring, Int.add_mul_emod_self_left]
      exact mem_resid.2 ⟨_, h', rfl⟩⟩
    have hmaps : ∀ x ∈ cends (resid B (m - 3)) (m - 3) 1, φ x ∈ (En.erase m).erase (m - 3) := by
      intro x hx
      obtain ⟨h1, h2, h3, -⟩ := key x hx
      have hxb := resid_bd hnp (mem_filter.1 hx).1
      exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨h2, h1⟩⟩
    have := card_le_card_of_injOn φ hmaps hinj
    rw [card_erase_of_mem (mem_erase.2 ⟨by omega, hnEn⟩), card_erase_of_mem hmEn, hEn] at this
    omega
  · have hmaps : ∀ x ∈ cends (resid B (m - 3)) (m - 3) 1, φ x ∈ (En.erase m).erase 0 := by
      intro x hx
      obtain ⟨h1, h2, h3, h4⟩ := key x hx
      refine mem_erase.2 ⟨fun e => ?_, mem_erase.2 ⟨h2, h1⟩⟩
      rcases h3 with e3 | ⟨e3, -⟩
      · have : x = 0 := by omega
        subst this; exact h0c hx
      · omega
    have := card_le_card_of_injOn φ hmaps hinj
    rw [card_erase_of_mem (mem_erase.2 ⟨by omega, h0En⟩), card_erase_of_mem hmEn, hEn] at this
    omega

end M2

end BridgePlan.Finite
