import P.Bridge.Finite.RigDefs
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# RIGID: integer sets with `|U + U| = 2|U| − 1`, and blocks

Two elementary facts used in the case `M = 2` of the maximizing graph (w4.tex l.453–461, with
Lemma `lem:intequal`): a finite `U ⊆ ℤ` with `|U| ≥ 2` and `|U + U| ≤ 2|U| − 1` is an arithmetic
progression (`ap_of_card_add`), and a subset `R ⊆ U` of such a progression with
`|U + R| ≤ |U| + |R| − 1` is a block of consecutive terms (`block_of_card_add`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The progression `{u + j d : j < k}`. -/
def zap (u d : ℤ) (k : ℕ) : Finset ℤ := (range k).image (fun j : ℕ => u + j * d)

theorem mem_zap {u d : ℤ} {k : ℕ} {x : ℤ} : x ∈ zap u d k ↔ ∃ j : ℕ, j < k ∧ x = u + j * d := by
  unfold zap; simp only [mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem card_zap {u d : ℤ} (hd : 0 < d) (k : ℕ) : (zap u d k).card = k := by
  unfold zap
  rw [card_image_of_injective, card_range]
  intro a b h
  have : (a : ℤ) * d = b * d := by simpa using h
  exact_mod_cast mul_right_cancel₀ hd.ne' this

theorem cd_int {U V : Finset ℤ} (hU : U.Nonempty) (hV : V.Nonempty) :
    U.card + V.card ≤ (U + V).card + 1 := by
  have := cauchy_davenport_add_of_linearOrder_isCancelAdd hU hV
  omega

theorem zap_succ (u d : ℤ) (k : ℕ) : zap u d (k + 1) = insert (u + k * d) (zap u d k) := by
  unfold zap; rw [range_add_one, image_insert]

/-- **Lemma `lem:intequal`, equality case for `U = V`.** -/
theorem ap_of_card_add : ∀ (k : ℕ) (U : Finset ℤ), U.card = k → 2 ≤ k →
    (U + U).card + 1 ≤ 2 * k → ∃ u d : ℤ, 0 < d ∧ U = zap u d k := by
  intro k
  induction k with
  | zero => intro U _ h; omega
  | succ k ih =>
    intro U hk h2 hs
    have hUn : U.Nonempty := by rw [← card_pos]; omega
    set m := U.max' hUn with hm
    set U' := U.erase m with hU'
    have hmU : m ∈ U := max'_mem U hUn
    have hU'c : U'.card = k := by rw [hU', card_erase_of_mem hmU]; omega
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · -- k = 1: two points
      have hk1 : k = 1 := by omega
      subst hk1
      obtain ⟨x, hx⟩ := card_eq_one.1 hU'c
      have hxU : x ∈ U := mem_of_mem_erase (by rw [← hU', hx]; exact mem_singleton_self x)
      have hxm : x ≠ m := by
        have : x ∈ U' := by rw [hx]; exact mem_singleton_self x
        exact ne_of_mem_erase this
      have hxlt : x < m := lt_of_le_of_ne (le_max' U x hxU) hxm
      refine ⟨x, m - x, by omega, ?_⟩
      have hUe : U = insert m U' := (insert_erase hmU).symm
      rw [hUe, hx, zap_succ, zap_succ]
      unfold zap; simp only [range_zero, image_empty, insert_empty]
      push_cast
      rw [show x + 1 * (m - x) = m by ring, show x + 0 * (m - x) = x by ring]
    · have hU'n : U'.Nonempty := by rw [← card_pos]; omega
      set m' := U'.max' hU'n with hm'
      have hm'U' : m' ∈ U' := max'_mem U' hU'n
      have hm'm : m' < m := lt_of_le_of_ne (le_max' U m' (mem_of_mem_erase hm'U'))
        (ne_of_mem_erase hm'U')
      have hbound : ∀ w ∈ U' + U', w ≤ 2 * m' := by
        intro w hw
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
        have := le_max' U' x hx; have := le_max' U' y hy; omega
      have hsub : insert (m + m') (insert (m + m) (U' + U')) ⊆ U + U := by
        intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact add_mem_add hmU (mem_of_mem_erase hm'U')
        rcases mem_insert.1 hw with rfl | hw
        · exact add_mem_add hmU hmU
        exact add_subset_add (erase_subset _ _) (erase_subset _ _) hw
      have hn1 : m + m ∉ U' + U' := fun h => by have := hbound _ h; omega
      have hn2 : m + m' ∉ insert (m + m) (U' + U') := by
        rw [mem_insert, not_or]
        exact ⟨by omega, fun h => by have := hbound _ h; omega⟩
      have hcard1 := card_le_card hsub
      rw [card_insert_of_notMem hn2, card_insert_of_notMem hn1] at hcard1
      have hcd := cd_int hU'n hU'n
      obtain ⟨u, d, hd, hU'e⟩ := ih U' hU'c hk2 (by omega)
      have hm'e : m' = u + (k - 1 : ℕ) * d := by
        apply le_antisymm
        · have : m' ∈ zap u d k := by rw [← hU'e]; exact hm'U'
          obtain ⟨j, hj, hje⟩ := mem_zap.1 this
          rw [hje]
          have : (j : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : j ≤ k - 1)
          nlinarith
        · apply le_max'
          rw [hU'e]; exact mem_zap.2 ⟨k - 1, by omega, rfl⟩
      have hmd : m = m' + d := by
        by_contra hne
        set e := m + m' - d with he
        have hprev : m' - d ∈ U' := by
          rw [hU'e]
          refine mem_zap.2 ⟨k - 2, by omega, ?_⟩
          rw [hm'e]
          have : ((k - 1 : ℕ) : ℤ) = ((k - 2 : ℕ) : ℤ) + 1 := by
            rw [show k - 1 = (k - 2) + 1 by omega]; push_cast; ring
          rw [this]; ring
        have heU : e ∈ U + U := by
          rw [he, show m + m' - d = m + (m' - d) by ring]
          exact add_mem_add hmU (mem_of_mem_erase hprev)
        have hn3 : e ∉ insert (m + m') (insert (m + m) (U' + U')) := by
          simp only [mem_insert, not_or]
          refine ⟨by omega, by omega, fun h => ?_⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · -- `m − m' < d`: a multiple of `d` strictly between `0` and `d`
            obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.1 h
            rw [hU'e] at hx hy
            obtain ⟨j1, -, rfl⟩ := mem_zap.1 hx
            obtain ⟨j2, -, rfl⟩ := mem_zap.1 hy
            have hq : m - m' = ((j1 : ℤ) + j2 + 1 - 2 * ((k - 1 : ℕ) : ℤ)) * d := by
              rw [he] at hxy; rw [hm'e] at hxy ⊢; linarith
            set q : ℤ := (j1 : ℤ) + j2 + 1 - 2 * ((k - 1 : ℕ) : ℤ)
            rcases le_or_gt q 0 with hq0 | hq0
            · nlinarith
            · nlinarith
          · have := hbound _ h; omega
        have hsub2 : insert e (insert (m + m') (insert (m + m) (U' + U'))) ⊆ U + U := by
          intro w hw
          rcases mem_insert.1 hw with rfl | hw
          · exact heU
          · exact hsub hw
        have := card_le_card hsub2
        rw [card_insert_of_notMem hn3, card_insert_of_notMem hn2,
          card_insert_of_notMem hn1] at this
        omega
      refine ⟨u, d, hd, ?_⟩
      rw [zap_succ, ← hU'e, ← insert_erase hmU, ← hU']
      congr 1
      rw [hmd, hm'e]
      have : (k : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 := by
        rw [show k = (k - 1) + 1 by omega]; push_cast; ring
      rw [this]; ring

/-- **Blocks.** A subset `R` of the progression `zap u d k` with `|zap u d k + R| ≤ k + |R| − 1`
contains every term between its least and largest elements. -/
theorem block_of_card_add {u d : ℤ} (hd : 0 < d) {k : ℕ} {R : Finset ℤ} (hRn : R.Nonempty)
    (hR : R ⊆ zap u d k) (hs : (zap u d k + R).card + 1 ≤ k + R.card) :
    ∀ s ∈ zap u d k, R.min' hRn ≤ s → s ≤ R.max' hRn → s ∈ R := by
  obtain ⟨jc, hjc, hce⟩ := mem_zap.1 (hR (min'_mem R hRn))
  obtain ⟨jc', hjc', hce'⟩ := mem_zap.1 (hR (max'_mem R hRn))
  have hle : jc ≤ jc' := by
    have := min'_le_max' R hRn
    rw [hce, hce'] at this
    have : (jc : ℤ) * d ≤ jc' * d := by linarith
    exact_mod_cast le_of_mul_le_mul_right this hd
  -- a long progression inside the sumset
  have hsub : zap (2 * u + jc * d) d (jc' - jc + k) ⊆ zap u d k + R := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_zap.1 hx
    rcases Nat.lt_or_ge j k with hjk | hjk
    · refine mem_add.2 ⟨u + j * d, mem_zap.2 ⟨j, hjk, rfl⟩, R.min' hRn, min'_mem R hRn, ?_⟩
      rw [hce]; ring
    · refine mem_add.2 ⟨u + ((jc + j - jc' : ℕ) : ℤ) * d, mem_zap.2 ⟨jc + j - jc', by omega, rfl⟩,
        R.max' hRn, max'_mem R hRn, ?_⟩
      rw [hce']
      have : ((jc + j - jc' : ℕ) : ℤ) = (jc : ℤ) + j - jc' := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; ring
  have h1 := card_le_card hsub
  rw [card_zap hd] at h1
  -- `R` fills the index interval `[jc, jc']`
  have hRsub : R ⊆ (zap u d k).filter (fun s => R.min' hRn ≤ s ∧ s ≤ R.max' hRn) := by
    intro x hx
    exact mem_filter.2 ⟨hR hx, min'_le R x hx, le_max' R x hx⟩
  have hfil : (zap u d k).filter (fun s => R.min' hRn ≤ s ∧ s ≤ R.max' hRn) ⊆
      zap (u + jc * d) d (jc' - jc + 1) := by
    intro x hx
    obtain ⟨hx1, hx2, hx3⟩ := mem_filter.1 hx
    obtain ⟨j, hj, rfl⟩ := mem_zap.1 hx1
    rw [hce] at hx2; rw [hce'] at hx3
    have a1 : jc ≤ j := by
      have : (jc : ℤ) * d ≤ j * d := by linarith
      exact_mod_cast le_of_mul_le_mul_right this hd
    have a2 : j ≤ jc' := by
      have : (j : ℤ) * d ≤ jc' * d := by linarith
      exact_mod_cast le_of_mul_le_mul_right this hd
    refine mem_zap.2 ⟨j - jc, by omega, ?_⟩
    rw [Nat.cast_sub a1]; ring
  have h2 := card_le_card hfil
  rw [card_zap hd] at h2
  have heq : R = (zap u d k).filter (fun s => R.min' hRn ≤ s ∧ s ≤ R.max' hRn) :=
    eq_of_subset_of_card_le hRsub (by omega)
  intro s hs hs1 hs2
  rw [heq]
  exact mem_filter.2 ⟨hs, hs1, hs2⟩

end BridgePlan.Finite
