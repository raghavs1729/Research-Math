import P.Bridge.Finite.Common
import P.Bridge.Finite.Triangle

/-!
# Lemma E3, case `f_q + f_{q'} = 2`: the cut at zero (w4b.tex, proof of `lem:w4b-E3`)

Integer form: `W ⊆ [0, m]`, `0, m ∈ W`, `|W| = a + 1`, `a ≥ 10`, at least `a − 2` pairs `(w, w + h)` of
residues of `Λ` (`1 ≤ h ≤ m/2`), and `X + Y ⊆ W` for the two halves `X`, `Y` of the cut (in the source
this follows from uniqueness of representations outside `Λ`; checked in the caller). Then `W`
has at most three runs in some step `≤ m`. The external input is the integer `3k − 4` theorem in the
form of w4.tex Lemma `lem:integer` (progression conclusion), taken as the named hypothesis `IntegerAP`.
(For `a ≥ 10` one always has `|X| ≥ 4`, so the case `|X| = 2` of the source does not occur.)
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

open Classical in
/-- w4.tex Lemma `lem:integer` (Bardaji–Grynkiewicz, Theorem A and Corollary 2), progression part:
`δ = 1` iff `U, V` are translates of each other. -/
def IntegerAP : Prop :=
  ∀ U V : Finset ℤ, U.Nonempty → V.Nonempty →
    ((U + V).card : ℤ) ≤ U.card + V.card + min (U.card : ℤ) V.card - 3 -
      (if ∃ t, V = U.image (· + t) then 1 else 0) →
    ∃ c e : ℤ, 0 < e ∧ ∀ i : ℕ, i + 1 < U.card + V.card → c + i * e ∈ U + V

theorem zpairs_card_le {W : Finset ℤ} {e a : ℤ} (hc : (W.card : ℤ) = a + 1) (hr : 3 < zruns W e) :
    ((zpairs W e).card : ℤ) ≤ a - 3 := by
  have := card_zpairs_add_zends W e
  rw [← zruns_eq_zends] at this
  omega

theorem cut (hAP : IntegerAP) (m a h : ℤ) (W : Finset ℤ) (ha : 10 ≤ a) (hm : m = 2 * a)
    (sub : InIcc W m) (h0 : (0 : ℤ) ∈ W) (hmW : m ∈ W) (hc : (W.card : ℤ) = a + 1)
    (hh1 : 1 ≤ h) (hh2 : 2 * h ≤ m)
    (hpairs : a - 2 ≤ (((W.erase m).filter (fun v => (v + h) % m ∈ W)).card : ℤ))
    (hXYW : ∀ x z, x ∈ W → x + h ∈ W → 0 ≤ x → x ≤ m - h → z ∈ W → z + m - h ∈ W → 1 ≤ z →
      z ≤ h - 1 → x + z ∈ W) :
    ∃ e, 1 ≤ e ∧ e ≤ m ∧ zruns W e ≤ 3 := by
  by_contra hno
  push Not at hno
  have hpc : ∀ e, 1 ≤ e → e ≤ m → ((zpairs W e).card : ℤ) ≤ a - 3 :=
    fun e h1 h2 => zpairs_card_le hc (hno e h1 h2)
  have hpc' : ∀ e Z, 1 ≤ e → e ≤ m → Z ⊆ W → (∀ z ∈ Z, z + e ∈ W) → (Z.card : ℤ) ≤ a - 3 := by
    intro e Z h1 h2 hZ hZe
    have := card_le_card (show Z ⊆ zpairs W e from fun z hz => mem_filter.2 ⟨hZ hz, hZe z hz⟩)
    have := hpc e h1 h2; omega
  have hm0 : 0 < m := by omega
  set X := W.filter (fun x => x ≤ m - h ∧ x + h ∈ W) with hX
  set Y := W.filter (fun z => 1 ≤ z ∧ z ≤ h - 1 ∧ z + m - h ∈ W) with hY
  -- `|X| + |Y| ≥ a − 2`
  have hXY : a - 2 ≤ (X.card : ℤ) + Y.card := by
    have hsub : (W.erase m).filter (fun v => (v + h) % m ∈ W) ⊆ X ∪ Y.image (· + (m - h)) := by
      intro v hv
      simp only [mem_filter, mem_erase] at hv
      obtain ⟨⟨hvm, hvW⟩, hvh⟩ := hv
      have hvb := sub v hvW
      rcases le_or_gt (v + h) m with e | e
      · refine mem_union_left _ (mem_filter.2 ⟨hvW, by omega, ?_⟩)
        rcases lt_or_eq_of_le e with e | e
        · rwa [Int.emod_eq_of_lt (by omega) e] at hvh
        · rw [e]; exact hmW
      · refine mem_union_right _ (mem_image.2 ⟨v + h - m, mem_filter.2 ⟨?_, by omega, by omega,
          by rw [show v + h - m + m - h = v by ring]; exact hvW⟩, by ring⟩)
        rwa [show (v + h) % m = v + h - m from
          emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩] at hvh
    have := card_le_card hsub
    have h2 := card_union_le X (Y.image (· + (m - h)))
    have h3 := card_image_le (s := Y) (f := (· + (m - h)))
    omega
  -- `2|Y| ≤ a − 1`
  have hY2 : 2 * (Y.card : ℤ) ≤ a - 1 := by
    have hsub : Y ∪ Y.image (· + (m - h)) ⊆ (W.erase 0).erase m := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · rw [hY, mem_filter] at hz
        exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hz.1⟩⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        rw [hY, mem_filter] at hy
        exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega,
          by rw [show y + (m - h) = y + m - h by ring]; exact hy.2.2.2⟩⟩
    have hdisj : Disjoint Y (Y.image (· + (m - h))) := by
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz'
      rw [hY, mem_filter] at hz hy; omega
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective _),
      card_erase_of_mem (mem_erase.2 ⟨by omega, hmW⟩), card_erase_of_mem h0] at this
    omega
  have hX4 : 4 ≤ (X.card : ℤ) := by omega
  -- `X + S ⊆ W`
  have hXW : ∀ x ∈ X, x ∈ W ∧ x + h ∈ W ∧ 0 ≤ x ∧ x ≤ m - h := by
    intro x hx; rw [hX, mem_filter] at hx
    exact ⟨hx.1, hx.2.2, (sub x hx.1).1, hx.2.1⟩
  have hXY' : ∀ x ∈ X, ∀ z ∈ Y, x + z ∈ W := by
    intro x hx z hz
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hXW x hx
    rw [hY, mem_filter] at hz
    exact hXYW x z hx1 hx2 hx3 hx4 hz.1 hz.2.2.2 hz.2.1 hz.2.2.1
  set S := insert 0 (insert h Y) with hS
  have hSY : (S.card : ℤ) = Y.card + 2 := by
    have h1 : h ∉ Y := by intro hh; rw [hY, mem_filter] at hh; omega
    have h2 : (0 : ℤ) ∉ insert h Y := by
      rw [mem_insert]; push Not; refine ⟨by omega, fun hh => ?_⟩; rw [hY, mem_filter] at hh; omega
    rw [hS, card_insert_of_notMem h2, card_insert_of_notMem h1]; push_cast; ring
  have hXS : X + S ⊆ W := by
    intro t ht
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_add.1 ht
    rw [hS, mem_insert, mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · rw [add_zero]; exact (hXW x hx).1
    · exact (hXW x hx).2.1
    · exact hXY' x hx z hz
  -- the three cases
  by_cases hY0 : Y = ∅
  · -- `S = {0, h}`: `X` gives `a − 2` pairs at difference `h`
    have := hpc' h X hh1 (by omega) (fun x hx => (hXW x hx).1) (fun x hx => (hXW x hx).2.1)
    rw [hY0, card_empty] at hXY; omega
  obtain ⟨y0, hy0⟩ := ne_empty_iff_nonempty.1 hY0
  have hy0' := hy0; rw [hY, mem_filter] at hy0'
  by_cases hY1 : Y.card = 1
  · -- `S = {0, y₀, h}`
    have hYe : Y = {y0} := by
      obtain ⟨b, hb⟩ := card_eq_one.1 hY1; rw [hb] at hy0 ⊢; rw [mem_singleton.1 hy0]
    have hXa : a - 3 ≤ (X.card : ℤ) := by rw [hY1] at hXY; push_cast at hXY; omega
    have hy0X : ∀ x ∈ X, x + y0 ∈ W := fun x hx => hXY' x hx y0 hy0
    by_cases h2y : h = 2 * y0
    · -- `X + {0, y₀}` gives `|X| + 1` pairs at difference `y₀`
      have hsub : X ∪ X.image (· + y0) ⊆ W := by
        intro w hw; rcases mem_union.1 hw with hw | hw
        · exact (hXW w hw).1
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw; exact hy0X x hx
      have hstep : ∀ w ∈ X ∪ X.image (· + y0), w + y0 ∈ W := by
        intro w hw; rcases mem_union.1 hw with hw | hw
        · exact hy0X w hw
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
          rw [show x + y0 + y0 = x + h by omega]; exact (hXW x hx).2.1
      have hc1 := hpc' y0 _ (by omega) (by omega) hsub hstep
      -- `|X ∪ (X + y₀)| ≥ |X| + 1`: the maximum of `X` plus `y₀` is new
      obtain ⟨xm, hxm, hmax⟩ := X.exists_max_image id (card_pos.1 (by omega))
      have hnew : xm + y0 ∉ X := fun h' => by have := hmax _ h'; simp at this; omega
      have : X.card + 1 ≤ (X ∪ X.image (· + y0)).card := by
        rw [← card_insert_of_notMem hnew]
        apply card_le_card
        intro w hw; rcases mem_insert.1 hw with rfl | hw
        · exact mem_union_right _ (mem_image.2 ⟨xm, hxm, rfl⟩)
        · exact mem_union_left _ hw
      omega
    -- closure and the triangle bound
    have hP1 : zpairs W y0 = X := by
      symm; apply eq_of_subset_of_card_le
      · intro x hx; exact mem_filter.2 ⟨(hXW x hx).1, hy0X x hx⟩
      · have := hpc y0 (by omega) (by omega); omega
    have hP2 : zpairs W h = X := by
      symm; apply eq_of_subset_of_card_le
      · intro x hx; exact mem_filter.2 ⟨(hXW x hx).1, (hXW x hx).2.1⟩
      · have := hpc h hh1 (by omega); omega
    have hP3 : zpairs W (h - y0) = X.image (· + y0) := by
      symm; apply eq_of_subset_of_card_le
      · intro w hw; obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
        exact mem_filter.2 ⟨hy0X x hx,
          (by rw [show x + y0 + (h - y0) = x + h by ring]; exact (hXW x hx).2.1)⟩
      · rw [card_image_of_injective _ (add_left_injective _)]
        have := hpc (h - y0) (by omega) (by omega); omega
    have hcl : TriClosed W y0 h := by
      constructor
      · intro x hx hxu
        have : x ∈ zpairs W y0 := mem_filter.2 ⟨hx, hxu⟩
        rw [hP1] at this; exact (hXW x this).2.1
      · intro x hx hxv
        have : x ∈ zpairs W h := mem_filter.2 ⟨hx, hxv⟩
        rw [hP2] at this; exact hy0X x this
      · intro x hxu hxv
        have : x + y0 ∈ zpairs W (h - y0) :=
          mem_filter.2 ⟨hxu, by rw [show x + y0 + (h - y0) = x + h by ring]; exact hxv⟩
        rw [hP3] at this
        obtain ⟨x', hx', e⟩ := mem_image.1 this
        rw [show x = x' by linarith]; exact (hXW x' hx').1
    have hz := card_zpairs_add_zends W y0
    rw [hP1] at hz
    have hzk : zends W y0 ≤ 4 := by omega
    have := two_card_le y0 h (by omega) (by omega) 4 W hcl hzk
    omega
  -- `|S| ≥ 4`: the integer `3k − 4` theorem
  have hS4 : 4 ≤ (S.card : ℤ) := by
    have : 2 ≤ Y.card := by
      rcases (show Y.card = 0 ∨ Y.card = 1 ∨ 2 ≤ Y.card by omega) with e | e | e
      · exact absurd (card_eq_zero.1 e) hY0
      · exact absurd e hY1
      · exact e
    omega
  have hXSc : ((X + S).card : ℤ) ≤ a + 1 := by have := card_le_card hXS; omega
  have hXne : X.Nonempty := card_pos.1 (by omega)
  have hSne : S.Nonempty := ⟨0, mem_insert_self _ _⟩
  obtain ⟨c, e, he, hAPc⟩ := hAP X S hXne hSne (by
    split_ifs with htr
    · obtain ⟨t, ht⟩ := htr
      have : S.card = X.card := by rw [ht, card_image_of_injective _ (add_left_injective _)]
      have h5 : 5 ≤ (X.card : ℤ) := by omega
      rw [min_eq_left (by omega)]; omega
    · rcases le_total (X.card : ℤ) S.card with e | e
      · rw [min_eq_left e]; omega
      · rw [min_eq_right e]; omega)
  -- `|X| + |S| − 2 ≥ a − 2` pairs at difference `e`
  set n := X.card + S.card
  have hAPW : ∀ i : ℕ, i + 1 < n → c + i * e ∈ W := fun i hi => hXS (hAPc i hi)
  have he_m : e ≤ m := by
    have h1 := sub _ (hAPW 0 (by omega)); have h2 := sub _ (hAPW 1 (by omega))
    push_cast at h1 h2; omega
  have hc2 := hpc' e ((range (n - 2)).image (fun i : ℕ => c + i * e)) he he_m
    (by intro w hw; obtain ⟨i, hi, rfl⟩ := mem_image.1 hw; rw [mem_range] at hi
        exact hAPW i (by omega))
    (by intro w hw; obtain ⟨i, hi, rfl⟩ := mem_image.1 hw; rw [mem_range] at hi
        have := hAPW (i + 1) (by omega); push_cast at this ⊢
        rwa [show c + (i + 1) * e = c + i * e + e by ring] at this)
  rw [card_image_of_injective _ (fun i j hij => by
    have : (i : ℤ) * e = j * e := by linarith
    exact_mod_cast mul_right_cancel₀ he.ne' this), card_range] at hc2
  have : (n : ℤ) ≥ a := by
    have := hSY; simp only [n]; push_cast; omega
  omega

end BridgePlan.Finite
