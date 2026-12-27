import P.Bridge.Finite.Wr4
import P.Bridge.Finite.SpData
import P.Bridge.Finite.Sat
import P.Bridge.Finite.LBasic

/-!
# The missing class in general (w4.tex `thm:minimum`, Step 3): data, holes, points of `Z`

`MG X Y Z A B m a E`: integer sets `A ⊆ [0, m − 1]`, `B ⊆ [0, m]` forming the WRAP core data with
`l = m − 1`, `|A| = a = E + 2`, `m = a + b − 1`, `D = P + Q` missing exactly one class, no class
outside `P` doubled in `T = A + B`; an extremal failure `(X, Y, Z)` with `A mod p ⊆ X`, `B` a lift
of `Y`, `p ≤ 2m − 1`, and the hole condition: no `t ∈ [0, 2m − 1] ∖ T` reduces into `X + Y`.
This covers `thm:minimum` with `d = 0` (`A` the lift of `X`, `p = 2m − e`) and with `d = 1`
(`A` the lift without its maximum `m`, `p = 2m − e + 1`). As in `MC`: `P` is the complement of
`q − Q` (`MG.comp`), holes give points of `−Z` (`MG.hole`), every point of `Z` comes from a hole
(`MG.zhole`), avoidance (`MG.avoid`), and the points of `Z` are `−q`, `−q − m` or the inner or
outer point of some `y ∈ Q ∖ 0` (`MG.zcases`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- The general missing-class data. -/
structure MG (X Y Z : Finset (ZMod p)) (A B : Finset ℤ) (m a E : ℤ) : Prop where
  wd : WD m (m - 1) a Y.card E A B
  ext : Extremal X Y Z
  hAX : ∀ x ∈ A, ((x : ℤ) : ZMod p) ∈ X
  hB : IsLift B Y
  hp1 : (p : ℤ) + 1 ≤ 2 * m
  hmab : m = a + Y.card - 1
  hD : ((resid (A + B) m).card : ℤ) = m - 1
  haE : a = E + 2
  hβ : betaR (A + B) m (resid A m) = 0
  hhole : ∀ t : ℤ, 0 ≤ t → t ≤ 2 * m - 1 → t ∉ A + B → (t : ZMod p) ∉ X + Y

namespace MG

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m a E : ℤ} (h : MG X Y Z A B m a E)
include h

theorem mpos : 0 < m := h.wd.mpos


theorem T_bd {s : ℤ} (hs : s ∈ A + B) : 0 ≤ s ∧ s ≤ 2 * m - 1 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
  have := h.wd.hA x hx; have := h.wd.hB y hy
  constructor <;> omega

/-- No class outside `P` is doubled. -/
theorem hdb {s : ℤ} (hs0 : 0 ≤ s) (hs1 : s < m) (hsP : s ∉ resid A m) :
    ¬ (s ∈ A + B ∧ s + m ∈ A + B) := by
  rintro ⟨h1, h2⟩
  have hcd := card_double_le (A + B) m (resid A m)
  rw [h.hβ] at hcd
  have hmem : s ∈ ((resid (A + B) m) \ resid A m).filter (fun s => 2 ≤ (fib (A + B) m s).card) := by
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨s, h1, Int.emod_eq_of_lt hs0 hs1⟩, hsP⟩, ?_⟩
    have := card_le_card (show ({s, s + m} : Finset ℤ) ⊆ fib (A + B) m s by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      unfold fib; rw [mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨h1, Int.emod_eq_of_lt hs0 hs1⟩
      · exact ⟨h2, by rw [Int.add_emod_right, Int.emod_eq_of_lt hs0 hs1]⟩)
    rwa [card_pair (by have := h.mpos; omega)] at this
  have := card_pos.2 ⟨s, hmem⟩
  omega

/-- Residues in `[0, m)` of `A`. -/
theorem memP {s : ℤ} (hs0 : 0 ≤ s) (hs1 : s < m) : s ∈ resid A m ↔ s ∈ A := by
  constructor
  · intro hs
    obtain ⟨x, hx, ex⟩ := mem_resid.1 hs
    rwa [← ex, h.wd.A_emod hx]
  · intro hs; exact mem_resid.2 ⟨s, hs, Int.emod_eq_of_lt hs0 hs1⟩

/-- **`P` is the complement of `q − Q`.** -/
theorem comp {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m) {s : ℤ}
    (hs0 : 0 ≤ s) (hs1 : s < m) : s ∈ resid A m ↔ (q - s) % m ∉ resid B m := by
  have hm := h.mpos
  have hsum : resid (A + B) m = resid (resid A m + resid B m) m := (resid_add A B m).symm
  have disj : ∀ s ∈ resid A m, (q - s) % m ∉ resid B m := by
    intro s hs hq
    apply hqD
    rw [hsum]
    refine mem_resid.2 ⟨s + (q - s) % m, add_mem_add hs hq, ?_⟩
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, add_sub_cancel,
      Int.emod_eq_of_lt hq0 hqm]
  constructor
  · exact disj s
  · intro hns
    -- counting: `P` fills the complement
    set N := (Ico 0 m).filter (fun s => (q - s) % m ∈ resid B m) with hN
    have hNc : N.card = (resid B m).card := by
      have : N = (resid B m).image (fun y => (q - y) % m) := by
        ext s'; simp only [hN, mem_filter, mem_Ico, mem_image]
        constructor
        · rintro ⟨⟨h0, h1⟩, hy⟩
          refine ⟨(q - s') % m, hy, ?_⟩
          rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod, sub_sub_cancel,
            Int.emod_eq_of_lt h0 h1]
        · rintro ⟨y, hy, rfl⟩
          have hyb := resid_bd hm hy
          refine ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩, ?_⟩
          rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod, sub_sub_cancel,
            Int.emod_eq_of_lt hyb.1 hyb.2]; exact hy
      rw [this]
      apply card_image_of_injOn
      intro y hy y' hy' e
      have hyb := resid_bd hm hy; have hyb' := resid_bd hm hy'
      simp only at e
      have e2 : (q - (q - y) % m) % m = (q - (q - y') % m) % m := by rw [e]
      rwa [Int.sub_emod q ((q - y) % m), Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod,
        sub_sub_cancel, Int.emod_eq_of_lt hyb.1 hyb.2, Int.sub_emod q ((q - y') % m),
        Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod, sub_sub_cancel,
        Int.emod_eq_of_lt hyb'.1 hyb'.2] at e2
    have hPsub : resid A m ⊆ Ico 0 m \ N := by
      intro s' hs'
      exact mem_sdiff.2 ⟨mem_Ico.2 (resid_bd hm hs'), fun hN' => disj s' hs' (mem_filter.1 hN').2⟩
    have hcard : (Ico 0 m \ N).card ≤ (resid A m).card := by
      rw [card_sdiff_of_subset (filter_subset _ _), hNc]
      have hcP := h.wd.cardP; have hcQ := h.wd.cardQ; have := h.hmab
      have : ((Ico (0 : ℤ) m).card : ℤ) = m := by rw [Int.card_Ico]; simp; omega
      omega
    have heq := eq_of_subset_of_card_le hPsub hcard
    rw [heq]
    exact mem_sdiff.2 ⟨mem_Ico.2 ⟨hs0, hs1⟩, fun hN' => hns (mem_filter.1 hN').2⟩

/-- `T` reduces into `X + Y`. -/
theorem T_sub {s : ℤ} (hs : s ∈ A + B) : ((s : ℤ) : ZMod p) ∈ X + Y := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
  have hY : ((y : ℤ) : ZMod p) ∈ Y := by rw [← h.hB.1]; exact mem_image_of_mem _ hy
  push_cast; exact add_mem_add (h.hAX x hx) hY

/-- **Holes give points of `−Z`** (saturation). -/
theorem hole {t : ℤ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * m - 1) (htT : t ∉ A + B) :
    -(t : ZMod p) ∈ Z := by
  have hnot := h.hhole t ht0 ht1 htT
  have hsat := saturated_proof X Y Z h.ext
  obtain ⟨⟨-, -, -, hav, -⟩, -⟩ := h.ext.bad
  have hd : Disjoint (X + Y) (Z.image (fun z => -z)) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
    obtain ⟨z, hz, hze⟩ := mem_image.1 hw'
    exact hav x hx y hy z hz (by rw [← neg_neg z, hze]; ring)
  have hcu := card_union_of_disjoint hd
  rw [card_image_of_injective _ neg_injective] at hcu
  have huniv : (X + Y) ∪ Z.image (fun z => -z) = univ := by
    apply eq_univ_of_card
    rw [hcu, ZMod.card]
    have : ((X + Y).card : ℤ) + Z.card = p := by linarith
    exact_mod_cast this
  have : (t : ZMod p) ∈ (X + Y) ∪ Z.image (fun z => -z) := by rw [huniv]; exact mem_univ _
  rcases mem_union.1 this with h1 | h1
  · exact absurd h1 hnot
  · obtain ⟨z, hz, hze⟩ := mem_image.1 h1
    rw [← hze, neg_neg]; exact hz

/-- **Every point of `Z` comes from a hole.** -/
theorem zhole {z : ZMod p} (hz : z ∈ Z) :
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ 2 * m - 2 ∧ t ∉ A + B ∧ z = -(t : ZMod p) := by
  have hp := h.hp1
  obtain ⟨⟨-, -, -, hav, -⟩, -⟩ := h.ext.bad
  have hc : ((((-z).val : ℕ) : ℤ) : ZMod p) = -z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨((-z).val : ℤ), by positivity, ?_, ?_, by rw [hc, neg_neg]⟩
  · have := ZMod.val_lt (-z); omega
  · intro hT
    have := h.T_sub hT
    rw [hc] at this
    obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 this
    exact hav x hx y hy z hz (by rw [e]; ring)

/-- **Avoidance.** -/
theorem avoid {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m) {t : ℤ}
    (ht0 : q - m + 1 ≤ t) (ht1 : t ≤ q) {z : ZMod p} (hz : z ∈ Z) {y : ℤ} (hy : y ∈ B)
    (he : (t : ZMod p) = z + q + y) : t % m ∈ resid B m := by
  have hm := h.mpos
  obtain ⟨⟨-, -, -, hav, -⟩, -⟩ := h.ext.bad
  have hs0 : 0 ≤ q - t := by omega
  have hs1 : q - t < m := by omega
  have hsA : q - t ∉ A := by
    intro hsA
    have hX : ((q - t : ℤ) : ZMod p) ∈ X := h.hAX _ hsA
    have hY : ((y : ℤ) : ZMod p) ∈ Y := by rw [← h.hB.1]; exact mem_image_of_mem _ hy
    apply hav _ hX _ hY z hz
    push_cast; rw [he]; ring
  have hsP : q - t ∉ resid A m := fun hP => hsA ((h.memP hs0 hs1).1 hP)
  have := (not_iff_not.2 (h.comp hq0 hqm hqD hs0 hs1)).1 hsP
  push Not at this
  rwa [sub_sub_cancel] at this

/-- A class `w ∉ P`, `w ≠ q`: one representative in `T`. -/
theorem class_rep {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m) {w : ℤ} (hw0 : 0 ≤ w)
    (hw1 : w < m) (hwq : w ≠ q) : w ∈ A + B ∨ w + m ∈ A + B := by
  obtain ⟨s, hs, es⟩ := mem_resid.1 (hDall w hw0 hw1 hwq)
  have hsb := h.T_bd hs
  have hm := h.mpos
  by_cases hsm : s < m
  · left; rw [Int.emod_eq_of_lt hsb.1 hsm] at es; rw [← es]; exact hs
  · right
    have e1 : (s - m) % m = s - m := Int.emod_eq_of_lt (by omega) (by omega)
    have e2 : (s - m) % m = s % m := by
      rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl m)]
    have : s % m = s - m := by omega
    rw [this] at es
    rw [show w + m = s by omega]; exact hs

theorem point_outer {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) {y : ℤ} (hy1 : 1 ≤ y) (hym : y < m)
    (hout : q - y + m ∉ A + B) : ((y : ZMod p) - m - q) ∈ Z := by
  have := h.hole (t := q - y + m) (by omega) (by omega) hout
  convert this using 1; push_cast; ring

theorem point_inner_lt {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    {y : ℤ} (hyB : y ∈ resid B m) (hy1 : 1 ≤ y) (hyq : y < q) (hin : q - y + m ∈ A + B) :
    ((y : ZMod p) - q) ∈ Z := by
  have hwP : q - y ∉ resid A m := by
    rw [h.comp hq0 hqm hqD (by omega) (by omega), sub_sub_cancel,
      Int.emod_eq_of_lt (by omega) (by omega)]
    exact not_not.2 hyB
  have hwT : q - y ∉ A + B := fun hT => h.hdb (by omega) (by omega) hwP ⟨hT, hin⟩
  have := h.hole (t := q - y) (by omega) (by omega) hwT
  convert this using 1; push_cast; ring

theorem point_inner_gt {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    {y : ℤ} (hyB : y ∈ resid B m) (hyq : q < y) (hym : y < m) (hin : q - y + m ∈ A + B) :
    ((y : ZMod p) - 2 * m - q) ∈ Z := by
  have hwP : q - y + m ∉ resid A m := by
    rw [h.comp hq0 hqm hqD (by omega) (by omega),
      show q - (q - y + m) = y - m by ring, Int.sub_emod, Int.emod_self, sub_zero,
      Int.emod_emod_of_dvd _ (dvd_refl m), Int.emod_eq_of_lt (by omega) hym]
    exact not_not.2 hyB
  have hwT : q - y + m + m ∉ A + B := fun hT => h.hdb (by omega) (by omega) hwP ⟨hin, hT⟩
  have := h.hole (t := q - y + m + m) (by omega) (by omega) hwT
  convert this using 1; push_cast; ring

/-- **The points of `Z`.** -/
theorem zcases {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m) {z : ZMod p} (hz : z ∈ Z) :
    z = -(q : ZMod p) ∨ z = -((q : ZMod p) + m) ∨
      ∃ y ∈ resid B m, 1 ≤ y ∧ y < m ∧
        ((q - y + m ∉ A + B ∧ z = (y : ZMod p) - m - q) ∨
          (q - y + m ∈ A + B ∧ y < q ∧ z = (y : ZMod p) - q) ∨
          (q - y + m ∈ A + B ∧ q < y ∧ z = (y : ZMod p) - 2 * m - q)) := by
  have hm := h.mpos
  obtain ⟨t, ht0, ht1, htT, rfl⟩ := h.zhole hz
  -- the class of `t`
  obtain ⟨w, hw0, hw1, ht⟩ : ∃ w, 0 ≤ w ∧ w < m ∧ (t = w ∨ t = w + m) := by
    by_cases htm : t < m
    · exact ⟨t, ht0, htm, Or.inl rfl⟩
    · exact ⟨t - m, by omega, by omega, Or.inr (by ring)⟩
  have hwP : w ∉ resid A m := by
    intro hwP
    have hwA : w ∈ A := (h.memP hw0 hw1).1 hwP
    rcases ht with rfl | rfl
    · exact htT (by simpa using add_mem_add hwA h.wd.h0B)
    · exact htT (add_mem_add hwA h.wd.hmB)
  by_cases hwq : w = q
  · rcases ht with rfl | rfl
    · left; rw [hwq]
    · right; left; rw [hwq]; push_cast; ring
  · right; right
    have hyQ := (not_iff_not.2 (h.comp hq0 hqm hqD hw0 hw1)).1 hwP
    push Not at hyQ
    have hrep := h.class_rep hq0 hqm hqD hDall hw0 hw1 hwq
    have hw0' : w ≠ 0 := fun h0 => hwP (by rw [h0]; exact h.wd.zeroP)
    rcases lt_or_gt_of_ne hwq with hwlt | hwgt
    · -- `y = q − w < q`
      have hy : (q - w) % m = q - w := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hy] at hyQ
      refine ⟨q - w, hyQ, by omega, by omega, ?_⟩
      rw [show q - (q - w) + m = w + m by ring]
      rcases ht with e | e
      · rw [e] at htT ⊢
        have hin : w + m ∈ A + B := hrep.resolve_left htT
        right; left; refine ⟨hin, by omega, ?_⟩; push_cast; ring
      · rw [e] at htT ⊢
        left; refine ⟨htT, ?_⟩; push_cast; ring
    · -- `y = q − w + m > q`
      have hy : (q - w) % m = q - w + m := by
        have e1 : (q - w + m) % m = q - w + m := Int.emod_eq_of_lt (by omega) (by omega)
        have e2 : (q - w + m) % m = (q - w) % m := Int.add_emod_right _ _
        omega
      rw [hy] at hyQ
      refine ⟨q - w + m, hyQ, by omega, by omega, ?_⟩
      rw [show q - (q - w + m) + m = w by ring]
      rcases ht with e | e
      · rw [e] at htT ⊢
        left; refine ⟨htT, ?_⟩; push_cast; ring
      · rw [e] at htT ⊢
        have hin : w ∈ A + B := hrep.resolve_right htT
        right; right; refine ⟨hin, by omega, ?_⟩; push_cast; ring

end MG

end BridgePlan.Finite
