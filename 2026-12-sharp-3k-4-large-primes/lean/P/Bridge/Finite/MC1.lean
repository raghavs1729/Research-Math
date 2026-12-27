import P.Bridge.Finite.Wr4
import P.Bridge.Finite.SpData
import P.Bridge.Finite.Sat
import P.Bridge.Finite.LBasic

/-!
# The missing class (w4.tex `lem:wrapchoice`): data, holes, avoidance

`MC X Y Z A B m`: an extremal failure with `X = A mod p`, `Y = B mod p`, `A ⊆ [0, m − 1]`,
`B ⊆ [0, m]`, `p = 2m − 1`, `|X| = R`, `|Z| = |Y|`, `D = P + Q` missing exactly one class `q` and no
class outside `P` doubled in `T = A + B` (the outcome of the WRAP core in SPLIT and WRAP).
Facts: `P` is the complement of `q − Q` (`MC.comp`); every hole `h ∈ [0, 2m − 1] ∖ T` gives
`−h ∈ Z` (`MC.hole`, saturation); every point of `Z` is `−h` for a hole (`MC.zhole`); avoidance
(`MC.avoid`): `t ∈ [q − m + 1, q]`, `t ≡ z + q + y` forces `t mod m ∈ Q`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- The missing-class data. -/
structure MC (X Y Z : Finset (ZMod p)) (A B : Finset ℤ) (m : ℤ) : Prop where
  wd : WD m (m - 1) X.card Y.card (trioR X Y Z + 1) A B
  ext : Extremal X Y Z
  hr : 1 ≤ trioR X Y Z
  hA : IsLift A X
  hB : IsLift B Y
  hp : (p : ℤ) = 2 * m - 1
  hZc : Z.card = Y.card
  hD : ((resid (A + B) m).card : ℤ) = m - 1
  haE : (X.card : ℤ) = trioR X Y Z + 3
  hβ : betaR (A + B) m (resid A m) = 0

namespace MC

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m : ℤ} (h : MC X Y Z A B m)
include h

theorem mpos : 0 < m := h.wd.mpos

theorem hmab : m = X.card + Y.card - 1 := by
  have := h.hp; have := h.haE; have := h.hZc
  have e : (p : ℤ) = X.card + Y.card + Z.card + trioR X Y Z := by unfold trioR; ring
  push_cast at *; omega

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

/-- `X + Y` is the image of `T`. -/
theorem image_T : (A + B).image (fun z : ℤ => (z : ZMod p)) = X + Y := image_cast_add h.hA h.hB

/-- **Holes give points of `−Z`** (saturation). -/
theorem hole {t : ℤ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * m - 1) (htT : t ∉ A + B) :
    -(t : ZMod p) ∈ Z := by
  have hm := h.mpos
  have hsat := saturated_proof X Y Z h.ext
  have hnot : (t : ZMod p) ∉ X + Y := by
    intro hm'
    rw [← h.image_T] at hm'
    obtain ⟨s, hs, es⟩ := mem_image.1 hm'
    have hsb := h.T_bd hs
    have hdvd : (p : ℤ) ∣ s - t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [es, sub_self]
    obtain ⟨k, hk⟩ := hdvd
    have hp := h.hp
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (p : ℤ) * k ≤ -p := by nlinarith
      -- `s = 0`, `t = p`
      have hs0 : s = 0 := by omega
      have ht : t = 2 * m - 1 := by omega
      apply htT; rw [ht]
      have := add_mem_add h.wd.hlA h.wd.hmB
      rwa [show m - 1 + m = 2 * m - 1 by ring] at this
    · rw [hk0, mul_zero] at hk; exact htT (by rw [show t = s by omega]; exact hs)
    · have : (p : ℤ) ≤ p * k := by nlinarith
      have ht : t = 0 := by omega
      apply htT; rw [ht]; simpa using add_mem_add h.wd.h0A h.wd.h0B
  -- saturation: `X + Y` and `−Z` cover `ℤ/p`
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
  have hp := h.hp
  obtain ⟨⟨-, -, -, hav, -⟩, -⟩ := h.ext.bad
  have hc : ((((-z).val : ℕ) : ℤ) : ZMod p) = -z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨((-z).val : ℤ), by positivity, ?_, ?_, by rw [hc, neg_neg]⟩
  · have := ZMod.val_lt (-z); omega
  · intro hT
    have : ((((-z).val : ℤ)) : ZMod p) ∈ X + Y := by
      rw [← h.image_T]; exact mem_image_of_mem _ hT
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
    have hX : ((q - t : ℤ) : ZMod p) ∈ X := by rw [← h.hA.1]; exact mem_image_of_mem _ hsA
    have hY : ((y : ℤ) : ZMod p) ∈ Y := by rw [← h.hB.1]; exact mem_image_of_mem _ hy
    apply hav _ hX _ hY z hz
    push_cast; rw [he]; ring
  have hsP : q - t ∉ resid A m := fun hP => hsA ((h.memP hs0 hs1).1 hP)
  have := (not_iff_not.2 (h.comp hq0 hqm hqD hs0 hs1)).1 hsP
  push Not at this
  rwa [sub_sub_cancel] at this

end MC

end BridgePlan.Finite
