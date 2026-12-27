import P.Bridge.Finite.RigProp1
import P.Bridge.Finite.RigProj

/-!
# RIGID: Proposition `prop:rigid`

`prop_rigid`: under the pair hypotheses an integer additive height on `(X, Y)` is either constant on
both sets or injective on both (w4.tex l.375–471). Compression (`ccomp_add_sub`), the projection step
(`proj_translate`) giving translated compressions and `|X + Y| = 3a − 3`, a shift of `g` making the
compressions equal, the maximizing graph (`cols_hub`), and the translation step (`rig_translate`)
contradicting the first correction.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem mem_image_add_iff {S : Finset (ℤ × ℤ)} {t w : ℤ × ℤ} :
    w ∈ S.image (· + t) ↔ w - t ∈ S := by
  rw [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; simpa using hz
  · intro h; exact ⟨w - t, h, by simp⟩

theorem cfib_card_pos_of_mem {X : Finset (ZMod p)} {f : ZMod p → ℤ} {x : ZMod p} (hx : x ∈ X) :
    0 < (cfib (hgraph X f) (f x)).card :=
  card_pos.2 ⟨x, mem_cfib_hgraph.2 ⟨hx, rfl⟩⟩

theorem cfib_card_le {X : Finset (ZMod p)} {f : ZMod p → ℤ} (i : ℤ) :
    (cfib (hgraph X f) i).card ≤ X.card := card_le_card (cfib_hgraph_sub X f i)

/-- **Proposition `prop:rigid`.** -/
theorem prop_rigid (hV : VosperHyp p) (hI : IntDiamHyp) {X Y : Finset (ZMod p)}
    (hXY : PairHyp X Y) {f g : ZMod p → ℤ} (hfg : IntHeight X Y f g) :
    ((∀ x ∈ X, ∀ x' ∈ X, f x = f x') ∧ ∀ y ∈ Y, ∀ y' ∈ Y, g y = g y') ∨
      (Set.InjOn f X ∧ Set.InjOn g Y) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnc, hni⟩ := hcon
  obtain ⟨h4X, h4Y, hsp, hsb, htr⟩ := hXY
  set A := hgraph X f with hA
  set B := hgraph Y g with hB
  set P := ccomp A with hPdef
  set Q := ccomp B with hQdef
  have hcd : ∀ u v, (cfib A u).Nonempty → (cfib B v).Nonempty →
      (cfib A u).card + (cfib B v).card ≤ (cfib (A + B) (u + v)).card + 1 :=
    fun u v hu hv => hgraph_cd' hsp u v hu hv
  have hPQs : (P + Q).card ≤ (X + Y).card := by
    have := card_ccomp_add_le hcd; rwa [card_hgraph_add hfg] at this
  have hPc : P.card = X.card := by rw [hPdef, card_ccomp, hA, card_hgraph]
  have hQc : Q.card = Y.card := by rw [hQdef, card_ccomp, hB, card_hgraph]
  have memP : ∀ z, z ∈ P ↔ 0 ≤ z.2 ∧ z.2 < (cfib A z.1).card := fun z => mem_ccomp
  have memQ : ∀ z, z ∈ Q ↔ 0 ≤ z.2 ∧ z.2 < (cfib B z.1).card := fun z => mem_ccomp
  set Bd : ℤ := X.card + Y.card with hBd
  have bP : ∀ z ∈ P, 0 ≤ z.2 ∧ z.2 < Bd := by
    intro z hz
    have := (memP z).1 hz
    have : (cfib A z.1).card ≤ X.card := cfib_card_le _
    constructor <;> omega
  have bQ : ∀ z ∈ Q, 0 ≤ z.2 ∧ z.2 < Bd := by
    intro z hz
    have := (memQ z).1 hz
    have : (cfib B z.1).card ≤ Y.card := cfib_card_le _
    constructor <;> omega
  have hXn : X.Nonempty := by rw [← card_pos]; omega
  have hYn : Y.Nonempty := by rw [← card_pos]; omega
  have hPn : P.Nonempty := by rw [← card_pos]; omega
  have hQn : Q.Nonempty := by rw [← card_pos]; omega
  -- a vertical step
  have two_of : ∀ {Z : Finset (ZMod p)} {h : ZMod p → ℤ}, ¬ Set.InjOn h Z →
      ∃ i : ℤ, 2 ≤ (cfib (hgraph Z h) i).card := by
    intro Z h hn
    simp only [Set.InjOn, not_forall] at hn
    obtain ⟨x, hx, x', hx', he, hne⟩ := hn
    refine ⟨h x, ?_⟩
    have hsub : ({x, x'} : Finset (ZMod p)) ⊆ cfib (hgraph Z h) (h x) := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact mem_cfib_hgraph.2 ⟨hx, rfl⟩
      · rw [mem_singleton.1 hw]; exact mem_cfib_hgraph.2 ⟨hx', he.symm⟩
    have := card_le_card hsub
    rwa [card_pair hne] at this
  have hstep : (∃ z ∈ P, (z.1, z.2 + 1) ∈ P) ∨ (∃ z ∈ Q, (z.1, z.2 + 1) ∈ Q) := by
    rcases not_and_or.1 hni with h | h
    · obtain ⟨i, hi⟩ : ∃ i, 2 ≤ (cfib A i).card := two_of h
      left; refine ⟨(i, 0), (memP _).2 ⟨le_rfl, by simp only; omega⟩, (memP _).2 ⟨?_, ?_⟩⟩ <;>
        simp only <;> omega
    · obtain ⟨i, hi⟩ : ∃ i, 2 ≤ (cfib B i).card := two_of h
      right; refine ⟨(i, 0), (memQ _).2 ⟨le_rfl, by simp only; omega⟩, (memQ _).2 ⟨?_, ?_⟩⟩ <;>
        simp only <;> omega
  -- two columns
  have hdiff : (∃ z ∈ P, ∃ z' ∈ P, z.1 ≠ z'.1) ∨ (∃ z ∈ Q, ∃ z' ∈ Q, z.1 ≠ z'.1) := by
    rcases not_and_or.1 hnc with h | h
    · simp only [not_forall] at h
      obtain ⟨x, hx, x', hx', hne⟩ := h
      left
      exact ⟨(f x, 0), (memP _).2 ⟨le_rfl, by simp only; exact_mod_cast cfib_card_pos_of_mem hx⟩,
        (f x', 0), (memP _).2 ⟨le_rfl, by simp only; exact_mod_cast cfib_card_pos_of_mem hx'⟩,
        hne⟩
    · simp only [not_forall] at h
      obtain ⟨y, hy, y', hy', hne⟩ := h
      right
      exact ⟨(g y, 0), (memQ _).2 ⟨le_rfl, by simp only; exact_mod_cast cfib_card_pos_of_mem hy⟩,
        (g y', 0), (memQ _).2 ⟨le_rfl, by simp only; exact_mod_cast cfib_card_pos_of_mem hy'⟩,
        hne⟩
  have hs : ((P + Q).card : ℤ) ≤ P.card + Q.card + min (P.card : ℤ) Q.card - 3 := by
    rw [hPc, hQc]; have : ((P + Q).card : ℤ) ≤ (X + Y).card := by exact_mod_cast hPQs
    linarith
  obtain ⟨⟨t, hQt⟩, hPQe⟩ := proj_translate hI P Q hPn hQn Bd bP bQ hstep hdiff hs
  have hcardPQ : P.card = Q.card := by
    rw [hQt, card_image_of_injective _ (add_left_injective t)]
  have haXY : X.card = Y.card := by omega
  rw [← hcardPQ, min_self] at hPQe
  have hsEq : (X + Y).card = (P + Q).card := by
    have : ((X + Y).card : ℤ) ≤ X.card + Y.card + min (X.card : ℤ) Y.card - 3 := hsb
    rw [haXY, min_self] at this
    rw [hPc, haXY] at hPQe
    have : ((P + Q).card : ℤ) ≤ (X + Y).card := by exact_mod_cast hPQs
    omega
  have hnotT : ¬ IsTranslate X Y := by
    intro hT
    have := htr hT
    rw [haXY, min_self] at this
    rw [hPc, haXY] at hPQe
    omega
  -- the vertical component of `t` vanishes
  have ht2 : t.2 = 0 := by
    obtain ⟨x, hx⟩ := hXn
    obtain ⟨y, hy⟩ := hYn
    have h1 : (f x, (0 : ℤ)) + t ∈ Q := by
      rw [hQt]; exact mem_image_of_mem _ ((memP _).2 ⟨le_rfl, by
        simp only; exact_mod_cast cfib_card_pos_of_mem hx⟩)
    have h2 : (g y, (0 : ℤ)) ∈ Q := (memQ _).2 ⟨le_rfl, by
      simp only; exact_mod_cast cfib_card_pos_of_mem hy⟩
    rw [hQt, mem_image_add_iff] at h2
    have a1 := ((memQ _).1 h1).1
    have a2 := ((memP _).1 h2).1
    simp only [Prod.snd_add, Prod.snd_sub] at a1 a2
    omega
  -- shift `g`
  set g' : ZMod p → ℤ := fun y => g y - t.1 with hg'
  have hfg' : IntHeight X Y f g' := by
    intro x hx x' hx' y hy y' hy' he
    have := hfg x hx x' hx' y hy y' hy' he
    simp only [hg']; linarith
  have hcfib' : ∀ j, cfib (hgraph Y g') j = cfib B (j + t.1) := by
    intro j; ext y
    rw [mem_cfib_hgraph, mem_cfib_hgraph]
    simp only [hg']
    constructor
    · rintro ⟨hy, he⟩; exact ⟨hy, by omega⟩
    · rintro ⟨hy, he⟩; exact ⟨hy, by omega⟩
  have heq : ccomp (hgraph X f) = ccomp (hgraph Y g') := by
    ext z
    rw [mem_ccomp (A := hgraph Y g'), hcfib']
    change z ∈ P ↔ _
    have : (0 ≤ z.2 ∧ z.2 < (cfib B (z.1 + t.1)).card) ↔ (z.1 + t.1, z.2) ∈ Q := (memQ (z.1 + t.1, z.2)).symm
    rw [this, hQt, mem_image_add_iff]
    have : (z.1 + t.1, z.2) - t = z := by
      ext <;> simp [ht2]
    rw [this]
  have hPQ2 : (P + Q).card = (P + P).card := by
    have : P + Q = (P + P).image (· + t) := by
      ext w
      rw [mem_image_add_iff, mem_add, mem_add]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [hQt, mem_image_add_iff] at hb
        exact ⟨a, ha, b - t, hb, by abel⟩
      · rintro ⟨a, ha, b, hb, he⟩
        refine ⟨a, ha, b + t, ?_, ?_⟩
        · rw [hQt]; exact mem_image_of_mem _ hb
        · rw [← add_assoc, he]; abel
    rw [this, card_image_of_injective _ (add_left_injective t)]
  -- the maximizing graph
  have hIcols : ∀ z ∈ P, z.1 ∈ X.image f := by
    intro z hz
    have := (memP z).1 hz
    have hne : (cfib A z.1).Nonempty := by rw [← card_pos]; omega
    obtain ⟨x, hx⟩ := hne
    rw [mem_cfib_hgraph] at hx
    exact mem_image.2 ⟨x, hx.1, hx.2⟩
  have hhub : Hub (X.image f) (fun i => (cfib (hgraph X f) i).card) := by
    refine cols_hub (P := P) memP ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_cfib_hgraph] at hx
      exact hi (mem_image.2 ⟨x, hx.1, hx.2⟩)
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      exact cfib_card_pos_of_mem hx
    · have : ∃ z ∈ P, ∃ z' ∈ P, z.1 ≠ z'.1 := by
        rcases hdiff with h | ⟨z, hz, z', hz', hne⟩
        · exact h
        · rw [hQt, mem_image_add_iff] at hz hz'
          exact ⟨z - t, hz, z' - t, hz', by simp only [Prod.fst_sub]; omega⟩
      obtain ⟨z, hz, z', hz', hne⟩ := this
      exact one_lt_card.2 ⟨z.1, hIcols z hz, z'.1, hIcols z' hz', hne⟩
    · have : ∃ z ∈ P, (z.1, z.2 + 1) ∈ P := by
        rcases hstep with h | ⟨z, hz, hz1⟩
        · exact h
        · rw [hQt, mem_image_add_iff] at hz hz1
          refine ⟨z - t, hz, ?_⟩
          convert hz1 using 1
          ext <;> simp [ht2]
      obtain ⟨z, hz, hz1⟩ := this
      refine ⟨z.1, hIcols z hz, ?_⟩
      show 2 ≤ (cfib A z.1).card
      have := (memP _).1 hz
      have := (memP _).1 hz1
      simp only at this
      omega
    · rw [← hPQ2]
      rw [hPc, haXY] at hPQe
      rw [hPc]
      omega
  exact hnotT (rig_translate hV hfg' hsp heq (by rw [hsEq, hPQ2]) hhub)

end BridgePlan.Finite
