import P.Bridge.Finite.W4bCover
import P.Bridge.Finite.W4bLStatement

/-!
# Unequal diameters at loss two (`UnequalHyp`) from input (I5) and Lemma L

`UnequalDataHyp` is input (I5) of w4b.tex at `e = 2` (UNEQUAL): for a normalized lift of loss two with
`l < m`, `|A| = a = r + 3` (the least size), `|B| = c`, `m = a + b`, `p = 2m − 3`, `m − 2 ≤ l`, the
reduction of `T` modulo `m` misses exactly one residue and no residue outside `A` has two
representatives. Lemma L (`LemmaL`) then gives a cover, excluded by `cover_excl`; its other two
alternatives are excluded by `FourRunsHyp` (as `m < p`) and by rigidity.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- Input (I5) of w4b.tex at loss two (UNEQUAL). -/
def UnequalDataHyp : Prop :=
  ∀ X Y Z : Finset (ZMod p), Extremal X Y Z → X.card ≤ Y.card → Y.card ≤ Z.card →
    10 ≤ trioR X Y Z →
    ∀ (A B : Finset ℤ) (l m : ℤ) (u t t' : ZMod p),
      (IsNormLift X Y 2 A B l m u t t' ∨ IsNormLift Y X 2 A B l m u t t') → Rigid A B → l < m →
        A.card = X.card ∧ (A.card : ℤ) = trioR X Y Z + 3 ∧ B.card = Z.card ∧
        m = A.card + B.card ∧ (p : ℤ) = 2 * m - 3 ∧ m - 2 ≤ l ∧
        ((resid (A + B) m).card : ℤ) = m - 1 ∧
        (∀ s, 0 ≤ s → s < m → s ∉ A → ¬ (s ∈ A + B ∧ s + m ∈ A + B))

/-- Few ordinary runs of a normalized lift contradict four runs modulo `p` (Lemma `lem:w4b-runs`). -/
theorem not_fewRuns {S1 S2 : Finset (ZMod p)} (hfr : ∀ d : ZMod p, d ≠ 0 → 4 ≤ runs S1 d ∧ 4 ≤ runs S2 d)
    {A B : Finset ℤ} {m : ℤ} {u t t' : ZMod p} (hu : u ≠ 0) (hmp : m < p)
    (hLA : IsLift A (S1.image (aff u t))) (hLB : IsLift B (S2.image (aff u t'))) :
    ¬ FewRuns A B m := by
  rintro ⟨d, hd1, hdm, hrd⟩
  have hdp : ((d.toNat : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdv
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hd' : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hc : ((d : ℤ) : ZMod p) = ((d.toNat : ℕ) : ZMod p) := by rw [← hd']; push_cast; rfl
  rcases hrd with hrd | hrd
  · have h1 := runs_image_le (p := p) A d
    rw [hLA.1, runs_aff S1 hu t, hc] at h1
    have h2 := (hfr (u * ((d.toNat : ℕ) : ZMod p)) (mul_ne_zero hu hdp)).1
    omega
  · have h1 := runs_image_le (p := p) B d
    rw [hLB.1, runs_aff S2 hu t', hc] at h1
    have h2 := (hfr (u * ((d.toNat : ℕ) : ZMod p)) (mul_ne_zero hu hdp)).2
    omega

theorem unequal_core (hL : LemmaL) (hL2 : LossGeTwoHyp p) (hF : FourRunsHyp p)
    (hS : SaturatedHyp p) {S1 S2 Z : Finset (ZMod p)} (h : Extremal S1 S2 Z)
    (h1 : S1.card ≤ Z.card) (h2 : Z.card ≤ S2.card) (hr : 10 ≤ trioR S1 S2 Z)
    (A B : Finset ℤ) (l m : ℤ) (u t t' : ZMod p) (hN : IsNormLift S1 S2 2 A B l m u t t')
    (hR : Rigid A B) (hlt : l < m)
    (ha : (A.card : ℤ) = trioR S1 S2 Z + 3) (hb : B.card = Z.card) (hm : m = A.card + B.card)
    (hp : (p : ℤ) = 2 * m - 3) (hl : m - 2 ≤ l) (hres : ((resid (A + B) m).card : ℤ) = m - 1)
    (hdb : ∀ s, 0 ≤ s → s < m → s ∉ A → ¬ (s ∈ A + B ∧ s + m ∈ A + B)) : False := by
  obtain ⟨hu, hA, hB, h0A, hlA, h0B, hmB, -, hgcd, hLA, hLB, hloss⟩ := hN
  have hcA : A.card = S1.card := by
    rw [hLA.2, card_image_of_injective _ (aff_injective hu t)]
  have hsat := hS S1 S2 Z h
  have himg := image_add_aff A B S1 S2 u t t' hLA.1 hLB.1
  have hresp : ((resid (A + B) (p : ℤ)).card : ℤ) = (S1 + S2).card := by
    unfold resid
    rw [card_resid_eq (p := p), himg, card_image_of_injective _ (aff_injective hu _)]
  have hnf := not_fewRuns (m := m) (hF S1 S2 Z h) hu (by omega) hLA hLB
  have e1 : (13 : ℤ) ≤ A.card := by omega
  have e2 : (A.card : ℤ) ≤ B.card := by rw [hcA, hb]; exact_mod_cast h1
  have e3 : ((A + B).card : ℤ) = m + A.card - 1 := by omega
  have e4 : ((resid (A + B) (p : ℤ)).card : ℤ) + 2 = (A + B).card := by omega
  obtain ⟨w, hw⟩ := hL l m A.card B.card p A B e1 hA hB h0A hlA h0B hmB hl hlt rfl rfl
    e2 hm hp e3 e4 hres hdb hgcd hR hnf
  refine cover_excl hL2 h h1 h2 hr A l u t t' hu hA hLA (by omega) (w : ZMod p) ?_
  intro s hs
  have hs' : ((s.val : ℤ)) % (p : ℤ) ∉ resid (A + B) (p : ℤ) := by
    intro hm'
    obtain ⟨z, hz, e⟩ := mem_image.1 hm'
    apply hs
    rw [← himg]
    refine mem_image.2 ⟨z, hz, ?_⟩
    have := (ZMod.intCast_eq_intCast_iff' z (s.val : ℤ) p).2 e
    rw [this]; simp
  obtain ⟨j, hj0, hj1, hj⟩ := hw _ hs'
  refine ⟨j, hj0, hj1, ?_⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.dvd_of_emod_eq_zero hj)
  push_cast at this
  rw [ZMod.natCast_zmod_val] at this
  linear_combination -this

/-- **`UnequalHyp`** from input (I5), Lemma L and the exclusions. -/
theorem unequal_of (hL : LemmaL) (hD : UnequalDataHyp p) (hL2 : LossGeTwoHyp p) (hF : FourRunsHyp p)
    (hS : SaturatedHyp p) : UnequalHyp p := by
  intro X Y Z h hab hbc hr A B l m u t t' hor hR hlt
  obtain ⟨hcA, ha, hb, hm, hp, hl, hres, hdb⟩ := hD X Y Z h hab hbc hr A B l m u t t' hor hR hlt
  rcases hor with hN | hN
  · have hcB : B.card = Y.card := by
      rw [hN.2.2.2.2.2.2.2.2.2.2.1.2, card_image_of_injective _ (aff_injective hN.1 t')]
    exact unequal_core hL hL2 hF hS h (by omega) (by omega) hr A B l m u t t' hN hR hlt ha hb hm hp
      hl hres hdb
  · have hcA' : A.card = Y.card := by
      rw [hN.2.2.2.2.2.2.2.2.2.1.2, card_image_of_injective _ (aff_injective hN.1 t)]
    have hcB : B.card = X.card := by
      rw [hN.2.2.2.2.2.2.2.2.2.2.1.2, card_image_of_injective _ (aff_injective hN.1 t')]
    exact unequal_core hL hL2 hF hS h.swap12 (by omega) (by omega)
      (by rw [trioR_swap12]; exact hr) A B l m u t t' hN hR hlt (by rw [trioR_swap12]; exact ha)
      hb hm hp hl hres hdb

end BridgePlan.Finite
