import P.Bridge.Finite.UqBig3
import P.Bridge.Finite.Th2
import P.Bridge.Finite.Sat
import P.Bridge.Finite.W4bUnequal
import P.Bridge.Finite.SpFinal

/-!
# UNEQUAL: end of the proof of `prop:unequal`, and input (I5) `UnequalDataHyp`

`UD.core`: `D` is aperiodic (`per_false`), `|D| ≥ a + b − 2` (Kneser), `|D| ≠ a + b − 2` (`crit_false`), so
`|D| = a + b − 1` and `β = 0` (budget); `m ≤ a + b + 1` (`big_false`) and `m ≠ a + b + 1` (`CutsConf`, Lemma
`lem:uneqcuts`), so `m = a + b`.

`unequalData_proof`: from a normalized lift of loss two with `l < m` (either disjunct), `SE.lt_false`
(Theorem `thm:minimum`(a)) gives `|A| = r + 3`; saturation and `SE.e_le` give eq. `uneq1`; four runs give
the run bounds used in Lemma `lem:uneqcuts`; `UD.core` gives `m = a + b`, and the parity of `p` gives
`c = b`, `p = 2m − 3`.

Block-internal statements still taken: `W4cConf` (UqBig3.lean, Lemma `w4c:main`) and `CutsConf` (here,
Lemma `lem:uneqcuts`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

open LowDensity

set_option linter.unusedSectionVars false

/-- Lemma `lem:uneqcuts`: `|D| = a + b − 1` and `m = a + b + 1` are not both possible. -/
def CutsConf : Prop :=
  ∀ (m l a b : ℤ) (A B : Finset ℤ), UD m l a b A B →
    (∀ d, 1 ≤ d → d ≤ m → 3 < zruns A d ∧ 3 < zruns B d) →
    ((resid (A + B) m).card : ℤ) = a + b - 1 → betaR (A + B) m A = 0 → m = a + b + 1 → False

namespace UD

variable {m l a b : ℤ} {A B : Finset ℤ} (h : UD m l a b A B)
include h

/-- **End of the proof of `prop:unequal`** (integer core). -/
theorem core (hKn : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hGry : Gry41Hyp)
    (hW : W4cConf) (hC : CutsConf)
    (hrun : ∀ d, 1 ≤ d → d ≤ 2 * a + 2 * b - 4 → 3 < zruns A d ∧ 3 < zruns B d) :
    m = a + b ∧ ((resid (A + B) m).card : ℤ) = a + b - 1 ∧ betaR (A + B) m A = 0 := by
  have hm := h.mpos
  have hbud := h.budget
  have hb0 := h.beta_nonneg
  have hcA := h.cA; have hcQ := h.cQ; have ha := h.ha; have hab := h.hab
  have hmge := h.m_ge
  have hap : Aper m (resid (A + B) m) := by
    by_contra hc; exact h.per_false hKn hKem hQL hc
  have hK : a + b - 2 ≤ ((resid (A + B) m).card : ℤ) := by
    obtain ⟨hk, hk0, hkm, -, hkper, hkb⟩ := hKn m A (resid B m) hm ⟨0, h.h0A⟩ ⟨0, h.h0Q⟩ h.Ab h.Qb
    have hres : (A + resid B m).image (· % m) = resid (A + B) m := h.resid_AQ
    rw [hres] at hkper hkb
    by_cases hk1 : hk = 1
    · rw [hk1] at hkb; omega
    · exfalso
      obtain ⟨q, hq⟩ := hkm
      have hq0 : 0 < q := by
        by_contra hc; push Not at hc
        have := mul_nonpos_of_nonneg_of_nonpos hk0.le hc
        omega
      have hKq : m / hk = q := by rw [hq, Int.mul_ediv_cancel_left _ hk0.ne']
      have hqm : q < m := by
        have : 2 * q ≤ hk * q := mul_le_mul_of_nonneg_right (by omega) hq0.le
        linarith
      obtain ⟨c, hc, hc'⟩ := hap q hq0 hqm
      exact hc' (by rw [← hKq]; exact hkper c hc)
  have hne : ((resid (A + B) m).card : ℤ) ≠ a + b - 2 := fun e => h.crit_false hKem hQL hap e
  have hD : ((resid (A + B) m).card : ℤ) = a + b - 1 := by omega
  have hb00 : betaR (A + B) m A = 0 := by omega
  have hm1 : m ≤ a + b + 1 := by
    by_contra hc; exact h.big_false hKn hKem hQL hGry hW hap hD (by omega)
  have hm2 : m ≠ a + b + 1 := fun e =>
    hC m l a b A B h (fun d h1 h2 => hrun d h1 (by omega)) hD hb00 e
  exact ⟨by omega, hD, hb00⟩

end UD

variable {p : ℕ} [Fact p.Prime]

/-- The conclusions of (I5) for a lift of the pair `(S1, S2)`. -/
theorem core_lift (hKn : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hGry : Gry41Hyp)
    (hW : W4cConf) (hC : CutsConf) (hDP : DiamPairHyp p) (hF : FourRunsHyp p)
    {S1 S2 Z : Finset (ZMod p)} (hS : Extremal S1 S2 Z) (h1 : S1.card ≤ Z.card) (h2 : S2.card ≤ Z.card)
    (hr : 10 ≤ trioR S1 S2 Z) (A B : Finset ℤ) (l m : ℤ) (u t t' : ZMod p)
    (hN : IsNormLift S1 S2 2 A B l m u t t') (hRig : Rigid A B) (hlt : l < m) :
    (A.card : ℤ) = trioR S1 S2 Z + 3 ∧ B.card = Z.card ∧ m = A.card + B.card ∧
      (p : ℤ) = 2 * m - 3 ∧ m - 2 ≤ l ∧ ((resid (A + B) m).card : ℤ) = m - 1 ∧
      (∀ s, 0 ≤ s → s < m → s ∉ A → ¬ (s ∈ A + B ∧ s + m ∈ A + B)) := by
  classical
  obtain ⟨hu, bA, bB, h0A, hlA, h0B, hmB, hll, hgcd, hLA, hLB, hl⟩ := hN
  set X1 := S1.image (aff u t)
  set Y1 := S2.image (aff u t')
  set Z1 := Z.image (aff u (-t - t'))
  have hext : Extremal X1 Y1 Z1 := hS.affine hu t t' (-t - t') (by ring)
  have hR : trioR X1 Y1 Z1 = trioR S1 S2 Z := trioR_aff S1 S2 Z hu t t' (-t - t')
  have hcX : X1.card = S1.card := card_image_aff _ hu t
  have hcY : Y1.card = S2.card := card_image_aff _ hu t'
  have hcZ : Z1.card = Z.card := card_image_aff _ hu (-t - t')
  have hloss : ((A + B).card : ℤ) = (X1 + Y1).card + 2 := by rw [card_add_aff S1 S2 hu]; omega
  have se : SE X1 Y1 Z1 A B l m 2 := ⟨hext, by omega, by omega, by omega, hLA, hLB, bA, bB,
    h0A, hlA, h0B, hmB, hll, hgcd, hloss⟩
  have hsz := se.sizes
  have hA3 : (X1.card : ℤ) ≤ trioR X1 Y1 Z1 + 3 := by
    by_contra hc; exact se.lt_false hKn hKem hDP hlt (by norm_num) (by omega) hRig
  have hsat := saturated_proof X1 Y1 Z1 hext
  have hp := se.hp
  have hel := se.e_le (by norm_num)
  have hpo := se.p_odd
  have hcA : (A.card : ℤ) = X1.card := by rw [hLA.2]
  have hcB : (B.card : ℤ) = Y1.card := by rw [hLB.2]
  have ud : UD m l A.card B.card A B := ⟨bA, bB, h0A, h0B, hmB, hlt, hgcd, rfl, rfl, by omega,
    by omega, by omega, by omega, hRig⟩
  have hrun : ∀ d, 1 ≤ d → d ≤ 2 * (A.card : ℤ) + 2 * B.card - 4 → 3 < zruns A d ∧ 3 < zruns B d := by
    intro d hd1 hd2
    have hdp : (d : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hdv
      have := Int.le_of_dvd (by omega) hdv
      omega
    obtain ⟨r1, r2⟩ := hF X1 Y1 Z1 hext (d : ZMod p) hdp
    have q1 := runs_image_le (p := p) A d
    have q2 := runs_image_le (p := p) B d
    rw [hLA.1] at q1; rw [hLB.1] at q2
    omega
  obtain ⟨hmab, hD, hb0⟩ := ud.core hKn hKem hQL hGry hW hC hrun
  refine ⟨by omega, ?_, by omega, by omega, by omega, by omega, ?_⟩
  · have : (B.card : ℤ) = Z.card := by omega
    exact_mod_cast this
  · intro s h0 h1 hsA ⟨hs1, hs2⟩
    have hdbl := card_double_le (A + B) m A
    rw [hb0] at hdbl
    have hmem : s ∈ ((resid (A + B) m) \ A).filter (fun s => 2 ≤ (fib (A + B) m s).card) := by
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨s, hs1, Int.emod_eq_of_lt h0 h1⟩, hsA⟩, ?_⟩
      have : ({s, s + m} : Finset ℤ) ⊆ fib (A + B) m s := by
        intro w hw
        rw [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.2 ⟨hs1, Int.emod_eq_of_lt h0 h1⟩
        · exact mem_filter.2 ⟨hs2, by rw [Int.add_emod_right, Int.emod_eq_of_lt h0 h1]⟩
      have := card_le_card this
      rwa [card_pair (by omega)] at this
    have := card_pos.2 ⟨s, hmem⟩
    omega

/-- **Input (I5), `UnequalDataHyp`**, from the named inputs and the block statements `W4cConf`,
`CutsConf`. -/
theorem unequalData_proof (hKn : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp)
    (hGry : Gry41Hyp) (hW : W4cConf) (hC : CutsConf) (hDP : DiamPairHyp p) (hF : FourRunsHyp p) :
    UnequalDataHyp p := by
  intro X Y Z h hab hbc hr A B l m u t t' hor hR hlt
  have hsX : trioR X Y Z + 3 ≤ X.card := by
    obtain ⟨⟨-, -, -, -, hcX, -, -⟩, -⟩ := h.bad
    have : 0 ≤ delta (trioR X Y Z) X Y Z := by unfold delta; split_ifs <;> norm_num
    omega
  rcases hor with hN | hN
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := core_lift hKn hKem hQL hGry hW hC hDP hF h (by omega)
      (by omega) hr A B l m u t t' hN hR hlt
    have hcA : A.card = X.card := by rw [hN.2.2.2.2.2.2.2.2.2.1.2, card_image_aff _ hN.1]
    exact ⟨hcA, c1, c2, c3, c4, c5, c6, c7⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := core_lift hKn hKem hQL hGry hW hC hDP hF h.swap12
      (by omega) (by omega) (by rw [trioR_swap12]; exact hr) A B l m u t t' hN hR hlt
    rw [trioR_swap12] at c1
    have hcA : (A.card : ℤ) = Y.card := by rw [hN.2.2.2.2.2.2.2.2.2.1.2, card_image_aff _ hN.1]
    refine ⟨by omega, c1, c2, c3, c4, c5, c6, c7⟩

end Uq

end BridgePlan.Finite
