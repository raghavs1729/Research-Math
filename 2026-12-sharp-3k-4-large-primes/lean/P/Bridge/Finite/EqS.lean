import P.Bridge.Finite.QW6
import P.Bridge.Finite.LossFinal4

/-!
# Equal diameters: both sizes (w9-loss.tex `lem:w9-eqsize`, l.94–186)

`SE.eq_big`: for a rigid normalized lift of loss `e` with `l = m`, `|A| ≤ |B|` and
`|A| ≤ r + e + 1`, also `|B| ≤ r + e + 2`. With `Λ = P ∪ Q` the count gives
`|D| + β ≤ |P| + |Q| − 1 − (|Λ| − κ − 1)` for `κ = r + e + 1`; if `|B| ≥ r + e + 3` then
`κ + 1 ≤ |Q|`, `|D| ≤ m − 2`, and the relaxed Prop Q (`W2.propQw_proof`, which is the case analysis
of the source's proof: aperiodic sum, Kemperman, periodic sum, quotient lemma) gives a height
modulo a divisor of `m`, excluded by rigidity.
`eqSize_proof`: `EqSizeHyp` (the clause `l = m ⇒ |A|, |B| ≤ r + 4` of input (I4)) from
THRESHOLD (`|A| ≤ r + 3` at loss two) and the above.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

namespace SE

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m e : ℤ}

set_option maxHeartbeats 1600000 in
/-- **Equal diameters: the larger size.** -/
theorem eq_big (hK : KneserRes) (hKem : KempermanHyp) (h : SE X Y Z A B m m e)
    (hab : X.card ≤ Y.card) (he1 : 1 ≤ e) (hsmall : (X.card : ℤ) ≤ trioR X Y Z + e + 1)
    (hRig : Rigid A B) : (Y.card : ℤ) ≤ trioR X Y Z + e + 2 := by
  by_contra hbig
  push Not at hbig
  have hr1 := h.hr
  have hsz := h.sizes
  have hT := h.T_le
  have hel := h.e_le he1
  have hp := h.hp
  have hZY := h.hZY
  have hcA := h.cA; have hcB := h.cB
  set r := trioR X Y Z with hr
  have hm : 0 < m := by
    have hsub : A ⊆ Icc 0 m := fun x hx => mem_Icc.2 (h.bA x hx)
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  set P := resid A m with hP
  set Q := resid B m with hQ
  have hPc : (P.card : ℤ) = X.card - 1 := by
    rw [hP, card_resid_ends hm h.bA h.h0A h.hlA, hcA]
  have hQc : (Q.card : ℤ) = Y.card - 1 := by
    rw [hQ, card_resid_ends hm h.bB h.h0B h.hmB, hcB]
  set Λ := P ∪ Q with hΛ
  have hΛQ : (Q.card : ℤ) ≤ Λ.card := by exact_mod_cast card_le_card subset_union_right
  have hΛD : Λ ⊆ resid (A + B) m := by
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
      exact mem_resid.2 ⟨x + 0, add_mem_add hx h.h0B, by simp⟩
    · obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
      exact mem_resid.2 ⟨0 + y, add_mem_add h.h0A hy, by simp⟩
  have two : ∀ s ∈ Λ, 2 ≤ (fib (A + B) m s).card := by
    intro s hs
    obtain ⟨u, hu, w, hw, hne, e1, e2⟩ : ∃ u ∈ A + B, ∃ w ∈ A + B, u ≠ w ∧ u % m = s ∧ w % m = s := by
      rcases mem_union.1 hs with hs | hs
      · obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
        exact ⟨x + 0, add_mem_add hx h.h0B, x + m, add_mem_add hx h.hmB, by omega, by simp,
          by simp⟩
      · obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
        exact ⟨0 + y, add_mem_add h.h0A hy, m + y, add_mem_add h.hlA hy, by omega, by simp,
          by simp⟩
    have := card_le_card (show ({u, w} : Finset ℤ) ⊆ fib (A + B) m s by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      unfold fib; rw [mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨hu, e1⟩
      · exact ⟨hw, e2⟩)
    rwa [card_pair hne] at this
  have h0Λ : (0 : ℤ) ∈ Λ := mem_union_left _ (mem_resid.2 ⟨0, h.h0A, by simp⟩)
  have three : ∀ s ∈ ({0} : Finset ℤ), 3 ≤ (fib (A + B) m s).card := by
    intro s hs
    rw [mem_singleton.1 hs]
    have := card_le_card (show ({0, m, m + m} : Finset ℤ) ⊆ fib (A + B) m 0 by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      unfold fib; rw [mem_filter]
      rcases hz with rfl | rfl | rfl
      · exact ⟨by simpa using add_mem_add h.h0A h.h0B, by simp⟩
      · exact ⟨by simpa using add_mem_add h.hlA h.h0B, by simp⟩
      · exact ⟨add_mem_add h.hlA h.hmB, by simp⟩)
    rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
    exact this
  have hcnt := card_ge_fibers (A + B) m Λ {0} hΛD two (singleton_subset_iff.2 h0Λ) three
  simp only [card_singleton, Nat.cast_one] at hcnt
  have hβ := betaR_nonneg' (A + B) m Λ
  obtain ⟨k, hkm, hH⟩ := W2.propQw_proof hK hKem (quotLemma_proof hK) (twoSing_proof hK) m A B
    (r + e + 1) (by omega) (mem_resid.2 ⟨0, h.h0A, by simp⟩) (mem_resid.2 ⟨0, h.h0B, by simp⟩)
    (by have : (2 : ℤ) ≤ P.card := by omega
        exact_mod_cast this)
    (by have : (2 : ℤ) ≤ Q.card := by omega
        exact_mod_cast this)
    (gen_of_gcd h.hgcd) (by show r + e + 1 + 1 ≤ (Q.card : ℤ); omega)
    (by show r + e + 1 + 1 ≤ (Λ.card : ℤ); omega)
    (by show ((resid (A + B) m).card : ℤ) + betaR (A + B) m Λ ≤
          P.card + Q.card - 1 - (Λ.card - (r + e + 1) - 1)
        omega) (by omega)
  exact lemmaNoHeight m A B k hm h.h0A h.hlA hkm hRig hH

end SE

set_option maxHeartbeats 1600000 in
/-- **`EqSizeHyp`** (input (I4) at equal diameters) from THRESHOLD and `lem:w9-eqsize`. -/
theorem eqSize_proof (hK : KneserRes) (hKem : KempermanHyp) (hT : ThresholdHyp p) :
    EqSizeHyp p := by
  intro X Y Z h hab hbc hr A B l m u t t' hNL hRig hlm
  subst hlm
  -- the core, for the image trio, with `|A| ≤ |B|`
  have core : ∀ (S1 S2 : Finset (ZMod p)), Extremal S1 S2 Z → S1.card ≤ S2.card →
      S2.card ≤ Z.card → trioR S1 S2 Z = trioR X Y Z → ∀ (A0 B0 : Finset ℤ) (t t' : ZMod p),
      IsNormLift S1 S2 2 A0 B0 l l u t t' → Rigid A0 B0 →
      (A0.card : ℤ) ≤ trioR X Y Z + 3 ∧ (B0.card : ℤ) ≤ trioR X Y Z + 4 := by
    intro S1 S2 hS h1 h2 hRe A0 B0 t t' hN' hRig'
    obtain ⟨hu, bA, bB, h0A, hlA, h0B, hmB, hll, hgcd, hLA, hLB, hl⟩ := hN'
    set X1 := S1.image (aff u t)
    set Y1 := S2.image (aff u t')
    set Z1 := Z.image (aff u (-t - t'))
    have hext : Extremal X1 Y1 Z1 := hS.affine hu t t' (-t - t') (by ring)
    have hR : trioR X1 Y1 Z1 = trioR X Y Z := by rw [trioR_aff S1 S2 Z hu, hRe]
    have hcX : X1.card = S1.card := card_image_aff _ hu t
    have hcY : Y1.card = S2.card := card_image_aff _ hu t'
    have hcZ : Z1.card = Z.card := card_image_aff _ hu (-t - t')
    have hloss : ((A0 + B0).card : ℤ) = (X1 + Y1).card + 2 := by
      rw [card_add_aff S1 S2 hu]; omega
    have se : SE X1 Y1 Z1 A0 B0 l l 2 := ⟨hext, by omega, by omega, by omega, hLA, hLB, bA, bB,
      h0A, hlA, h0B, hmB, le_rfl, hgcd, hloss⟩
    have hth := hT X1 Y1 Z1 hext (by omega) (by omega) (by omega) A0 B0 hLA hLB
    have hl2 : loss A0 B0 X1 Y1 = 2 := by unfold loss; omega
    rw [hl2] at hth
    have hbig := se.eq_big hK hKem (by omega) (by norm_num) (by omega) hRig'
    have hcA0 : (A0.card : ℤ) = X1.card := by rw [hLA.2]
    have hcB0 : (B0.card : ℤ) = Y1.card := by rw [hLB.2]
    constructor <;> omega
  rcases hNL with hN1 | hN2
  · obtain ⟨h1, h2⟩ := core X Y h hab hbc rfl A B t t' hN1 hRig
    constructor <;> omega
  · -- `A` lifts the image of `Y`, `B` that of `X`: swap the two lifts
    obtain ⟨hu, bA, bB, h0A, hlA, h0B, hmB, -, hgcd, hLA, hLB, hl⟩ := hN2
    have hN1 : IsNormLift X Y 2 B A l l u t' t := ⟨hu, bB, bA, h0B, hmB, h0A, hlA, le_rfl,
      by rw [union_comm]; exact hgcd, hLB, hLA, by rw [add_comm B A, add_comm X Y]; exact hl⟩
    obtain ⟨h1, h2⟩ := core X Y h hab hbc rfl B A t' t hN1 (rigid_swap hRig)
    constructor <;> omega

end BridgePlan.Finite
