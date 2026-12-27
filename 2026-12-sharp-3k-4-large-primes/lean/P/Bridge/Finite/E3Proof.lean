import P.Bridge.Finite.E3TwoFix
import P.Bridge.Finite.E3Odd
import P.Bridge.Finite.E3MixProg
import P.Bridge.Finite.E3MixQuot
import P.Bridge.Finite.W4bStatements

/-!
# Lemma E3 (w4b.tex, `lem:w4b-E3`): proof

From the hypotheses of `LemmaE3`: `E3P`; then by `|F_q| + |F_{q'}|` and the parities of `q, q'`:
two fixed points (`two_fix`), both odd (`both_odd`, impossible), or one odd and one even with one
fixed point (`mixed_prog` for `gcd(d, m) = 1`, `mixed_quot` otherwise), after swapping `A, B` if the
fixed point is `β`. External inputs: `IntegerAP`, `KneserRes` (named hypotheses).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem HasHeightMod.swap {A B : Finset ℤ} {n : ℕ} (h : HasHeightMod A B n) : HasHeightMod B A n := by
  obtain ⟨f, g, hfg, hnc⟩ := h
  refine ⟨g, f, fun y hy y' hy' x hx x' hx' e => ?_, hnc.symm⟩
  have := hfg x hx x' hx' y hy y' hy' (by rw [add_comm x, add_comm x']; exact e)
  linarith

theorem FewRuns.swap {A B : Finset ℤ} {m : ℤ} (h : FewRuns A B m) : FewRuns B A m := by
  obtain ⟨d, h1, h2, h3⟩ := h; exact ⟨d, h1, h2, h3.symm⟩

namespace E3P

variable {m α β q q' : ℤ} {W : Finset ℤ}

theorem swap (h : E3P m α β q q' W) : E3P m β α q q' W := by
  have e : W.erase β + W.erase α = W.erase α + W.erase β := add_comm _ _
  exact { h with
    α1 := h.β1, α2 := h.β2, αW := h.βW, β1 := h.α1, β2 := h.α2, βW := h.αW, αβ := h.αβ.symm,
    miss := (by rw [e]; exact h.miss), hD := (by rw [e]; exact h.hD),
    nodup := (by rw [e]; exact h.nodup) }

theorem core_mixed (hK : KneserRes) (h : E3P m α β q q' W) {κo κe : ℤ} (hκo : κo = q ∨ κo = q')
    (hκe : κe = q ∨ κe = q') (hne : κo ≠ κe) (hodd : κo % 2 = 1) (hfix : m ∣ 2 * α - κe)
    (hβ : ¬ m ∣ 2 * β - κe) :
    ∃ n : ℕ, n ∣ m.toNat ∧ HasHeightMod (W.erase α) (W.erase β) n := by
  obtain ⟨hS1, hS2⟩ := h.mixed_shift hκo hκe hodd hfix hβ
  have hm0 := h.mpos
  have hb : ∀ κ, (κ = q ∨ κ = q') → 0 ≤ κ ∧ κ < m := by
    intro κ hκ; rcases hκ with rfl | rfl
    · exact ⟨h.q0, by linarith [h.q2]⟩
    · exact ⟨h.q'0, by linarith [h.q'2]⟩
  have hbo := hb κo hκo; have hbe := hb κe hκe
  have hdm : ¬ m ∣ κe - κo := by
    intro hd
    exact hne (eq_of_dvd_of_bounds hbo.1 hbo.2 hbe.1 hbe.2
      (by rw [show κo - κe = -(κe - κo) by ring]; exact dvd_neg.2 hd))
  by_cases hg1 : Int.gcd (κe - κo) m = 1
  · exact ⟨m.toNat, dvd_refl _, h.mixed_prog (κe - κo) hg1 hS1⟩
  · have hgpos : 0 < Int.gcd (κe - κo) m := Int.gcd_pos_of_ne_zero_right _ hm0.ne'
    exact h.mixed_quot hK (κe - κo) hdm hS1 hS2 (by omega)

theorem main (hAP : IntegerAP) (hK : KneserRes) (h : E3P m α β q q' W) :
    FewRuns (W.erase α) (W.erase β) m ∨
      ∃ n : ℕ, n ∣ m.toNat ∧ HasHeightMod (W.erase α) (W.erase β) n := by
  have hsum := h.F_sum_le
  by_cases h2 : ((W.erase m) ∩ Rf m q (W.erase m)).card +
      ((W.erase m) ∩ Rf m q' (W.erase m)).card = 2
  · exact .inl (h.two_fix hAP h2)
  right
  -- one odd and one even missing residue, with one fixed point
  have mixed : ∀ {κo κe : ℤ}, (κo = q ∨ κo = q') → (κe = q ∨ κe = q') → κo ≠ κe → κo % 2 = 1 →
      ((W.erase m) ∩ Rf m κe (W.erase m)).card = 1 →
      ∃ n : ℕ, n ∣ m.toNat ∧ HasHeightMod (W.erase α) (W.erase β) n := by
    intro κo κe hκo hκe hne hodd hF1
    obtain ⟨w, hw⟩ := card_eq_one.1 hF1
    have hwF : w ∈ (W.erase m) ∩ Rf m κe (W.erase m) := by rw [hw]; exact mem_singleton_self _
    obtain ⟨hwαβ, hwfix⟩ := h.F_fix hκe hwF
    have hm0 := h.mpos
    have notfix : ∀ v, v ∈ W → 1 ≤ v → v ≤ m - 1 → v ≠ w → ¬ m ∣ 2 * v - κe := by
      intro v hv h1 h2 hvw hd
      have := h.fix_mem_F (mem_erase.2 ⟨by omega, hv⟩) hd
      rw [hw, mem_singleton] at this; exact hvw this
    rcases hwαβ with rfl | rfl
    · exact h.core_mixed hK hκo hκe hne hodd hwfix
        (notfix β h.βW h.β1 h.β2 (Ne.symm h.αβ))
    · obtain ⟨n, hn, hh⟩ := h.swap.core_mixed hK hκo hκe hne hodd hwfix
        (notfix α h.αW h.α1 h.α2 h.αβ)
      exact ⟨n, hn, hh.swap⟩
  have hle := h.F_sum_le
  rcases Int.emod_two_eq_zero_or_one q with hq | hq <;>
    rcases Int.emod_two_eq_zero_or_one q' with hq' | hq'
  · -- both even: both have a fixed point
    exfalso
    have := card_pos.2 (h.F_even (.inl rfl) hq); have := card_pos.2 (h.F_even (.inr rfl) hq')
    omega
  · have h0 := h.F_odd (.inr rfl) hq'
    rw [h0, card_empty, add_zero] at h2 hle
    have := card_pos.2 (h.F_even (.inl rfl) hq)
    exact mixed (.inr rfl) (.inl rfl) (Ne.symm h.qq') hq' (by omega)
  · have h0 := h.F_odd (.inl rfl) hq
    rw [h0, card_empty, zero_add] at h2 hle
    have := card_pos.2 (h.F_even (.inr rfl) hq')
    exact mixed (.inl rfl) (.inr rfl) h.qq' hq (by omega)
  · exact (h.both_odd hK hq hq').elim

end E3P

theorem lemmaE3 (hAP : IntegerAP) (hK : KneserRes) : LemmaE3 := by
  intro a A B ha hA hB h0A h0B hmA hmB hcA hcB hW hD hdup
  set m := 2 * a with hmdef
  have hm0 : 0 < m := by omega
  set W := A ∪ B with hWdef
  have hAW : A ⊆ W := subset_union_left
  have hBW : B ⊆ W := subset_union_right
  have hsub : InIcc W m := by
    intro w hw; rcases mem_union.1 hw with h | h
    · exact hA w h
    · exact hB w h
  obtain ⟨α, hα⟩ := card_eq_one.1 (show (W \ A).card = 1 by rw [card_sdiff_of_subset hAW]; omega)
  obtain ⟨β, hβ⟩ := card_eq_one.1 (show (W \ B).card = 1 by rw [card_sdiff_of_subset hBW]; omega)
  have hαm : α ∈ W \ A := by rw [hα]; exact mem_singleton_self _
  have hβm : β ∈ W \ B := by rw [hβ]; exact mem_singleton_self _
  rw [mem_sdiff] at hαm hβm
  have hAe : A = W.erase α := by
    apply eq_of_subset_of_card_le
    · intro x hx; exact mem_erase.2 ⟨fun e => hαm.2 (e ▸ hx), hAW hx⟩
    · rw [card_erase_of_mem hαm.1]; omega
  have hBe : B = W.erase β := by
    apply eq_of_subset_of_card_le
    · intro x hx; exact mem_erase.2 ⟨fun e => hβm.2 (e ▸ hx), hBW hx⟩
    · rw [card_erase_of_mem hβm.1]; omega
  have hαβ : α ≠ β := by
    intro e
    have : A = B := by rw [hAe, hBe, e]
    have : W = A := by rw [hWdef, this, union_self]
    have := congrArg card this; omega
  have hαb := hsub α hαm.1; have hβb := hsub β hβm.1
  have hα1 : 1 ≤ α := by by_contra hc; exact hαm.2 (by rw [show α = 0 by omega]; exact h0A)
  have hα2 : α ≤ m - 1 := by by_contra hc; exact hαm.2 (by rw [show α = m by omega]; exact hmA)
  have hβ1 : 1 ≤ β := by by_contra hc; exact hβm.2 (by rw [show β = 0 by omega]; exact h0B)
  have hβ2 : β ≤ m - 1 := by by_contra hc; exact hβm.2 (by rw [show β = m by omega]; exact hmB)
  have hT : A + B = W.erase α + W.erase β := by rw [hAe, hBe]
  rw [hT] at hD hdup
  -- the two missing residues
  have hres : resid (W.erase α + W.erase β) m ⊆ Icc 0 (m - 1) := by
    intro r hr; obtain ⟨t, -, rfl⟩ := mem_image.1 hr
    exact mem_Icc.2 ⟨Int.emod_nonneg t hm0.ne', by have := Int.emod_lt_of_pos t hm0; omega⟩
  have hc2 : (Icc 0 (m - 1) \ resid (W.erase α + W.erase β) m).card = 2 := by
    rw [card_sdiff_of_subset hres, Int.card_Icc]; omega
  obtain ⟨q, q', hqq', hqe⟩ := card_eq_two.1 hc2
  have hq : q ∈ Icc 0 (m - 1) \ resid (W.erase α + W.erase β) m := by rw [hqe]; simp
  have hq' : q' ∈ Icc 0 (m - 1) \ resid (W.erase α + W.erase β) m := by rw [hqe]; simp
  rw [mem_sdiff, mem_Icc] at hq hq'
  have hP : E3P m α β q q' W := {
    hm := by omega, even := by omega, sub := hsub, h0 := hAW h0A, hmm := hAW hmA,
    card := by omega, α1 := hα1, α2 := hα2, αW := hαm.1, β1 := hβ1, β2 := hβ2, βW := hβm.1,
    αβ := hαβ, q0 := hq.1.1, q2 := hq.1.2, q'0 := hq'.1.1, q'2 := hq'.1.2, qq' := hqq',
    miss := fun t ht => ⟨fun e => hq.2 (e ▸ mem_image.2 ⟨t, ht, rfl⟩),
      fun e => hq'.2 (e ▸ mem_image.2 ⟨t, ht, rfl⟩)⟩,
    hD := hD, nodup := hdup }
  rw [hAe, hBe]
  exact hP.main hAP hK

end BridgePlan.Finite
