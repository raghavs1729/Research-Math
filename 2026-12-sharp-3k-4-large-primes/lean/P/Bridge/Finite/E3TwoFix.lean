import P.Bridge.Finite.E3Basic
import P.Bridge.Finite.E3Cut

/-!
# Lemma E3, case `f_q + f_{q'} = 2` (w4b.tex, proof of `lem:w4b-E3`, last case)

Both `α` and `β` are fixed points of missing residues, so `2α, 2β ∉ T`. The pairs at distance
`h = ±(q' − q)` and `X + Y ⊆ W` give the hypotheses of `cut`; the only failure of `X + Y ⊆ W` is
`{x + z, x + z + m} = {2α, 2β}`, which forces `h = m/2` and both fixed points in one missing residue,
excluded by the reflection in the other (odd) missing residue.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E3P

variable {m α β q q' : ℤ} {W : Finset ℤ} (h : E3P m α β q q' W)
include h

theorem two_fix (hAP : IntegerAP)
    (hf : ((W.erase m) ∩ Rf m q (W.erase m)).card + ((W.erase m) ∩ Rf m q' (W.erase m)).card = 2) :
    FewRuns (W.erase α) (W.erase β) m := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm := h.hm; have hm0 := h.mpos; have hevm := h.even
  have hα1 := h.α1; have hα2 := h.α2; have hβ1 := h.β1; have hβ2 := h.β2
  have hq0 := h.q0; have hq2 := h.q2; have hq'0 := h.q'0; have hq'2 := h.q'2
  have hpb := h.pairs_bound
  set L := W.erase m with hL
  set Fq := L ∩ Rf m q L
  set Fq' := L ∩ Rf m q' L
  -- `α, β ∈ F_q ∪ F_{q'}`
  have hsub : Fq ∪ Fq' ⊆ {α, β} := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · rcases (h.F_fix (.inl rfl) hw).1 with e | e <;> simp [e]
    · rcases (h.F_fix (.inr rfl) hw).1 with e | e <;> simp [e]
  have hdisj : Disjoint Fq Fq' := by
    rw [disjoint_left]; intro w h1 h2
    exact h.fix_unique (h.F_fix (.inl rfl) h1).2 (h.F_fix (.inr rfl) h2).2
  have hU : Fq ∪ Fq' = {α, β} := by
    apply eq_of_subset_of_card_le hsub
    rw [card_union_of_disjoint hdisj, hf, card_pair h.αβ]
  have hfixα : ∃ κ, (κ = q ∨ κ = q') ∧ m ∣ 2 * α - κ := by
    have : α ∈ Fq ∪ Fq' := by rw [hU]; simp
    rcases mem_union.1 this with hw | hw
    · exact ⟨q, .inl rfl, (h.F_fix (.inl rfl) hw).2⟩
    · exact ⟨q', .inr rfl, (h.F_fix (.inr rfl) hw).2⟩
  have hfixβ : ∃ κ, (κ = q ∨ κ = q') ∧ m ∣ 2 * β - κ := by
    have : β ∈ Fq ∪ Fq' := by rw [hU]; simp
    rcases mem_union.1 this with hw | hw
    · exact ⟨q, .inl rfl, (h.F_fix (.inl rfl) hw).2⟩
    · exact ⟨q', .inr rfl, (h.F_fix (.inr rfl) hw).2⟩
  -- an element of `T` never has a missing residue
  have hnotT : ∀ t κ, (κ = q ∨ κ = q') → m ∣ t - κ → t ∉ W.erase α + W.erase β := by
    intro t κ hκ hd ht
    have hκb : 0 ≤ κ ∧ κ < m := by rcases hκ with rfl | rfl <;> constructor <;> omega
    have e := emod_eq_of_dvd hκb.1 hκb.2 hd
    rcases hκ with rfl | rfl
    · exact (h.miss t ht).1 e
    · exact (h.miss t ht).2 e
  have h2α : α + α ∉ W.erase α + W.erase β := by
    obtain ⟨κ, hκ, hd⟩ := hfixα; exact hnotT _ κ hκ (by rwa [← two_mul])
  -- the distance `h₀ ∈ [1, m/2]`
  set d := (q' - q) % m with hd
  have hd0 : 0 ≤ d := Int.emod_nonneg _ hm0.ne'
  have hd1 : d < m := Int.emod_lt_of_pos _ hm0
  have hdd := dvd_sub_emod m (q' - q)
  have hdne : d ≠ 0 := by
    intro e; rw [← hd, e, sub_zero] at hdd
    have hqm : q < m := by omega
    have hq'm : q' < m := by omega
    exact h.qq' (eq_of_dvd_of_bounds (m := m) hq0 hqm hq'0 hq'm
      (by rw [show q - q' = -(q' - q) by ring]; exact dvd_neg.2 hdd))
  have hcount : ∀ v ∈ L, ((v + (q' - q)) % m ∈ L ↔ (v + d) % m ∈ L) := by
    intro v _
    rw [show (v + (q' - q)) % m = (v + d) % m by
      rw [Int.add_emod, ← hd, Int.add_emod v d, Int.emod_emod]]
  set h0 := if 2 * d ≤ m then d else m - d with hh0
  have hh1 : 1 ≤ h0 ∧ 2 * h0 ≤ m := by rw [hh0]; split_ifs <;> omega
  have hpairs : (L.card : ℤ) - 2 ≤ ((L.filter (fun v => (v + h0) % m ∈ L)).card : ℤ) := by
    have h1 : ((L.filter (fun v => (v + (q' - q)) % m ∈ L)).card : ℤ) ≤
        (L.filter (fun v => (v + h0) % m ∈ L)).card := by
      rw [hh0]; split_ifs with e
      · rw [filter_congr hcount]
      · rw [filter_congr hcount]
        have := card_le_card_of_injOn (s := L.filter (fun v => (v + d) % m ∈ L))
          (t := L.filter (fun v => (v + (m - d)) % m ∈ L)) (fun v => (v + d) % m) (by
            intro v hv
            simp only [coe_filter, Set.mem_ofPred_eq] at hv ⊢
            refine ⟨hv.2, ?_⟩
            have hvb := hLb v hv.1
            rw [emod_eq_of_dvd hvb.1 hvb.2 (by
              have := dvd_sub_emod m (v + d)
              rw [show (v + d) % m + (m - d) - v = -(v + d - (v + d) % m) + m by ring]
              exact dvd_add (dvd_neg.2 this) (dvd_refl m))]
            exact hv.1) (by
            intro v hv v' hv' e
            simp only [coe_filter, Set.mem_ofPred_eq] at hv hv' e
            have h1 := hLb v hv.1; have h2 := hLb v' hv'.1
            apply eq_of_dvd_of_bounds h1.1 h1.2 h2.1 h2.2
            have d1 := dvd_sub_emod m (v + d); have d2 := dvd_sub_emod m (v' + d)
            rw [e] at d1
            have := dvd_sub d1 d2
            rwa [show v + d - (v' + d) % m - (v' + d - (v' + d) % m) = v - v' by ring] at this)
        exact_mod_cast this
    have h2 := card_le_card (inter_subset_left (s₁ := L) (s₂ := Rf m q L))
    omega
  -- same residue and `h₀ = m/2` is impossible
  have hsame : ∀ x, (x = α ∨ x = β) → x + h0 = α ∨ x + h0 = β → 2 * h0 = m → False := by
    intro x hx hxh hh
    have hαβh : m ∣ α - β + h0 := by
      rcases hx with rfl | rfl <;> rcases hxh with e2 | e2
      · omega
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
      · omega
    obtain ⟨κ, hκ, hdκ⟩ := hfixα
    have hβα : m ∣ 2 * β - κ := by
      have e : 2 * β - κ = (2 * α - κ) - 2 * (α - β + h0) + 2 * h0 := by ring
      rw [e]; exact dvd_add (dvd_sub hdκ (dvd_mul_of_dvd_right hαβh 2)) ⟨1, by omega⟩
    set κ' := if κ = q then q' else q with hκ'
    have hκ'm : κ' = q ∨ κ' = q' := by rw [hκ']; split_ifs <;> simp
    have hκne : κ' ≠ κ := by
      rw [hκ']; split_ifs with e
      · rw [e]; exact Ne.symm h.qq'
      · exact fun e2 => e e2.symm
    have hκb : 0 ≤ κ ∧ κ < m := by rcases hκ with rfl | rfl <;> constructor <;> omega
    have hκ'b : 0 ≤ κ' ∧ κ' < m := by rcases hκ'm with e | e <;> rw [e] <;> constructor <;> omega
    have hFκ' : (L ∩ Rf m κ' L) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro w hw
      obtain ⟨hw1, hw2⟩ := h.F_fix hκ'm hw
      have hw3 : m ∣ 2 * w - κ := by rcases hw1 with rfl | rfl; exact hdκ; exact hβα
      have := dvd_sub hw3 hw2
      rw [show 2 * w - κ - (2 * w - κ') = κ' - κ by ring] at this
      exact hκne (eq_of_dvd_of_bounds hκ'b.1 hκ'b.2 hκb.1 hκb.2 this)
    have hκ'odd : κ' % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one κ' with e | e
      · have := h.F_even hκ'm e; rw [hFκ'] at this; simp at this
      · exact e
    have hr := h.refl_odd hκ'm hκ'odd α
    have hαR : inR W m α := (inR_lt (by omega) (by omega)).2 h.αW
    apply (hr.1 hαR)
    have h2h : m ∣ 2 * h0 := ⟨1, by omega⟩
    have hdh : m ∣ (q' - q) - h0 := by
      have hdd' : m ∣ (q' - q) - d := by rw [hd]; exact dvd_sub_emod m (q' - q)
      have hd0 : h0 = d := by
        have hh' := hh
        rw [hh0] at hh' ⊢; split_ifs with e
        · rfl
        · rw [if_neg e] at hh'; omega
      rw [hd0]; exact hdd'
    have hdh' : m ∣ (q - q') - h0 := by
      have := dvd_neg.2 (dvd_add hdh h2h)
      rwa [show -((q' - q) - h0 + 2 * h0) = (q - q') - h0 by ring] at this
    have hκκ' : m ∣ (κ' - κ) - h0 := by
      rcases hκ with e | e
      · rw [hκ', if_pos e, e]; exact hdh
      · rw [hκ', if_neg (by rw [e]; exact Ne.symm h.qq'), e]; exact hdh'
    have : (κ' - α) % m = β := by
      apply emod_eq_of_dvd (by omega) (by omega)
      have e1 : κ' - α - β = (κ' - κ - h0) - (2 * α - κ) + (α - β + h0) := by ring
      rw [e1]; exact dvd_add (dvd_sub hκκ' hdκ) hαβh
    show (κ' - α) % m ∈ W
    rw [this]; exact h.βW
  -- `X + Y ⊆ W`
  have hfixT : ∀ w t, (w = α ∨ w = β) → m ∣ t - 2 * w → t ∉ W.erase α + W.erase β := by
    intro w t hw hd'
    rcases hw with rfl | rfl
    · obtain ⟨κ, hκ, hdκ⟩ := hfixα
      exact hnotT t κ hκ (by have := dvd_add hd' hdκ; rwa [show t - 2 * w + (2 * w - κ) = t - κ by ring] at this)
    · obtain ⟨κ, hκ, hdκ⟩ := hfixβ
      exact hnotT t κ hκ (by have := dvd_add hd' hdκ; rwa [show t - 2 * w + (2 * w - κ) = t - κ by ring] at this)
  have hXYW : ∀ x z, x ∈ W → x + h0 ∈ W → 0 ≤ x → x ≤ m - h0 → z ∈ W → z + m - h0 ∈ W → 1 ≤ z →
      z ≤ h0 - 1 → x + z ∈ W := by
    intro x z hx hxh hx0 hxm hz hzm hz1 hzh
    by_contra hy
    have hnd := h.nodup (x + z) (by omega) (by omega) hy
    have e0 : x + h0 + (z + m - h0) = x + z + m := by ring
    by_cases hyT : x + z ∈ W.erase α + W.erase β
    · have hym : x + h0 + (z + m - h0) ∉ W.erase α + W.erase β := by
        rw [e0]; exact fun h' => hnd ⟨hyT, h'⟩
      obtain ⟨e1, e2⟩ := not_not.1 (mt (sum_mem_erase h.αβ hxh hzm) hym)
      exact hfixT (x + h0) (x + z) e2 ⟨-1, by omega⟩ hyT
    · obtain ⟨e1, e2⟩ := not_not.1 (mt (sum_mem_erase h.αβ hx hz) hyT)
      have hym : x + h0 + (z + m - h0) ∉ W.erase α + W.erase β :=
        hfixT x _ e2 ⟨1, by rw [e0, ← e1]; ring⟩
      obtain ⟨e3, e4⟩ := not_not.1 (mt (sum_mem_erase h.αβ hxh hzm) hym)
      exact hsame x e2 e4 (by omega)
  -- apply the cut
  have hfilt : L.filter (fun v => (v + h0) % m ∈ L) = (W.erase m).filter (fun v => (v + h0) % m ∈ W) := by
    apply filter_congr; intro v _
    rw [hL, mem_erase]; have := Int.emod_lt_of_pos (v + h0) hm0
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [hfilt] at hpairs
  obtain ⟨e, he1, he2, hrW⟩ := cut hAP m (m / 2) h0 W (by omega) (by omega) h.sub h.h0 h.hmm
    (by have := h.card; omega) hh1.1 hh1.2 (le_trans (by omega) hpairs) hXYW
  refine ⟨e, he1, he2, .inl (le_trans (zruns_erase_le W α e h.αW (by omega) ?_) hrW)⟩
  rintro ⟨h1, h2⟩
  have := sum_mem_erase h.αβ h1 h2 (by omega)
  rw [show α - e + (α + e) = α + α by ring] at this
  exact h2α this

end E3P

end BridgePlan.Finite
