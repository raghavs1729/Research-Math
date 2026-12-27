import P.Bridge.Finite.E2Basic

/-!
# Lemma E2, Step 1: reflection in the missing residue, by counting

`L = W ∖ {m}` represents `Λ` in `[0, m)`, `|L| = m/2`. A pair `u, v ∈ L` with `u + v ≡ q` forces
`u = v = α` (sum rule). For `q` odd there is no such pair, so `q − Λ = Λᶜ`. For `q` even, `α` is a
fixed point and the other fixed point `β = α + m/2` is not in `Λ`; `q − Λ = (Λᶜ ∖ {β}) ∪ {α}`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E2P

variable {m α q : ℤ} {W : Finset ℤ} (h : E2P m α q W)
include h

theorem pair {u v : ℤ} (hu : u ∈ W) (hv : v ∈ W) (hd : m ∣ u + v - q) : u = α ∧ v = α := by
  by_contra hc
  exact h.miss _ (h.sum_mem hu hv hc) (emod_eq_of_dvd h.q0 (by linarith [h.q2]) hd)

/-- The counting data: `L`, its reflection `R`, sizes. -/
theorem count_data :
    let L := W.erase m
    let R := L.image (fun v => (q - v) % m)
    (∀ v ∈ L, 0 ≤ v ∧ v < m) ∧ 2 * (L.card : ℤ) = m ∧ R.card = L.card ∧
      L ∪ R ⊆ Icc 0 (m - 1) ∧ (∀ s, inR W m s ↔ s % m ∈ L) := by
  intro L R
  have hm0 := h.mpos
  have hLb : ∀ v ∈ L, 0 ≤ v ∧ v < m := by
    intro v hv; have := h.mem_le (mem_erase.1 hv).2; have := (mem_erase.1 hv).1; omega
  refine ⟨hLb, ?_, ?_, ?_, ?_⟩
  · simp only [L]; rw [card_erase_of_mem h.hmm]; have := card_pos.2 ⟨_, h.hmm⟩
    push_cast [Nat.cast_sub this]; linarith [h.card]
  · apply card_image_of_injOn
    intro v hv v' hv' e
    simp only at e
    have h1 := hLb v hv; have h2 := hLb v' hv'
    apply eq_of_dvd_of_bounds h1.1 h1.2 h2.1 h2.2
    have d1 := dvd_sub_emod m (q - v); have d2 := dvd_sub_emod m (q - v')
    rw [e] at d1
    have := dvd_sub d2 d1
    rwa [show q - v' - (q - v') % m - (q - v - (q - v') % m) = v - v' by ring] at this
  · intro w hw
    rcases mem_union.1 hw with hw | hw
    · have := hLb w hw; exact mem_Icc.2 ⟨this.1, by omega⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hw
      exact mem_Icc.2 ⟨Int.emod_nonneg _ hm0.ne', by have := Int.emod_lt_of_pos (q - v) hm0; omega⟩
  · intro s; unfold inR
    simp only [L, mem_erase]
    have := Int.emod_lt_of_pos s hm0
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

/-- Membership in the reflection gives a pair. -/
theorem refl_pair {L : Finset ℤ} {w : ℤ} (hw : w ∈ L.image (fun v => (q - v) % m)) :
    ∃ v ∈ L, m ∣ w + v - q := by
  obtain ⟨v, hv, e⟩ := mem_image.1 hw
  refine ⟨v, hv, ?_⟩
  have := dvd_sub_emod m (q - v); rw [e] at this
  rw [show w + v - q = -(q - v - w) by ring]; exact dvd_neg.2 this

theorem refl_odd (hodd : q % 2 = 1) : ∀ s, inR W m s ↔ ¬ inR W m (q - s) := by
  obtain ⟨hLb, hcL, hcR, hLR, hinR⟩ := h.count_data
  set L := W.erase m
  set R := L.image (fun v => (q - v) % m)
  have hm0 := h.mpos
  have hdisj : Disjoint L R := by
    rw [disjoint_left]
    intro w hwL hwR
    obtain ⟨v, hv, hd⟩ := h.refl_pair hwR
    obtain ⟨e1, e2⟩ := h.pair (mem_erase.1 hwL).2 (mem_erase.1 hv).2 hd
    rw [e1, e2] at hd
    obtain ⟨k, hk⟩ := hd
    obtain ⟨j, hj⟩ : ∃ j, m = 2 * j := ⟨m / 2, by have := h.even; omega⟩
    have : (α + α - q) % 2 = 0 := by rw [hk, hj, mul_assoc]; simp
    omega
  have hcU := card_union_of_disjoint hdisj
  have hIcc : (Icc 0 (m - 1)).card = m.toNat := by rw [Int.card_Icc]; omega
  have hLRe : L ∪ R = Icc 0 (m - 1) := by
    apply eq_of_subset_of_card_le hLR; omega
  intro s
  have hs0 := Int.emod_nonneg s hm0.ne'; have hs1 := Int.emod_lt_of_pos s hm0
  rw [hinR, hinR]
  constructor
  · intro h1 h2
    refine disjoint_left.1 hdisj h1 (mem_image.2 ⟨(q - s) % m, h2, ?_⟩)
    apply emod_eq_of_dvd hs0 hs1
    have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (q - s)
    have := dvd_add d2 d1
    rwa [show q - s - (q - s) % m + (s - s % m) = q - (q - s) % m - s % m by ring] at this
  · intro h2
    have hmem : s % m ∈ L ∪ R := by rw [hLRe]; exact mem_Icc.2 ⟨hs0, by omega⟩
    rcases mem_union.1 hmem with h' | h'
    · exact h'
    · exfalso
      obtain ⟨v, hv, e⟩ := mem_image.1 h'
      apply h2
      have hvb := hLb v hv
      rw [emod_eq_of_dvd hvb.1 hvb.2 (by
        have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (q - v)
        rw [e] at d2
        have := dvd_sub d2 d1
        rwa [show q - v - s % m - (s - s % m) = q - s - v by ring] at this)]
      exact hv

theorem refl_even (hev : q % 2 = 0) :
    m ∣ 2 * α - q ∧ ¬ inR W m (α + m / 2) ∧
      ∀ s, s % m ≠ α → s % m ≠ (α + m / 2) % m → (inR W m s ↔ ¬ inR W m (q - s)) := by
  obtain ⟨hLb, hcL, hcR, hLR, hinR⟩ := h.count_data
  set L := W.erase m
  set R := L.image (fun v => (q - v) % m)
  have hm0 := h.mpos
  have hev' := h.even
  have hα1 := h.α1; have hα2 := h.α2
  set β := (α + m / 2) % m with hβ
  have hβb : 0 ≤ β ∧ β < m := ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
  have hβα : β ≠ α := by
    intro e
    have := dvd_sub_emod m (α + m / 2); rw [← hβ, e] at this
    obtain ⟨k, hk⟩ := this
    have : m / 2 = m * k := by linarith
    have h2 : m = 2 * (m / 2) := by omega
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · nlinarith
    · rw [hk0] at this; omega
    · nlinarith
  -- every element of `L ∩ R` is `α`, a fixed point
  have hinter : ∀ w ∈ L ∩ R, w = α ∧ m ∣ 2 * α - q := by
    intro w hw
    rw [mem_inter] at hw
    obtain ⟨v, hv, hd⟩ := h.refl_pair hw.2
    obtain ⟨e1, e2⟩ := h.pair (mem_erase.1 hw.1).2 (mem_erase.1 hv).2 hd
    subst e1; subst e2; exact ⟨rfl, by rwa [two_mul]⟩
  -- fixed points: `2f ≡ q`; such an `f ∈ [0, m)` is `α` or `β` once `α` is one
  have hfixR : ∀ f, 0 ≤ f → f < m → m ∣ 2 * f - q → f ∈ L → f ∈ R := by
    intro f h0 h1 hd hf
    refine mem_image.2 ⟨f, hf, emod_eq_of_dvd h0 h1 ?_⟩
    rwa [show q - f - f = -(2 * f - q) by ring, dvd_neg]
  have hIcc : (Icc 0 (m - 1)).card = m.toNat := by rw [Int.card_Icc]; omega
  have hcU := card_union_add_card_inter L R
  -- some fixed point lies in `L`
  have hαfix : m ∣ 2 * α - q := by
    by_contra hnot
    have hempty : L ∩ R = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro w hw; exact hnot (hinter w hw).2
    -- the two fixed points `q/2`, `q/2 + m/2` are outside `L ∪ R`
    have hf1 : q / 2 ∉ L ∪ R := by
      intro hw
      have hd : m ∣ 2 * (q / 2) - q := ⟨0, by omega⟩
      have hb : 0 ≤ q / 2 ∧ q / 2 < m := by have := h.q2; have := h.q0; omega
      rcases mem_union.1 hw with hw | hw
      · have := hfixR _ hb.1 hb.2 hd hw
        exact absurd (mem_inter.2 ⟨hw, this⟩) (by rw [hempty]; simp)
      · obtain ⟨v, hv, hd'⟩ := h.refl_pair hw
        have hv' : v = q / 2 := by
          have hvb := hLb v hv
          apply eq_of_dvd_of_bounds hvb.1 hvb.2 hb.1 hb.2
          have := dvd_sub hd' hd
          rwa [show q / 2 + v - q - (2 * (q / 2) - q) = v - q / 2 by ring] at this
        rw [hv'] at hv
        have := hfixR _ hb.1 hb.2 hd hv
        exact absurd (mem_inter.2 ⟨hv, this⟩) (by rw [hempty]; simp)
    have hf2 : q / 2 + m / 2 ∉ L ∪ R := by
      intro hw
      have hd : m ∣ 2 * (q / 2 + m / 2) - q := ⟨1, by omega⟩
      have hb : 0 ≤ q / 2 + m / 2 ∧ q / 2 + m / 2 < m := by have := h.q2; have := h.q0; omega
      rcases mem_union.1 hw with hw | hw
      · have := hfixR _ hb.1 hb.2 hd hw
        exact absurd (mem_inter.2 ⟨hw, this⟩) (by rw [hempty]; simp)
      · obtain ⟨v, hv, hd'⟩ := h.refl_pair hw
        have hv' : v = q / 2 + m / 2 := by
          have hvb := hLb v hv
          apply eq_of_dvd_of_bounds hvb.1 hvb.2 hb.1 hb.2
          have := dvd_sub hd' hd
          rwa [show q / 2 + m / 2 + v - q - (2 * (q / 2 + m / 2) - q) = v - (q / 2 + m / 2) by ring]
            at this
        rw [hv'] at hv
        have := hfixR _ hb.1 hb.2 hd hv
        exact absurd (mem_inter.2 ⟨hv, this⟩) (by rw [hempty]; simp)
    have hsub : L ∪ R ⊆ ((Icc 0 (m - 1)).erase (q / 2)).erase (q / 2 + m / 2) := by
      intro w hw
      refine mem_erase.2 ⟨fun e => hf2 (e ▸ hw), mem_erase.2 ⟨fun e => hf1 (e ▸ hw), hLR hw⟩⟩
    have h5 := card_le_card hsub
    have hq0 := h.q0; have hq2 := h.q2
    rw [card_erase_of_mem (mem_erase.2 ⟨by omega, mem_Icc.2 ⟨by omega, by omega⟩⟩),
      card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), hIcc] at h5
    rw [hempty, card_empty] at hcU
    omega
  have hαL : α ∈ L := mem_erase.2 ⟨by omega, h.αW⟩
  have hβfix : m ∣ 2 * β - q := by
    have := dvd_sub_emod m (α + m / 2); rw [← hβ] at this
    have h3 := dvd_sub hαfix (dvd_mul_of_dvd_right this 2)
    have h2 : m = 2 * (m / 2) := by omega
    have h4 : m ∣ m := dvd_refl m
    have := dvd_add h3 h4
    rwa [show 2 * α - q - 2 * (α + m / 2 - β) + m = 2 * β - q + (m - 2 * (m / 2)) by ring,
      show m - 2 * (m / 2) = 0 by omega, add_zero] at this
  have hβL : β ∉ L := by
    intro hβL
    have := hinter β (mem_inter.2 ⟨hβL, hfixR β hβb.1 hβb.2 hβfix hβL⟩)
    exact hβα this.1
  refine ⟨hαfix, ?_, ?_⟩
  · rw [hinR]; exact hβL
  intro s hsα hsβ
  have hs0 := Int.emod_nonneg s hm0.ne'; have hs1 := Int.emod_lt_of_pos s hm0
  have hinter1 : (L ∩ R).card ≤ 1 := card_le_one.2 (fun a ha b hb => by
    rw [(hinter a ha).1, (hinter b hb).1])
  have hLRe : L ∪ R = (Icc 0 (m - 1)).erase β := by
    apply eq_of_subset_of_card_le
    · intro w hw
      refine mem_erase.2 ⟨fun e => ?_, hLR hw⟩
      subst e
      rcases mem_union.1 hw with hw | hw
      · exact hβL hw
      · obtain ⟨v, hv, hd⟩ := h.refl_pair hw
        have hvb := hLb v hv
        have : v = β := by
          apply eq_of_dvd_of_bounds hvb.1 hvb.2 hβb.1 hβb.2
          have := dvd_sub hd hβfix
          rwa [show β + v - q - (2 * β - q) = v - β by ring] at this
        exact hβL (this ▸ hv)
    · rw [card_erase_of_mem (mem_Icc.2 ⟨hβb.1, by omega⟩)]; omega
  rw [hinR, hinR]
  constructor
  · intro h1 h2
    have hR : s % m ∈ R := mem_image.2 ⟨(q - s) % m, h2, by
      apply emod_eq_of_dvd hs0 hs1
      have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (q - s)
      have := dvd_add d2 d1
      rwa [show q - s - (q - s) % m + (s - s % m) = q - (q - s) % m - s % m by ring] at this⟩
    exact hsα (hinter _ (mem_inter.2 ⟨h1, hR⟩)).1
  · intro h2
    have hmem : s % m ∈ L ∪ R := by rw [hLRe]; exact mem_erase.2 ⟨hsβ, mem_Icc.2 ⟨hs0, by omega⟩⟩
    rcases mem_union.1 hmem with h' | h'
    · exact h'
    · exfalso
      obtain ⟨v, hv, e⟩ := mem_image.1 h'
      apply h2
      have hvb := hLb v hv
      rw [emod_eq_of_dvd hvb.1 hvb.2 (by
        have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (q - v)
        rw [e] at d2
        have := dvd_sub d2 d1
        rwa [show q - v - s % m - (s - s % m) = q - s - v by ring] at this)]
      exact hv

end E2P

end BridgePlan.Finite
