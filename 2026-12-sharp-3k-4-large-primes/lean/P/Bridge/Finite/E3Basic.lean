import P.Bridge.Finite.Common

/-!
# Lemma E3 (w4b.tex, `lem:w4b-E3`): setting and the reflections in the two missing residues

`W = A ∪ B ⊆ [0, m]`, `m = 2a`, `A = W ∖ {α}`, `B = W ∖ {β}`, `T = A + B` misses exactly the residues
`q ≠ q'`, no residue outside `Λ` has two representatives in `T`. For a missing `κ`, `F_κ = Λ ∩ (κ − Λ)`
consists of fixed points of `w ↦ κ − w` in `{α, β}`; `F_κ = ∅` for `κ` odd, `F_κ ≠ ∅` for `κ` even;
`|F_q| + |F_{q'}| ≤ 2`; and `|Λ ∩ (Λ − d)| ≥ a − |F_q| − |F_{q'}|` for `d = q' − q` (eq. `eq:w4b-E3pairs`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Removing a point that is not interior to a `d`-run does not increase the number of `d`-runs. -/
theorem zruns_erase_le (W : Finset ℤ) (x d : ℤ) (hx : x ∈ W) (hd : 0 < d)
    (hint : ¬ (x - d ∈ W ∧ x + d ∈ W)) : zruns (W.erase x) d ≤ zruns W d := by
  unfold zruns
  by_cases hxd : x - d ∈ W
  · -- `x + d ∉ W`: starts of `W ∖ {x}` are starts of `W`
    have hxd' : x + d ∉ W := fun h' => hint ⟨hxd, h'⟩
    apply card_le_card
    intro w hw
    simp only [mem_filter, mem_erase] at hw ⊢
    refine ⟨hw.1.2, fun h' => ?_⟩
    have e : w - d = x := by by_contra hne; exact hw.2 ⟨hne, h'⟩
    have : w = x + d := by linarith
    exact hxd' (this ▸ hw.1.2)
  · -- `x` is a start of `W`; the new start `x + d` (if any) replaces it
    refine card_le_card_of_injOn (fun w => if w = x + d then x else w) ?_ ?_
    · intro w hw
      simp only [coe_filter, mem_erase, Set.mem_ofPred_eq] at hw
      simp only [coe_filter, Set.mem_ofPred_eq]
      split_ifs with e
      · exact ⟨hx, hxd⟩
      · refine ⟨hw.1.2, fun h' => hw.2 ⟨fun e2 => ?_, h'⟩⟩
        exact e (by linarith)
    · intro w hw w' hw' e
      simp only [coe_filter, mem_erase, Set.mem_ofPred_eq] at hw hw'
      simp only at e
      split_ifs at e with e1 e2 e2
      · rw [e1, e2]
      · exact absurd e.symm hw'.1.1
      · exact absurd e hw.1.1
      · exact e

/-- Hypotheses of Lemma E3. -/
structure E3P (m α β q q' : ℤ) (W : Finset ℤ) : Prop where
  hm : 20 ≤ m
  even : m % 2 = 0
  sub : InIcc W m
  h0 : (0 : ℤ) ∈ W
  hmm : m ∈ W
  card : 2 * (W.card : ℤ) = m + 2
  α1 : 1 ≤ α
  α2 : α ≤ m - 1
  αW : α ∈ W
  β1 : 1 ≤ β
  β2 : β ≤ m - 1
  βW : β ∈ W
  αβ : α ≠ β
  q0 : 0 ≤ q
  q2 : q ≤ m - 1
  q'0 : 0 ≤ q'
  q'2 : q' ≤ m - 1
  qq' : q ≠ q'
  miss : ∀ t ∈ W.erase α + W.erase β, t % m ≠ q ∧ t % m ≠ q'
  hD : ((resid (W.erase α + W.erase β) m).card : ℤ) = m - 2
  nodup : ∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ W →
    ¬ (s ∈ W.erase α + W.erase β ∧ s + m ∈ W.erase α + W.erase β)

namespace E3P

variable {m α β q q' : ℤ} {W : Finset ℤ} (h : E3P m α β q q' W)
include h

theorem mpos : 0 < m := by linarith [h.hm]

theorem mem_le {w : ℤ} (hw : w ∈ W) : 0 ≤ w ∧ w ≤ m := h.sub w hw

/-- A missing residue. -/
def Missing (q q' κ : ℤ) : Prop := κ = q ∨ κ = q'

theorem pair {κ u v : ℤ} (hκ : κ = q ∨ κ = q') (hu : u ∈ W) (hv : v ∈ W) (hd : m ∣ u + v - κ) :
    u = v ∧ (u = α ∨ u = β) := by
  by_contra hc
  have hT := sum_mem_erase h.αβ hu hv hc
  have hκb : 0 ≤ κ ∧ κ < m := by
    rcases hκ with rfl | rfl
    · exact ⟨h.q0, by linarith [h.q2]⟩
    · exact ⟨h.q'0, by linarith [h.q'2]⟩
  have e := emod_eq_of_dvd hκb.1 hκb.2 hd
  rcases hκ with rfl | rfl
  · exact (h.miss _ hT).1 e
  · exact (h.miss _ hT).2 e

/-- `L = W ∖ {m}` represents `Λ`. -/
theorem L_data : (∀ v ∈ W.erase m, 0 ≤ v ∧ v < m) ∧ 2 * ((W.erase m).card : ℤ) = m ∧
    (∀ s, inR W m s ↔ s % m ∈ W.erase m) := by
  have hm0 := h.mpos
  refine ⟨fun v hv => by have := h.mem_le (mem_erase.1 hv).2; have := (mem_erase.1 hv).1; omega,
    ?_, ?_⟩
  · rw [card_erase_of_mem h.hmm]; have := card_pos.2 ⟨_, h.hmm⟩
    push_cast [Nat.cast_sub this]; linarith [h.card]
  · intro s; unfold inR; rw [mem_erase]
    have := Int.emod_lt_of_pos s hm0
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

/-- The reflection of `L` in `κ`. -/
def Rf (m κ : ℤ) (L : Finset ℤ) : Finset ℤ := L.image (fun v => (κ - v) % m)

theorem Rf_card (κ : ℤ) : (Rf m κ (W.erase m)).card = (W.erase m).card := by
  obtain ⟨hLb, -, -⟩ := h.L_data
  apply card_image_of_injOn
  intro v hv v' hv' e
  simp only at e
  have h1 := hLb v hv; have h2 := hLb v' hv'
  apply eq_of_dvd_of_bounds h1.1 h1.2 h2.1 h2.2
  have d1 := dvd_sub_emod m (κ - v); have d2 := dvd_sub_emod m (κ - v')
  rw [e] at d1
  have := dvd_sub d2 d1
  rwa [show κ - v' - (κ - v') % m - (κ - v - (κ - v') % m) = v - v' by ring] at this

theorem Rf_bound (κ : ℤ) {w : ℤ} (hw : w ∈ Rf m κ (W.erase m)) : 0 ≤ w ∧ w < m := by
  obtain ⟨v, -, rfl⟩ := mem_image.1 hw
  exact ⟨Int.emod_nonneg _ h.mpos.ne', Int.emod_lt_of_pos _ h.mpos⟩

theorem Rf_pair (κ : ℤ) {w : ℤ} (hw : w ∈ Rf m κ (W.erase m)) :
    ∃ v ∈ W.erase m, m ∣ w + v - κ := by
  obtain ⟨v, hv, e⟩ := mem_image.1 hw
  refine ⟨v, hv, ?_⟩
  have := dvd_sub_emod m (κ - v); rw [e] at this
  rw [show w + v - κ = -(κ - v - w) by ring]; exact dvd_neg.2 this

/-- Elements of `F_κ = L ∩ R_κ` are fixed points in `{α, β}`. -/
theorem F_fix {κ : ℤ} (hκ : κ = q ∨ κ = q') {w : ℤ} (hw : w ∈ (W.erase m) ∩ Rf m κ (W.erase m)) :
    (w = α ∨ w = β) ∧ m ∣ 2 * w - κ := by
  rw [mem_inter] at hw
  obtain ⟨v, hv, hd⟩ := h.Rf_pair κ hw.2
  obtain ⟨e1, e2⟩ := h.pair hκ (mem_erase.1 hw.1).2 (mem_erase.1 hv).2 hd
  exact ⟨e2, by rw [two_mul]; nth_rewrite 2 [e1]; exact hd⟩

theorem fix_mem_F {κ : ℤ} {w : ℤ} (hwL : w ∈ W.erase m) (hd : m ∣ 2 * w - κ) :
    w ∈ (W.erase m) ∩ Rf m κ (W.erase m) := by
  obtain ⟨hLb, -, -⟩ := h.L_data
  have hb := hLb w hwL
  refine mem_inter.2 ⟨hwL, mem_image.2 ⟨w, hwL, emod_eq_of_dvd hb.1 hb.2 ?_⟩⟩
  rwa [show κ - w - w = -(2 * w - κ) by ring, dvd_neg]

/-- No residue is a fixed point of both missing residues. -/
theorem fix_unique {w : ℤ} (h1 : m ∣ 2 * w - q) (h2 : m ∣ 2 * w - q') : False := by
  have := dvd_sub h2 h1
  rw [show 2 * w - q' - (2 * w - q) = q - q' by ring] at this
  exact h.qq' (eq_of_dvd_of_bounds h.q0 (by linarith [h.q2]) h.q'0 (by linarith [h.q'2]) this)

theorem F_sum_le :
    ((W.erase m) ∩ Rf m q (W.erase m)).card + ((W.erase m) ∩ Rf m q' (W.erase m)).card ≤ 2 := by
  rw [← card_union_of_disjoint]
  · apply le_trans (card_le_card (t := {α, β}) ?_) card_le_two
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · rcases (h.F_fix (.inl rfl) hw).1 with e | e <;> simp [e]
    · rcases (h.F_fix (.inr rfl) hw).1 with e | e <;> simp [e]
  · rw [disjoint_left]
    intro w h1 h2
    exact h.fix_unique (h.F_fix (.inl rfl) h1).2 (h.F_fix (.inr rfl) h2).2

theorem F_odd {κ : ℤ} (hκ : κ = q ∨ κ = q') (hodd : κ % 2 = 1) :
    (W.erase m) ∩ Rf m κ (W.erase m) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨k, hk⟩ := (h.F_fix hκ hw).2
  obtain ⟨j, hj⟩ : ∃ j, m = 2 * j := ⟨m / 2, by have := h.even; omega⟩
  have : (2 * w - κ) % 2 = 0 := by rw [hk, hj, mul_assoc]; simp
  omega

/-- For `κ` odd, `κ − Λ = Λᶜ`. -/
theorem refl_odd {κ : ℤ} (hκ : κ = q ∨ κ = q') (hodd : κ % 2 = 1) :
    ∀ s, inR W m s ↔ ¬ inR W m (κ - s) := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm0 := h.mpos
  have hF := h.F_odd hκ hodd
  have hcR := h.Rf_card κ
  set L := W.erase m
  set R := Rf m κ L
  have hdisj : Disjoint L R := disjoint_iff_inter_eq_empty.2 hF
  have hcU := card_union_of_disjoint hdisj
  have hLR : L ∪ R ⊆ Icc 0 (m - 1) := by
    intro w hw; rcases mem_union.1 hw with hw | hw
    · have := hLb w hw; exact mem_Icc.2 ⟨this.1, by omega⟩
    · have := h.Rf_bound κ hw; exact mem_Icc.2 ⟨this.1, by omega⟩
  have hIcc : (Icc 0 (m - 1)).card = m.toNat := by rw [Int.card_Icc]; omega
  have hLRe : L ∪ R = Icc 0 (m - 1) := by
    apply eq_of_subset_of_card_le hLR; omega
  intro s
  have hs0 := Int.emod_nonneg s hm0.ne'; have hs1 := Int.emod_lt_of_pos s hm0
  rw [hinR, hinR]
  constructor
  · intro h1 h2
    refine disjoint_left.1 hdisj h1 (mem_image.2 ⟨(κ - s) % m, h2, ?_⟩)
    apply emod_eq_of_dvd hs0 hs1
    have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (κ - s)
    have := dvd_add d2 d1
    rwa [show κ - s - (κ - s) % m + (s - s % m) = κ - (κ - s) % m - s % m by ring] at this
  · intro h2
    have hmem : s % m ∈ L ∪ R := by rw [hLRe]; exact mem_Icc.2 ⟨hs0, by omega⟩
    rcases mem_union.1 hmem with h' | h'
    · exact h'
    · exfalso
      obtain ⟨v, hv, e⟩ := mem_image.1 h'
      apply h2
      have hvb := hLb v hv
      rw [emod_eq_of_dvd hvb.1 hvb.2 (by
        have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (κ - v)
        rw [e] at d2
        have := dvd_sub d2 d1
        rwa [show κ - v - s % m - (s - s % m) = κ - s - v by ring] at this)]
      exact hv

/-- For `κ` even, some fixed point lies in `Λ`. -/
theorem F_even {κ : ℤ} (hκ : κ = q ∨ κ = q') (hev : κ % 2 = 0) :
    ((W.erase m) ∩ Rf m κ (W.erase m)).Nonempty := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm0 := h.mpos; have hevm := h.even
  have hκb : 0 ≤ κ ∧ κ ≤ m - 1 := by
    rcases hκ with rfl | rfl
    · exact ⟨h.q0, h.q2⟩
    · exact ⟨h.q'0, h.q'2⟩
  have hcR := h.Rf_card κ
  set L := W.erase m
  set R := Rf m κ L
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  -- the two fixed points `κ/2`, `κ/2 + m/2` lie outside `L ∪ R`
  have hout : ∀ f, 0 ≤ f → f < m → m ∣ 2 * f - κ → f ∉ L ∪ R := by
    intro f h0 h1 hd hf
    rcases mem_union.1 hf with hf | hf
    · have := h.fix_mem_F hf hd; rw [hne] at this; simp at this
    · obtain ⟨v, hv, hd'⟩ := h.Rf_pair κ hf
      have hvb := hLb v hv
      have : v = f := by
        apply eq_of_dvd_of_bounds hvb.1 hvb.2 h0 h1
        have := dvd_sub hd' hd
        rwa [show f + v - κ - (2 * f - κ) = v - f by ring] at this
      rw [this] at hv
      have := h.fix_mem_F hv hd; rw [hne] at this; simp at this
  have h1 := hout (κ / 2) (by omega) (by omega) ⟨0, by omega⟩
  have h2 := hout (κ / 2 + m / 2) (by omega) (by omega) ⟨1, by omega⟩
  have hsub : L ∪ R ⊆ ((Icc 0 (m - 1)).erase (κ / 2)).erase (κ / 2 + m / 2) := by
    intro w hw
    refine mem_erase.2 ⟨fun e => h2 (e ▸ hw), mem_erase.2 ⟨fun e => h1 (e ▸ hw), ?_⟩⟩
    rcases mem_union.1 hw with hw | hw
    · have := hLb w hw; exact mem_Icc.2 ⟨this.1, by omega⟩
    · have := h.Rf_bound κ hw; exact mem_Icc.2 ⟨this.1, by omega⟩
  have h5 := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.2 ⟨by omega, mem_Icc.2 ⟨by omega, by omega⟩⟩),
    card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc] at h5
  have hcU := card_union_add_card_inter L R
  rw [hne, card_empty, hcR] at hcU
  omega

/-- Eq. `eq:w4b-E3pairs`: at least `a − |F_q| − |F_{q'}|` points `v ∈ Λ` with `v + d ∈ Λ`,
`d = q' − q`. -/
theorem pairs_bound :
    (W.erase m).card - ((W.erase m) ∩ Rf m q (W.erase m)).card -
      ((W.erase m) ∩ Rf m q' (W.erase m)).card ≤
    ((W.erase m).filter (fun v => (v + (q' - q)) % m ∈ W.erase m)).card := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm0 := h.mpos
  have hR := h.Rf_card q; have hR' := h.Rf_card q'
  set L := W.erase m
  set R := Rf m q L
  set R' := Rf m q' L
  -- `R ∖ L` and `R' ∖ L` lie in the complement of `L` in `[0, m)`
  have hsub : (R \ L) ∪ (R' \ L) ⊆ Icc 0 (m - 1) \ L := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · rw [mem_sdiff] at hw ⊢; have := h.Rf_bound q hw.1; exact ⟨mem_Icc.2 ⟨this.1, by omega⟩, hw.2⟩
    · rw [mem_sdiff] at hw ⊢; have := h.Rf_bound q' hw.1; exact ⟨mem_Icc.2 ⟨this.1, by omega⟩, hw.2⟩
  have hc1 := card_le_card hsub
  rw [card_sdiff_of_subset (fun v hv => mem_Icc.2 ⟨(hLb v hv).1, by have := (hLb v hv).2; omega⟩),
    Int.card_Icc] at hc1
  have hc2 := card_union_add_card_inter (R \ L) (R' \ L)
  have e1 : (R \ L).card = R.card - (L ∩ R).card := by
    rw [← card_sdiff_add_card_inter R L, inter_comm]; omega
  have e2 : (R' \ L).card = R'.card - (L ∩ R').card := by
    rw [← card_sdiff_add_card_inter R' L, inter_comm]; omega
  have hi1 := card_le_card (inter_subset_left (s₁ := L) (s₂ := R))
  have hi2 := card_le_card (inter_subset_left (s₁ := L) (s₂ := R'))
  -- the intersection injects into the pairs
  have hinj : ((R \ L) ∩ (R' \ L)).card ≤ (L.filter (fun v => (v + (q' - q)) % m ∈ L)).card := by
    apply card_le_card_of_injOn (fun w => (q - w) % m)
    · intro w hw
      simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_sdiff] at hw
      obtain ⟨v, hv, e⟩ := mem_image.1 hw.1.1
      obtain ⟨v', hv', e'⟩ := mem_image.1 hw.2.1
      have hvb := hLb v hv; have hvb' := hLb v' hv'
      have hv1 : (q - w) % m = v := by
        apply emod_eq_of_dvd hvb.1 hvb.2
        have := dvd_sub_emod m (q - v); rw [e] at this
        rw [show q - w - v = q - v - w by ring]; exact this
      simp only [coe_filter, Set.mem_ofPred_eq, hv1]
      refine ⟨hv, ?_⟩
      have : (v + (q' - q)) % m = v' := by
        apply emod_eq_of_dvd hvb'.1 hvb'.2
        have d1 := dvd_sub_emod m (q - v); rw [e] at d1
        have d2 := dvd_sub_emod m (q' - v'); rw [e'] at d2
        have := dvd_sub d1 d2
        rw [show v + (q' - q) - v' = -(q - v - w - (q' - v' - w)) by ring]; exact dvd_neg.2 this
      rw [this]; exact hv'
    · intro w hw w' hw' e
      simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_sdiff] at hw hw'
      have hb := h.Rf_bound q hw.1.1; have hb' := h.Rf_bound q hw'.1.1
      apply eq_of_dvd_of_bounds hb.1 hb.2 hb'.1 hb'.2
      have d1 := dvd_sub_emod m (q - w); have d2 := dvd_sub_emod m (q - w')
      simp only at e; rw [e] at d1
      have := dvd_sub d2 d1
      rwa [show q - w' - (q - w') % m - (q - w - (q - w') % m) = w - w' by ring] at this
  omega

end E3P

end BridgePlan.Finite
