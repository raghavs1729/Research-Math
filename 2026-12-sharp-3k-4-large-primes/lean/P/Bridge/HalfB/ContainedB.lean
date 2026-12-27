import P.Bridge.HalfB.ContainedA

/-!
# Block `HalfB`: Proposition w8b-contained, tools for the identification of `A` and `B`

* `Tight.tight_same`: two tight colourings (Lemma w8b-tight, cases (b), (d)) with the same positions
  `[0, k]`, the same blue set, `k ≥ t + 2` and `|H₁| = |H₂|` have `t₁ = t₂`, `H₁ = H₂` and the same red
  set (cases (b)/(b) and (d)/(d); the mixed case is impossible: `1` is not blue in case (d), so
  `β = 0` in case (b), but `2` is blue in case (d)).
* `Config.col'`: the seam colouring of `K` is a colouring of Lemma w8b-colour also for a subset
  `H' ⊆ H_i` with maximum `t'` (the rule for `H_i` implies it for `H'`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config

set_option linter.unusedSectionVars false

namespace Tight

variable {H1 H2 : Finset ℤ} {t1 t2 k : ℤ} {blue red1 red2 : Finset ℤ}

theorem card_lt_of' {H H' : Finset ℤ} (hs : H ⊆ H') {x : ℤ} (hx : x ∈ H') (hx' : x ∉ H) :
    H.card < H'.card := card_lt_card ⟨hs, fun h => hx' (h hx)⟩

/-- Two tight colourings with the same blue set coincide. -/
theorem tight_same (c1 : Col H1 t1 k blue red1) (c2 : Col H2 t2 k blue red2)
    (ht1 : ((blanks k blue red1).card : ℤ) + 2 * (G H1 t1).card ≤ t1)
    (ht2 : ((blanks k blue red2).card : ℤ) + 2 * (G H2 t2).card ≤ t2)
    (hk1 : t1 + 2 ≤ k) (hk2 : t2 + 2 ≤ k) (hcard : H1.card = H2.card) :
    t1 = t2 ∧ (∀ v, v ∈ H1 ↔ v ∈ H2) ∧ (∀ j, j ∈ red1 ↔ j ∈ red2) := by
  have ch1 := fun v => H_char c1.hnn c1.hle c1.h0 v
  have ch2 := fun v => H_char c2.hnn c2.hle c2.h0 v
  have hred : ∀ (red : Finset ℤ) (P : ℤ → Prop), (∀ j ∈ red, 0 ≤ j ∧ j ≤ k) →
      (∀ j, 0 ≤ j → j ≤ k → (j ∈ red ↔ P j)) → ∀ j, j ∈ red ↔ 0 ≤ j ∧ j ≤ k ∧ P j := by
    intro red P hs hP j
    constructor
    · intro hj; have := hs j hj; exact ⟨this.1, this.2, (hP j this.1 this.2).1 hj⟩
    · rintro ⟨h0, hk, hp⟩; exact (hP j h0 hk).2 hp
  by_cases g1 : (G H1 t1).Nonempty <;> by_cases g2 : (G H2 t2).Nonempty
  · -- (d), (d)
    obtain ⟨d1, -, -, b1⟩ := tight_d c1 ht1 hk1 g1
    obtain ⟨d2, -, -, b2⟩ := tight_d c2 ht2 hk2 g2
    have sub_of : ∀ {Ha Hb : Finset ℤ} {ta tb : ℤ}, (∀ w ∈ Ha, 0 ≤ w) → (∀ w ∈ Ha, w ≤ ta) →
        (0 : ℤ) ∈ Hb → (∀ u, 1 ≤ u → u ≤ ta → (u ∈ Ha ↔ u % 2 = 0)) →
        (∀ u, 1 ≤ u → u ≤ tb → (u ∈ Hb ↔ u % 2 = 0)) → ta ≤ tb → Ha ⊆ Hb := by
      intro Ha Hb ta tb hnn hle h0 da db hab v hv
      have hv0 := hnn v hv; have hvt := hle v hv
      rcases eq_or_lt_of_le hv0 with e | e
      · rw [← e]; exact h0
      · exact (db v (by omega) (by omega)).2 ((da v (by omega) hvt).1 hv)
    have tt : t1 = t2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := card_lt_of' (sub_of c1.hnn c1.hle c2.h0 d1 d2 hlt.le) c2.ht
          (fun hc => by have := c1.hle _ hc; omega)
        omega
      · have := card_lt_of' (sub_of c2.hnn c2.hle c1.h0 d2 d1 hlt.le) c1.ht
          (fun hc => by have := c2.hle _ hc; omega)
        omega
    refine ⟨tt, fun v => ⟨fun hv => sub_of c1.hnn c1.hle c2.h0 d1 d2 tt.le hv,
      fun hv => sub_of c2.hnn c2.hle c1.h0 d2 d1 tt.ge hv⟩, fun j => ?_⟩
    rw [hred red1 _ c1.rsub (fun j h0 hk => (b1 j h0 hk).2),
      hred red2 _ c2.rsub (fun j h0 hk => (b2 j h0 hk).2)]
  · -- mixed
    exfalso
    rw [not_nonempty_iff_eq_empty] at g2
    obtain ⟨d1, -, -, b1⟩ := tight_d c1 ht1 hk1 g1
    obtain ⟨β, hβ0, hβk, hb2⟩ := tight_b c2 ht2 (by omega) g2
    have t2' : 2 ≤ t1 := by
      obtain ⟨u, hu⟩ := g1
      obtain ⟨u1, ut, un⟩ := mem_G.1 hu
      rcases eq_or_lt_of_le ut with e | e
      · exact absurd (e ▸ c1.ht) un
      · omega
    have n1 : (1 : ℤ) ∉ blue := fun h => by have := ((b1 1 (by omega) (by omega)).1).1 h; omega
    have hβ : β = 0 := by
      by_contra hne
      exact n1 (((hb2 1 (by omega) (by omega)).1).2 (by omega))
    have y2 : (2 : ℤ) ∈ blue := ((b1 2 (by omega) (by omega)).1).2 (by norm_num)
    have := ((hb2 2 (by omega) (by omega)).1).1 y2
    omega
  · exfalso
    rw [not_nonempty_iff_eq_empty] at g1
    obtain ⟨d2, -, -, b2⟩ := tight_d c2 ht2 hk2 g2
    obtain ⟨β, hβ0, hβk, hb1⟩ := tight_b c1 ht1 (by omega) g1
    have t2' : 2 ≤ t2 := by
      obtain ⟨u, hu⟩ := g2
      obtain ⟨u1, ut, un⟩ := mem_G.1 hu
      rcases eq_or_lt_of_le ut with e | e
      · exact absurd (e ▸ c2.ht) un
      · omega
    have n1 : (1 : ℤ) ∉ blue := fun h => by have := ((b2 1 (by omega) (by omega)).1).1 h; omega
    have hβ : β = 0 := by
      by_contra hne
      exact n1 (((hb1 1 (by omega) (by omega)).1).2 (by omega))
    have y2 : (2 : ℤ) ∈ blue := ((b2 2 (by omega) (by omega)).1).2 (by norm_num)
    have := ((hb1 2 (by omega) (by omega)).1).1 y2
    omega
  · -- (b), (b)
    rw [not_nonempty_iff_eq_empty] at g1 g2
    obtain ⟨β1, h10, h1k, hb1⟩ := tight_b c1 ht1 (by omega) g1
    obtain ⟨β2, h20, h2k, hb2⟩ := tight_b c2 ht2 (by omega) g2
    have hββ : β1 = β2 := by
      have e1 := ((hb1 β1 h10 (by omega)).1).2 le_rfl
      have e2 := ((hb2 β2 h20 (by omega)).1).2 le_rfl
      have := ((hb2 β1 h10 (by omega)).1).1 e1
      have := ((hb1 β2 h20 (by omega)).1).1 e2
      omega
    have hint : ∀ {H : Finset ℤ} {t : ℤ}, G H t = ∅ → (∀ w ∈ H, 0 ≤ w) → (∀ w ∈ H, w ≤ t) →
        (0 : ℤ) ∈ H → ∀ v, v ∈ H ↔ 0 ≤ v ∧ v ≤ t := by
      intro H t hG hnn hle h0 v
      constructor
      · intro hv; exact ⟨hnn v hv, hle v hv⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with e | e
        · rw [← e]; exact h0
        · by_contra hv
          have := mem_G.2 ⟨by omega, h2, hv⟩
          rw [hG] at this; simp at this
    have i1 := hint g1 c1.hnn c1.hle c1.h0
    have i2 := hint g2 c2.hnn c2.hle c2.h0
    have tt : t1 = t2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hs : H1 ⊆ H2 := fun v hv => (i2 v).2 (by have := (i1 v).1 hv; omega)
        have := card_lt_of' hs c2.ht (fun hc => by have := c1.hle _ hc; omega)
        omega
      · have hs : H2 ⊆ H1 := fun v hv => (i1 v).2 (by have := (i2 v).1 hv; omega)
        have := card_lt_of' hs c1.ht (fun hc => by have := c2.hle _ hc; omega)
        omega
    refine ⟨tt, fun v => by rw [i1, i2, tt], fun j => ?_⟩
    rw [hred red1 _ c1.rsub (fun j h0 hk => (hb1 j h0 hk).2),
      hred red2 _ c2.rsub (fun j h0 hk => (hb2 j h0 hk).2), hββ, tt]

end Tight

namespace Config

variable {p : ℕ} (K : Config p) {n : ℤ} {i a b : Fin 3} {μa μb : ℤ}

/-- The seam colouring is a colouring of Lemma w8b-colour for a subset `H' ⊆ H_i`. -/
theorem col' (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) {H' : Finset ℤ} {t' : ℤ}
    (hsub : H' ⊆ K.H n i) (h0 : (0 : ℤ) ∈ H') (ht : t' ∈ H') (hle : ∀ w ∈ H', w ≤ t')
    (ht1 : 1 ≤ t') (ha : μa ∈ K.V n a) (hb : μb ∈ K.V n b) (hk : 0 ≤ K.Qs - μa - μb) :
    Tight.Col H' t' (K.Qs - μa - μb) (K.blueC n a μa (K.Qs - μa - μb))
      (K.redC n b μa (K.Qs - μa - μb)) := by
  have hdi : ∀ {η : ℤ}, η ∈ H' → η ∈ K.dfc i := fun h => (K.mem_H.1 (hsub h)).1
  refine ⟨h0, fun w hw => H_nonneg (hsub hw), ht, hle, ht1,
    mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hk⟩, by simpa using ha⟩,
    mem_filter.2 ⟨mem_Icc.2 ⟨hk, le_rfl⟩, by rw [show K.Qs - μa - (K.Qs - μa - μb) = μb by ring]; exact hb⟩,
    fun j hj => mem_Icc.1 (mem_filter.1 hj).1, fun j hj => mem_Icc.1 (mem_filter.1 hj).1, ?_, ?_⟩
  · intro j hjb hjr
    have h1 := (K.mem_V'.1 (mem_filter.1 hjb).2).1
    have h2 := (K.mem_V'.1 (mem_filter.1 hjr).2).1
    exact K.forbid hia hab hib h1 h2 (hdi h0) (by ring)
  · intro j hjb j' hjr hjj' hH
    have h1 := (K.mem_V'.1 (mem_filter.1 hjb).2).1
    have h2 := (K.mem_V'.1 (mem_filter.1 hjr).2).1
    exact K.forbid hia hab hib h1 h2 (hdi hH) (by ring)

end Config

end BridgePlan.HalfB
