import P.Bridge.Finite.EO2b

/-!
# Prop E0 (b), odd case, one missing residue: the cut (w4b l.874–893)

`q − Λ` and `q' − (Λ ∖ {z})` lie in `Λᶜ` (`a + 1` residues), so they share `a − 2` residues, which give
`a − 2` pairs `{x, x + δ}` in `Λ`, `δ = q' − q`; with `h ∈ [1, a]` the representative of `±δ`, Lemma
E3's cut (`cut'`) gives `zruns W e ≤ 3`; `z` is not interior (`2z ∉ T`), so `A = W ∖ {z}` has at most
three `e`-runs.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace EO

variable {m a b : ℤ} {A B : Finset ℤ} (h : EO m a b A B)
include h

set_option maxHeartbeats 1600000 in
/-- **One missing residue**: few runs. -/
theorem one_miss (hAP : IntegerAP)
    (hD1 : ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) = 2 * a) : FewRuns A B m := by
  have hm0 := h.mpos; have hm := h.hm; have ha := h.ha
  have hΛc := h.Λcard
  obtain ⟨z, hz0⟩ := card_eq_one.1 (show ((A ∪ B) \ A).card = 1 by have := h.WA1; omega)
  have hz : z ∈ (A ∪ B) \ A := by rw [hz0]; exact mem_singleton_self _
  obtain ⟨hzW, hzA⟩ := mem_sdiff.1 hz
  have hzm : z ≠ m := fun e => hzA (e ▸ h.hmA)
  have hzΛ : z ∈ resid (A ∪ B) m := (h.memΛ).2 ⟨hzW, hzm⟩
  set Λ := resid (A ∪ B) m with hΛ
  have hΛb : ∀ x ∈ Λ, 0 ≤ x ∧ x < m := fun x hx => resid_bd hm0 hx
  -- the missing residue `q`
  obtain ⟨q, hqI, hq⟩ : ∃ q ∈ Ico 0 m, q ∉ resid ((A ∪ B) + (A ∪ B)) m := by
    by_contra hno; push Not at hno
    have := card_le_card (show Ico 0 m ⊆ resid ((A ∪ B) + (A ∪ B)) m from hno)
    rw [Int.card_Ico] at this; omega
  have hqb := mem_Ico.1 hqI
  set q' := (2 * z) % m with hq'
  have hq'b : 0 ≤ q' ∧ q' < m := ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
  have hq'D : q' ∈ resid ((A ∪ B) + (A ∪ B)) m :=
    mem_resid.2 ⟨z + z, add_mem_add hzW hzW, by rw [hq']; ring_nf⟩
  have hqq' : q ≠ q' := fun e => hq (e ▸ hq'D)
  -- the two reflections inside `Λᶜ`
  have hNc : ((Ico 0 m \ Λ).card : ℤ) = a + 1 := by
    have e1 := card_sdiff_add_card_eq_card (show Λ ⊆ Ico 0 m from fun x hx => mem_Ico.2 (hΛb x hx))
    rw [Int.card_Ico] at e1
    have e2 : (((Ico 0 m \ Λ).card : ℕ) : ℤ) + ((Λ.card : ℕ) : ℤ) = (((m - 0).toNat : ℕ) : ℤ) := by
      exact_mod_cast e1
    rw [Int.toNat_of_nonneg (by omega)] at e2
    omega
  have hinj : ∀ c : ℤ, Set.InjOn (fun x => (c - x) % m) (Λ : Set ℤ) := by
    intro c x hx y hy e
    have hx' := hΛb x hx; have hy' := hΛb y hy
    have e' : c - x ≡ c - y [ZMOD m] := e
    have := (e'.sub_left c); simp only [sub_sub_cancel] at this
    have : x % m = y % m := this
    rwa [Int.emod_eq_of_lt hx'.1 hx'.2, Int.emod_eq_of_lt hy'.1 hy'.2] at this
  set Q1 := Λ.image (fun x => (q - x) % m) with hQ1
  set Q2 := (Λ.erase z).image (fun x => (q' - x) % m) with hQ2
  have hQ1c : (Q1.card : ℤ) = a := by
    rw [hQ1, card_image_of_injOn (hinj q)]; exact hΛc
  have hQ2c : (Q2.card : ℤ) = a - 1 := by
    rw [hQ2, card_image_of_injOn ((hinj q').mono (by simp [Set.subset_def]; intro x hx _; exact hx)),
      card_erase_of_mem hzΛ]
    have : 1 ≤ Λ.card := card_pos.2 ⟨z, hzΛ⟩
    push_cast; omega
  have hQ1N : Q1 ⊆ Ico 0 m \ Λ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩,
      h.refl_q hD1 hq hqb hx⟩
  have hQ2N : Q2 ⊆ Ico 0 m \ Λ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨hxz, hx⟩ := mem_erase.1 hx
    exact mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩,
      h.refl_q' hD1 hz hx hxz⟩
  have hI : a - 2 ≤ ((Q1 ∩ Q2).card : ℤ) := by
    have e1 := card_union_add_card_inter Q1 Q2
    have e2 := card_le_card (union_subset hQ1N hQ2N)
    push_cast at *; omega
  -- pairs at difference `δ = q' − q`
  set δ := (q' - q) % m with hδ
  have hδb : 0 ≤ δ ∧ δ < m := ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
  have hδ0 : δ ≠ 0 := by
    intro e
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero e
    rcases lt_trichotomy t 0 with h' | h' | h'
    · have : m * t ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) hm0.le
      omega
    · rw [h', mul_zero] at ht; exact hqq' (by omega)
    · have : m * 1 ≤ m * t := mul_le_mul_of_nonneg_left (by omega) hm0.le
      omega
  have hPδ : a - 2 ≤ ((Λ.filter (fun x => (x + δ) % m ∈ Λ)).card : ℤ) := by
    have : ((Q1 ∩ Q2).image (fun y => (q - y) % m)) ⊆ Λ.filter (fun x => (x + δ) % m ∈ Λ) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
      obtain ⟨x1, hx1, rfl⟩ := mem_image.1 hy1
      obtain ⟨x2, hx2, e2⟩ := mem_image.1 hy2
      have hx1b := hΛb x1 hx1
      have hback : (q - (q - x1) % m) % m = x1 := by
        have : q - (q - x1) % m ≡ q - (q - x1) [ZMOD m] := (Int.mod_modEq _ m).sub_left q
        rw [show q - (q - x1) = x1 by ring] at this
        rw [this, Int.emod_eq_of_lt hx1b.1 hx1b.2]
      rw [hback]
      refine mem_filter.2 ⟨hx1, ?_⟩
      have hx2b := hΛb x2 (mem_of_mem_erase hx2)
      have : x1 + δ ≡ x2 [ZMOD m] := by
        have e2' : q' - x2 ≡ q - x1 [ZMOD m] := by
          show (q' - x2) % m = (q - x1) % m; exact e2
        calc x1 + δ ≡ x1 + (q' - q) [ZMOD m] := (Int.mod_modEq _ m).add_left x1
          _ = q' - (q - x1) := by ring
          _ ≡ q' - (q' - x2) [ZMOD m] := (e2'.symm).sub_left q'
          _ = x2 := by ring
      rw [show (x1 + δ) % m = x2 from by rw [this, Int.emod_eq_of_lt hx2b.1 hx2b.2]]
      exact mem_of_mem_erase hx2
    have hc := card_le_card this
    rw [card_image_of_injOn] at hc
    · push_cast at hc ⊢; omega
    · intro y hy y' hy' e
      have hyb := mem_Ico.1 (mem_sdiff.1 (hQ1N (mem_inter.1 hy).1)).1
      have hy'b := mem_Ico.1 (mem_sdiff.1 (hQ1N (mem_inter.1 hy').1)).1
      have e' : q - y ≡ q - y' [ZMOD m] := e
      have := e'.sub_left q; simp only [sub_sub_cancel] at this
      have : y % m = y' % m := this
      rwa [Int.emod_eq_of_lt hyb.1 hyb.2, Int.emod_eq_of_lt hy'b.1 hy'b.2] at this
  -- the step `h ∈ [1, a]`
  obtain ⟨hh, hh1, hha, hpairs⟩ : ∃ hh : ℤ, 1 ≤ hh ∧ hh ≤ a ∧
      a - 2 ≤ ((Λ.filter (fun v => (v + hh) % m ∈ Λ)).card : ℤ) := by
    by_cases hδa : δ ≤ a
    · exact ⟨δ, by omega, hδa, hPδ⟩
    · refine ⟨m - δ, by omega, by omega, ?_⟩
      have : (Λ.filter (fun x => (x + δ) % m ∈ Λ)).image (fun x => (x + δ) % m) ⊆
          Λ.filter (fun v => (v + (m - δ)) % m ∈ Λ) := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hx2, ?_⟩
        have hxb := hΛb x hx1
        have : (x + δ) % m + (m - δ) ≡ x [ZMOD m] := by
          calc (x + δ) % m + (m - δ) ≡ x + δ + (m - δ) [ZMOD m] := (Int.mod_modEq _ m).add_right _
            _ = x + m * 1 := by ring
            _ ≡ x [ZMOD m] := by simp [Int.ModEq]
        rw [show ((x + δ) % m + (m - δ)) % m = x from by
          rw [this, Int.emod_eq_of_lt hxb.1 hxb.2]]
        exact hx1
      have hc := card_le_card this
      rw [card_image_of_injOn] at hc
      · push_cast at hc ⊢; omega
      · intro x hx y hy e
        have hxb := hΛb x (mem_filter.1 hx).1; have hyb := hΛb y (mem_filter.1 hy).1
        have e' : x + δ ≡ y + δ [ZMOD m] := e
        have : x % m = y % m := Int.ModEq.add_right_cancel' δ e'
        rwa [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt hyb.1 hyb.2] at this
  -- the cut
  have hpairs' : a - 2 ≤ ((((A ∪ B).erase m).filter (fun v => (v + hh) % m ∈ A ∪ B)).card : ℤ) := by
    have e : ((A ∪ B).erase m).filter (fun v => (v + hh) % m ∈ A ∪ B) =
        Λ.filter (fun v => (v + hh) % m ∈ Λ) := by
      rw [hΛ, h.Λe]
      ext v; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2⟩, ⟨by have := Int.emod_lt_of_pos (v + hh) hm0; omega, h3⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩; exact ⟨⟨h1, h2⟩, h3⟩
    rw [e]; exact hpairs
  obtain ⟨e, he1, hem, hr⟩ := cut' hAP m a hh (A ∪ B) (by omega) (by omega) h.Wb h.h0W h.hmW h.hW
    hh1 (by omega) hpairs' (by
      intro x z' hx hxh hx0 hxm hz' hz'h hz1 hz2
      by_contra hs
      have hsb : 0 ≤ x + z' ∧ x + z' < m := by omega
      have hsΛ : (x + z') % m ∉ Λ := by
        rw [Int.emod_eq_of_lt hsb.1 hsb.2]; intro h'; exact hs ((h.memΛ).1 h').1
      have := h.single2W hD1 (add_mem_add hx hz') (add_mem_add hxh hz'h)
        (by rw [show x + hh + (z' + m - hh) = x + z' + m * 1 by ring, Int.add_mul_emod_self_left])
        hsΛ
      omega)
  -- `z` is not interior
  have hint : ¬ (z - e ∈ A ∪ B ∧ z + e ∈ A ∪ B) := by
    rintro ⟨h1, h2⟩
    apply h.twoz hD1 hz
    rw [show 2 * z = (z - e) + (z + e) by ring]
    exact pair_T h.hA1 h.hB1 h1 h2 (by omega)
  have hAe : A = (A ∪ B).erase z := by
    ext x; simp only [mem_erase]
    constructor
    · intro hx; exact ⟨fun e' => hzA (e' ▸ hx), mem_union_left _ hx⟩
    · rintro ⟨hne, hx⟩
      by_contra hxA
      have : x ∈ (A ∪ B) \ A := mem_sdiff.2 ⟨hx, hxA⟩
      rw [hz0] at this; exact hne (mem_singleton.1 this)
  exact ⟨e, he1, hem, Or.inl (by rw [hAe]; exact (zruns_erase_le _ z e hzW (by omega) hint).trans hr)⟩

end EO

end BridgePlan.Finite
