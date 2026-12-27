import P.Bridge.Finite.TC1

/-!
# THRESHOLD's integer consequence: the last diameter (w4.tex `lem:thlast`, l.1487–1531)

With `m = 2a` and `|D| = m − 2`: no residue outside `P` is doubled; the two missing residues give
`a − 3` pairs `{x, x + h}` modulo `m`; Lemma E3's cut (`cut'`, with `a − 1` for `a`) gives a step
`e ≤ m` with at most three runs (`TC.last`), i.e. property (R) fails.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

set_option maxHeartbeats 1600000 in
/-- **The last diameter.** -/
theorem last (hAP : IntegerAP) (hm : m = 2 * a)
    (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 2) :
    ∃ e, 1 ≤ e ∧ e ≤ m ∧ zruns A e ≤ 3 := by
  have hm0 := h.mpos; have ha := h.ha
  have hPc := h.Pcard
  have hβ : betaR (A + A) m (resid A m) = 0 := by
    have := h.count; have := betaR_nonneg' (A + A) m (resid A m); omega
  -- no doubled residue outside `P`
  have hsingle : ∀ t ∈ A + A, ∀ t' ∈ A + A, t % m = t' % m → t % m ∉ resid A m → t = t' := by
    intro t ht t' ht' e hout
    by_contra hne
    have hdbl := card_double_le (A + A) m (resid A m)
    rw [hβ] at hdbl
    have hmem : t % m ∈ ((resid (A + A) m) \ resid A m).filter
        (fun s => 2 ≤ (fib (A + A) m s).card) := by
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨t, ht, rfl⟩, hout⟩, ?_⟩
      have := card_le_card (show ({t, t'} : Finset ℤ) ⊆ fib (A + A) m (t % m) by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.2 ⟨ht, rfl⟩
        · exact mem_filter.2 ⟨ht', e.symm⟩)
      rwa [card_pair hne] at this
    have := card_pos.2 ⟨_, hmem⟩
    omega
  set P := resid A m with hP
  have hPb : ∀ x ∈ P, 0 ≤ x ∧ x < m := fun x hx => resid_bd hm0 hx
  -- the two missing residues
  set S := resid (A + A) m with hS
  have hSb : S ⊆ Ico 0 m := fun z hz => mem_Ico.2 (resid_bd hm0 hz)
  have e1 := card_sdiff_add_card_eq_card hSb
  rw [Int.card_Ico] at e1
  have e2 : (((Ico 0 m \ S).card : ℕ) : ℤ) + ((S.card : ℕ) : ℤ) = (((m - 0).toNat : ℕ) : ℤ) := by
    exact_mod_cast e1
  rw [Int.toNat_of_nonneg (by omega)] at e2
  obtain ⟨q, hqS, q', hq'S, hqq'⟩ := one_lt_card.1 (show 1 < (Ico 0 m \ S).card by omega)
  obtain ⟨hqI, hq⟩ := mem_sdiff.1 hqS
  obtain ⟨hq'I, hq'⟩ := mem_sdiff.1 hq'S
  have hqb := mem_Ico.1 hqI; have hq'b := mem_Ico.1 hq'I
  -- reflections
  have hinj : ∀ c : ℤ, Set.InjOn (fun x => (c - x) % m) (P : Set ℤ) := by
    intro c x hx y hy e
    have hx' := hPb x hx; have hy' := hPb y hy
    have e' : c - x ≡ c - y [ZMOD m] := e
    have := (e'.sub_left c); simp only [sub_sub_cancel] at this
    have : x % m = y % m := this
    rwa [Int.emod_eq_of_lt hx'.1 hx'.2, Int.emod_eq_of_lt hy'.1 hy'.2] at this
  have hNc : ((Ico 0 m \ P).card : ℤ) = a + 1 := by
    have e1 := card_sdiff_add_card_eq_card (show P ⊆ Ico 0 m from fun x hx => mem_Ico.2 (hPb x hx))
    rw [Int.card_Ico] at e1
    have e2 : (((Ico 0 m \ P).card : ℕ) : ℤ) + ((P.card : ℕ) : ℤ) = (((m - 0).toNat : ℕ) : ℤ) := by
      exact_mod_cast e1
    rw [Int.toNat_of_nonneg (by omega)] at e2
    omega
  set Q1 := P.image (fun x => (q - x) % m)
  set Q2 := P.image (fun x => (q' - x) % m)
  have hQ1c : (Q1.card : ℤ) = a - 1 := by rw [card_image_of_injOn (hinj q)]; exact hPc
  have hQ2c : (Q2.card : ℤ) = a - 1 := by rw [card_image_of_injOn (hinj q')]; exact hPc
  have hQ1N : Q1 ⊆ Ico 0 m \ P := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩,
      h.refl_miss hq hqb hx⟩
  have hQ2N : Q2 ⊆ Ico 0 m \ P := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩,
      h.refl_miss hq' hq'b hx⟩
  have hI : a - 3 ≤ ((Q1 ∩ Q2).card : ℤ) := by
    have e1 := card_union_add_card_inter Q1 Q2
    have e2 := card_le_card (union_subset hQ1N hQ2N)
    push_cast at *; omega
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
  have hPδ : a - 3 ≤ ((P.filter (fun x => (x + δ) % m ∈ P)).card : ℤ) := by
    have : ((Q1 ∩ Q2).image (fun y => (q - y) % m)) ⊆ P.filter (fun x => (x + δ) % m ∈ P) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
      obtain ⟨x1, hx1, rfl⟩ := mem_image.1 hy1
      obtain ⟨x2, hx2, e2⟩ := mem_image.1 hy2
      have hx1b := hPb x1 hx1
      have hback : (q - (q - x1) % m) % m = x1 := by
        have : q - (q - x1) % m ≡ q - (q - x1) [ZMOD m] := (Int.mod_modEq _ m).sub_left q
        rw [show q - (q - x1) = x1 by ring] at this
        rw [this, Int.emod_eq_of_lt hx1b.1 hx1b.2]
      rw [hback]
      refine mem_filter.2 ⟨hx1, ?_⟩
      have hx2b := hPb x2 hx2
      have : x1 + δ ≡ x2 [ZMOD m] := by
        have e2' : q' - x2 ≡ q - x1 [ZMOD m] := by
          show (q' - x2) % m = (q - x1) % m; exact e2
        calc x1 + δ ≡ x1 + (q' - q) [ZMOD m] := (Int.mod_modEq _ m).add_left x1
          _ = q' - (q - x1) := by ring
          _ ≡ q' - (q' - x2) [ZMOD m] := (e2'.symm).sub_left q'
          _ = x2 := by ring
      rw [show (x1 + δ) % m = x2 from by rw [this, Int.emod_eq_of_lt hx2b.1 hx2b.2]]
      exact hx2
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
  obtain ⟨hh, hh1, hha, hpairs⟩ : ∃ hh : ℤ, 1 ≤ hh ∧ hh ≤ a ∧
      a - 3 ≤ ((P.filter (fun v => (v + hh) % m ∈ P)).card : ℤ) := by
    by_cases hδa : δ ≤ a
    · exact ⟨δ, by omega, hδa, hPδ⟩
    · refine ⟨m - δ, by omega, by omega, ?_⟩
      have : (P.filter (fun x => (x + δ) % m ∈ P)).image (fun x => (x + δ) % m) ⊆
          P.filter (fun v => (v + (m - δ)) % m ∈ P) := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hx2, ?_⟩
        have hxb := hPb x hx1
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
        have hxb := hPb x (mem_filter.1 hx).1; have hyb := hPb y (mem_filter.1 hy).1
        have e' : x + δ ≡ y + δ [ZMOD m] := e
        have : x % m = y % m := Int.ModEq.add_right_cancel' δ e'
        rwa [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt hyb.1 hyb.2] at this
  have hpairs' : (a - 1) - 2 ≤ (((A.erase m).filter (fun v => (v + hh) % m ∈ A)).card : ℤ) := by
    have e : (A.erase m).filter (fun v => (v + hh) % m ∈ A) = P.filter (fun v => (v + hh) % m ∈ P) := by
      rw [hP, h.Pe]
      ext v; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2⟩, ⟨by have := Int.emod_lt_of_pos (v + hh) hm0; omega, h3⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩; exact ⟨⟨h1, h2⟩, h3⟩
    rw [e]; omega
  exact cut' hAP m (a - 1) hh A (by omega) (by omega) h.hA h.h0 h.hmA (by have := h.hc; omega)
    hh1 (by omega) hpairs' (by
      intro x z' hx hxh hx0 hxm hz' hz'h hz1 hz2
      by_contra hs
      have hsb : 0 ≤ x + z' ∧ x + z' < m := by omega
      have hsP : (x + z') % m ∉ P := by
        rw [Int.emod_eq_of_lt hsb.1 hsb.2]; intro h'; exact hs ((h.memP).1 h').1
      have := hsingle _ (add_mem_add hx hz') _ (add_mem_add hxh hz'h)
        (by rw [show x + hh + (z' + m - hh) = x + z' + m * 1 by ring, Int.add_mul_emod_self_left])
        hsP
      omega)

end TC

end BridgePlan.Finite
