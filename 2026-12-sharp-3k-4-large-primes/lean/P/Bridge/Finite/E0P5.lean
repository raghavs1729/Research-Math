import P.Bridge.Finite.E0P4

/-!
# Prop E0 (a): the periodic sum, type (IV), non-nested images (w4b l.802–825)

By `EP.one_out`, `U = K ∪ {x₁}`, `V = K ∪ {y₁}` (`K = U ∩ V`, here `Kc`), and `u' − 2 ≥ 1` classes of
`W` lie outside `U ∪ V`. `i = 0`: each costs `h − 1`, against `β ≤ 1`. `i = 1`: `β = 0` forces `h = 2`,
`j = 1`, `k = 1`; then `x₁`, `y₁` are the deficient classes, the classes of `Kc` are full,
`Kc + Kc ⊆ U ∪ V` in `ℤ/2u'`, and Kneser leaves only `Kc + Kc = U` or `V` periodic, so `W` is
periodic: a contradiction.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace EP

variable {n K : ℤ} {A B : Finset ℤ} (h : EP n A B K)
include h

set_option maxHeartbeats 3200000 in
/-- Non-nested images are impossible in type (IV). -/
theorem nonnestedIV (hK : KneserRes) (hIV : IV n K A B)
    (hW1 : ((resid (A + B) K).card : ℤ) + 1 = K) (hu3 : 3 ≤ (resid A K).card)
    (hUV : ¬ resid A K ⊆ resid B K) (hVU : ¬ resid B K ⊆ resid A K) : False := by
  have hn := h.npos; have hK0 := h.Kpos; have hKd := h.hKd
  obtain ⟨X0, hX0U, hX0V⟩ := not_subset.1 hUV
  obtain ⟨Y0, hY0V, hY0U⟩ := not_subset.1 hVU
  obtain ⟨hi1, huv', htj, hXo, hYo⟩ := h.one_out hK hX0U hX0V hY0V hY0U
  obtain ⟨hW, hij, hbud⟩ := h.sizes hK
  have hβ0 := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  have hh2 := h.h2; have huv := h.ed.huv; have hkk := h.ed.hk; have hu := h.ed.hu
  have hAU := h.AU; have hBV := h.BV
  set U := resid A K with hU
  set V := resid B K with hV
  set Kc := U ∩ V with hKc
  have hUe : U = insert X0 Kc := by
    ext z; simp only [mem_insert, hKc, mem_inter]
    constructor
    · intro hz; by_cases hzV : z ∈ V
      · exact Or.inr ⟨hz, hzV⟩
      · exact Or.inl (hXo z hz hzV)
    · rintro (rfl | ⟨hz, -⟩)
      · exact hX0U
      · exact hz
  have hVe : V = insert Y0 Kc := by
    ext z; simp only [mem_insert, hKc, mem_inter]
    constructor
    · intro hz; by_cases hzU : z ∈ U
      · exact Or.inr ⟨hzU, hz⟩
      · exact Or.inl (hYo z hz hzU)
    · rintro (rfl | ⟨-, hz⟩)
      · exact hY0V
      · exact hz
  have hX0K : X0 ∉ Kc := fun h' => hX0V (mem_inter.1 h').2
  have hY0K : Y0 ∉ Kc := fun h' => hY0U (mem_inter.1 h').1
  have hKcU : (U.card : ℤ) = Kc.card + 1 := by rw [hUe, card_insert_of_notMem hX0K]; push_cast; ring
  have hUVe : U ∪ V = insert X0 (insert Y0 Kc) := by
    rw [hUe, hVe]; ext z; simp only [mem_union, mem_insert]; tauto
  have hX0Y0 : X0 ≠ Y0 := fun e => hX0V (e ▸ hY0V)
  have hUVc : ((U ∪ V).card : ℤ) = Kc.card + 2 := by
    rw [hUVe, card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨hX0Y0, hX0K⟩),
      card_insert_of_notMem hY0K]; push_cast; ring
  -- the classes of `W` outside `U ∪ V`
  set C := resid (A + B) K \ (U ∪ V) with hC
  have hCc : (U.card : ℤ) - 2 ≤ C.card := by
    have e1 := card_sdiff_add_card_inter (resid (A + B) K) (U ∪ V)
    have e2 := card_le_card (show resid (A + B) K ∩ (U ∪ V) ⊆ U ∪ V from inter_subset_right)
    have e3 : ((C.card : ℕ) : ℤ) + ((resid (A + B) K ∩ (U ∪ V)).card : ℕ) =
        (resid (A + B) K).card := by exact_mod_cast e1
    have e4 : (((resid (A + B) K ∩ (U ∪ V)).card : ℕ) : ℤ) ≤ (U ∪ V).card := by exact_mod_cast e2
    omega
  have hcs := h.cost_sum hIV C sdiff_subset
    (fun c hc h' => (mem_sdiff.1 hc).2 (mem_union.2 (Or.inl h')))
    (fun c hc h' => (mem_sdiff.1 hc).2 (mem_union.2 (Or.inr h')))
  have hA1 := h.sepA1 hX0V; have hB1 := h.sepB1 hY0U
  have dA := h.defP hX0U; have dB := h.defQ hY0V
  set hh := n / K with hhh
  set i := hh * (U.card : ℤ) - (resid A n).card with hi
  set j := hh * (V.card : ℤ) - (resid B n).card with hj
  set β := betaR (A + B) n (resid A n ∪ resid B n) with hβ
  have hi0 : 0 ≤ i := by omega
  have hj0 : 0 ≤ j := by omega
  have hCpos : 0 ≤ (C.card : ℤ) := by positivity
  rcases (show i = 0 ∨ i = 1 by omega) with hi' | hi'
  · -- `i = 0`: each outside class costs `h − 1`
    have hβ1 : β ≤ 1 := by omega
    have hpos : 0 ≤ 2 * hh - 2 - (i + j) := by omega
    have hm := mul_le_mul_of_nonneg_right hCc hpos
    by_cases h3 : 3 ≤ hh
    · nlinarith
    · have hh2' : hh = 2 := by omega
      have : (resid A n).card ≤ 2 * (U.card : ℤ) := by rw [← hh2']; exact hAU
      nlinarith
  · -- `i = 1`: `β = 0`, `h = 2`, `j = 1`, `k = 1`
    have hβz : β = 0 := by omega
    have hC1 : 1 ≤ (C.card : ℤ) := by omega
    have hcost : 2 * hh - 2 - (i + j) ≤ 0 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 2 * hh - 2 - (i + j) by omega) hCpos
      omega
    have hh2' : hh = 2 := by omega
    have hj1 : j = 1 := by omega
    have hk1 : ((resid A n ∪ resid B n).card : ℤ) - (resid A n).card = 1 := by omega
    have hu6 : 6 ≤ (U.card : ℤ) := by
      have : ((resid A n).card : ℤ) ≤ 2 * U.card := by rw [← hh2']; exact hAU
      omega
    -- the deficient classes are `X0`, `Y0`; the others are full
    have hfullP : ∀ X ∈ U, X ≠ X0 → 2 ≤ (((resid A n).filter (fun x => x % K = X)).card : ℤ) := by
      intro X hX hne
      have := h.defP2 hX hX0U hne; omega
    have hfullQ : ∀ Y ∈ V, Y ≠ Y0 → 2 ≤ (((resid B n).filter (fun x => x % K = Y)).card : ℤ) := by
      intro Y hY hne
      have := h.defQ2 hY hY0V hne; omega
    -- `Kc + Kc ⊆ U ∪ V`
    have hclose : ∀ X ∈ Kc, ∀ Y ∈ Kc, (X + Y) % K ∈ insert X0 (insert Y0 Kc) := by
      intro X hX Y hY
      rw [← hUVe]
      by_contra hc
      have hXU := (mem_inter.1 hX).1; have hYV := (mem_inter.1 hY).2
      have b1 := betaOne (A := A) (B := B) hn hK0 hKd (Int.emod_nonneg (X + Y) hK0.ne')
        (Int.emod_lt_of_pos _ hK0) (fun h' => hc (mem_union.2 (Or.inl h')))
        (fun h' => hc (mem_union.2 (Or.inr h')))
      have f1 := fibreT (n := n) hKd hXU hYV
      have := hfullP X hXU (fun e => hX0K (e ▸ hX))
      have := hfullQ Y hYV (fun e => hY0K (e ▸ hY))
      omega
    -- Kneser on `Kc + Kc` in `ℤ/K`, `K = 2u'`
    have hK2u : K = 2 * U.card := by
      have : (V.card : ℤ) = U.card := by exact_mod_cast huv'.symm
      omega
    have h0K : (0 : ℤ) ∈ Kc := mem_inter.2 ⟨h.h0U, h.h0V⟩
    have hKb : ∀ x ∈ Kc, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 (mem_inter.1 hx).1
    obtain ⟨hk, hk0, hkd, hkS, hcl, hkb⟩ := hK K Kc Kc hK0 ⟨0, h0K⟩ ⟨0, h0K⟩ hKb hKb
    set S := (Kc + Kc).image (· % K) with hS
    have hSsub : S ⊆ insert X0 (insert Y0 Kc) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
      exact hclose x hx y hy
    have hKS : Kc ⊆ S := by
      intro x hx
      exact mem_image.2 ⟨x + 0, add_mem_add hx h0K, by
        rw [add_zero, Int.emod_eq_of_lt (hKb x hx).1 (hKb x hx).2]⟩
    have hS1 := card_le_card hSsub
    rw [card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨hX0Y0, hX0K⟩),
      card_insert_of_notMem hY0K] at hS1
    have hS2 := card_le_card hKS
    have hS1' : (S.card : ℤ) ≤ Kc.card + 2 := by exact_mod_cast hS1
    have hS2' : (Kc.card : ℤ) ≤ S.card := by exact_mod_cast hS2
    have hk3 : 3 ≤ hk := by omega
    have hSu : (S.card : ℤ) = Kc.card + 1 := by
      rcases (show (S.card : ℤ) = Kc.card ∨ (S.card : ℤ) = Kc.card + 1 ∨
          (S.card : ℤ) = Kc.card + 2 by omega) with e | e | e
      · exfalso
        rw [e] at hkS
        have : hk ∣ K - 2 * Kc.card := dvd_sub hkd (dvd_mul_of_dvd_right hkS 2)
        have := Int.le_of_dvd (by omega) this; omega
      · exact e
      · exfalso
        rw [e] at hkS
        have : hk ∣ 2 * (Kc.card + 2) - K := dvd_sub (dvd_mul_of_dvd_right hkS 2) hkd
        have := Int.le_of_dvd (by omega) this; omega
    -- `S = U` or `S = V`
    have hg0 : 0 < K / hk := Int.ediv_pos_of_pos_of_dvd hK0 (by omega) hkd
    have hgK : K / hk < K := Int.ediv_lt_self_of_pos_of_ne_one hK0 (by omega) |>.trans_le le_rfl
    have hper : ∀ X ∈ U, (X + K / hk) % K ∈ U ∨ ∀ Y ∈ V, (Y + K / hk) % K ∈ V := by
      by_cases hX0S : X0 ∈ S
      · have hY0S : Y0 ∉ S := by
          intro hY0S
          have := card_le_card (show insert X0 (insert Y0 Kc) ⊆ S from
            insert_subset hX0S (insert_subset hY0S hKS))
          rw [card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨hX0Y0, hX0K⟩),
            card_insert_of_notMem hY0K] at this
          omega
        have hSU : S = U := by
          apply eq_of_subset_of_card_le
          · intro z hz
            have := hSsub hz
            rw [hUe]; simp only [mem_insert] at this ⊢
            rcases this with e | e | e
            · exact Or.inl e
            · exact absurd (e ▸ hz) hY0S
            · exact Or.inr e
          · rw [hUe, card_insert_of_notMem hX0K]; omega
        intro X hX; left; rw [← hSU] at hX ⊢; exact hcl X hX
      · have hSV : S = V := by
          apply eq_of_subset_of_card_le
          · intro z hz
            have := hSsub hz
            rw [hVe]; simp only [mem_insert] at this ⊢
            rcases this with e | e | e
            · exact absurd (e ▸ hz) hX0S
            · exact Or.inl e
            · exact Or.inr e
          · rw [hVe, card_insert_of_notMem hY0K]; omega
        intro X hX; right; intro Y hY; rw [← hSV] at hY ⊢; exact hcl Y hY
    -- either way `W` is periodic
    by_cases hstU : ∀ X ∈ U, (X + K / hk) % K ∈ U
    · obtain ⟨c, hc, hc'⟩ := h.hWaper (K / hk) hg0 hgK
      exact hc' (per_of_stable (A := A) (B := B) (n := K) (K := K / hk) hK0 hstU c hc)
    · push Not at hstU
      obtain ⟨X, hX, hX'⟩ := hstU
      have hstV := (hper X hX).resolve_left hX'
      obtain ⟨c, hc, hc'⟩ := h.hWaper (K / hk) hg0 hgK
      have := per_of_stable (A := B) (B := A) (n := K) (K := K / hk) hK0 hstV c
        (by rw [add_comm]; exact hc)
      rw [add_comm] at this
      exact hc' this

end EP

end BridgePlan.Finite
