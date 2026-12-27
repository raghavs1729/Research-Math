import P.Bridge.Finite.QW4

/-!
(Copy of `LPQ5` in namespace `W2`: Prop Q with the size condition `κ ≤ u, v` relaxed to `κ ≤ u, v` or `κ + 1 ≤ v` or `κ + 1 ≤ u`, for w9 `lem:w9-eqsize`.)

# Prop Q: the periodic sum, fibres and the nested case (w4b l.712–722)

`QPer.fibre_T`: two fibres add to at least `|P_X| + |Q_Y| − 1` points of `T` in their class;
`QPer.beta_one`: a class avoiding `Λ` contributes `|T_c| − h` to `β`. Nested images `V ⊆ U` with
`u', v' ≥ 3` (`QPer.nested`): the `v' − 1` classes of `W` outside `U` force `i + j = h − 1`, `δ = β = 0`,
and every representation of such a class carries all missing points; if `i > 0` the deficient class
`α` gives `(U ∖ α) + V ⊆ U` (quotient lemma (1)); if `i = 0` a nonzero non-deficient `Y ∈ V` would
stabilize `W`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite.W2

set_option linter.unusedSectionVars false

/-- Two distinct classes: their missing points add up to at most all the missing points. -/
theorem def_le2 {Xs : Finset ℤ} {n K c c' : ℤ} (hK : 0 < K) (hKd : K ∣ n) (hn : 0 < n)
    (hXb : ∀ x ∈ Xs, 0 ≤ x ∧ x < n) (hc : c ∈ resid Xs K) (hc' : c' ∈ resid Xs K) (hne : c ≠ c') :
    (n / K - (Xs.filter (fun x => x % K = c)).card) +
      (n / K - (Xs.filter (fun x => x % K = c')).card) ≤
      (n / K) * (resid Xs K).card - Xs.card := by
  have hsum : Xs.card = ∑ d ∈ resid Xs K, (Xs.filter (fun x => x % K = d)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_resid.2 ⟨x, hx, rfl⟩)
  have hX : (Xs.card : ℤ) = ∑ d ∈ resid Xs K, ((Xs.filter (fun x => x % K = d)).card : ℤ) := by
    exact_mod_cast hsum
  have hc'e : c' ∈ (resid Xs K).erase c := mem_erase.2 ⟨hne.symm, hc'⟩
  rw [← sum_erase_add _ _ hc, ← sum_erase_add _ _ hc'e] at hX
  have hrest : ∑ d ∈ ((resid Xs K).erase c).erase c', ((Xs.filter (fun x => x % K = d)).card : ℤ) ≤
      (((resid Xs K).erase c).erase c').card * (n / K) := by
    have := sum_le_sum (s := ((resid Xs K).erase c).erase c')
      (f := fun d => ((Xs.filter (fun x => x % K = d)).card : ℤ)) (g := fun _ => n / K)
      (fun d hd => by
        have := resid_bd hK (mem_of_mem_erase (mem_of_mem_erase hd))
        exact class_le hK hKd hn hXb this.1 this.2)
    rwa [sum_const, nsmul_eq_mul] at this
  rw [card_erase_of_mem hc'e, card_erase_of_mem hc] at hrest
  have h1 : 2 ≤ (resid Xs K).card := by
    have := card_le_card (show ({c, c'} : Finset ℤ) ⊆ resid Xs K by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hc
      · exact hc')
    rwa [card_pair hne] at this
  have hcast : (((resid Xs K).card - 1 - 1 : ℕ) : ℤ) = ((resid Xs K).card : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hrest
  nlinarith

namespace QPer

variable {n κ K : ℤ} {A B : Finset ℤ} (h : QPer n A B κ K)
include h

theorem residAK : resid (resid A n) K = resid A K := resid_resid A h.hKd

theorem residBK : resid (resid B n) K = resid B K := resid_resid B h.hKd

/-- Two fibres. -/
theorem fibre_T {X Y : ℤ} (hX : X ∈ resid A K) (hY : Y ∈ resid B K) :
    (((resid A n).filter (fun x => x % K = X)).card : ℤ) +
      ((resid B n).filter (fun y => y % K = Y)).card - 1 ≤
      (((A + B).filter (fun t => t % K = (X + Y) % K)).card : ℤ) := by
  have hKd := h.hKd
  have hmodK : ∀ t, t % n % K = t % K := fun t => Int.emod_emod_of_dvd t hKd
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
  have hne1 : (A.filter (fun x' => x' % K = x % K)).Nonempty := ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  have hne2 : (B.filter (fun y' => y' % K = y % K)).Nonempty := ⟨y, mem_filter.2 ⟨hy, rfl⟩⟩
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
  have hsub : A.filter (fun x' => x' % K = x % K) + B.filter (fun y' => y' % K = y % K) ⊆
      (A + B).filter (fun t => t % K = (x % K + y % K) % K) := by
    intro z hz
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 hz
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx'
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy'
    exact mem_filter.2 ⟨add_mem_add hx1 hy1, by rw [Int.add_emod, hx2, hy2]⟩
  have hPA : (resid A n).filter (fun z => z % K = x % K) ⊆
      (A.filter (fun x' => x' % K = x % K)).image (· % n) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨a', ha', rfl⟩ := mem_resid.1 hz1
    exact mem_image.2 ⟨a', mem_filter.2 ⟨ha', by rwa [hmodK] at hz2⟩, rfl⟩
  have hQB : (resid B n).filter (fun z => z % K = y % K) ⊆
      (B.filter (fun y' => y' % K = y % K)).image (· % n) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨b', hb', rfl⟩ := mem_resid.1 hz1
    exact mem_image.2 ⟨b', mem_filter.2 ⟨hb', by rwa [hmodK] at hz2⟩, rfl⟩
  have e1 := (card_le_card hPA).trans card_image_le
  have e2 := (card_le_card hQB).trans card_image_le
  have e3 := card_le_card hsub
  omega

/-- A class avoiding `Λ`. -/
theorem beta_one {c : ℤ} (hc0 : 0 ≤ c) (hc1 : c < K) (hcU : c ∉ resid A K) (hcV : c ∉ resid B K) :
    (((A + B).filter (fun t => t % K = c)).card : ℤ) - n / K ≤
      betaR (A + B) n (resid A n ∪ resid B n) := by
  have hb := beta_ge (A + B) (resid A n ∪ resid B n) {c} h.qd.npos h.Kpos h.hKd
    (fun c' hc' => by rw [mem_singleton.1 hc']; exact ⟨hc0, hc1⟩)
    (fun c' hc' s hs e => by
      rw [mem_singleton.1 hc'] at e
      rcases mem_union.1 hs with hs | hs
      · apply hcU; rw [← e, ← h.residAK]; exact mem_resid.2 ⟨s, hs, rfl⟩
      · apply hcV; rw [← e, ← h.residBK]; exact mem_resid.2 ⟨s, hs, rfl⟩)
  rwa [sum_singleton] at hb

theorem mem_W {c : ℤ} (hc : c ∈ resid (A + B) K) :
    ∃ X ∈ resid A K, ∃ Y ∈ resid B K, (X + Y) % K = c := by
  rw [h.W_eq] at hc
  obtain ⟨t, ht, rfl⟩ := mem_resid.1 hc
  obtain ⟨X, hX, Y, hY, rfl⟩ := mem_add.1 ht
  exact ⟨X, hX, Y, hY, rfl⟩

theorem W_mem {X Y : ℤ} (hX : X ∈ resid A K) (hY : Y ∈ resid B K) : (X + Y) % K ∈ resid (A + B) K := by
  rw [h.W_eq]; exact mem_resid.2 ⟨X + Y, add_mem_add hX hY, rfl⟩

/-- A deficient class exists when points are missing. -/
theorem exists_def {Xs : Finset ℤ} (hXb : ∀ x ∈ Xs, 0 ≤ x ∧ x < n)
    (hi : 0 < (n / K) * (resid Xs K).card - Xs.card) :
    ∃ c ∈ resid Xs K, 0 < n / K - (Xs.filter (fun x => x % K = c)).card := by
  by_contra hno
  push Not at hno
  have hsum : Xs.card = ∑ d ∈ resid Xs K, (Xs.filter (fun x => x % K = d)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_resid.2 ⟨x, hx, rfl⟩)
  have hX : (Xs.card : ℤ) = ∑ d ∈ resid Xs K, ((Xs.filter (fun x => x % K = d)).card : ℤ) := by
    exact_mod_cast hsum
  have := sum_le_sum (s := resid Xs K) (f := fun _ => n / K)
    (g := fun d => ((Xs.filter (fun x => x % K = d)).card : ℤ)) (fun d hd => by
      have := hno d hd; omega)
  rw [sum_const, nsmul_eq_mul] at this
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Nested images.** -/
theorem nested (hK : KneserRes) (hQL : QuotLemmaHyp) (hVU : resid B K ⊆ resid A K)
    (hu3 : 3 ≤ (resid A K).card) (hv3 : 3 ≤ (resid B K).card) :
    ∃ k' : ℕ, (k' : ℤ) ∣ n ∧ HasHeightMod A B k' := by
  have hn := h.qd.npos; have hK0 := h.Kpos; have hKd := h.hKd; have hh2 := h.h2
  obtain ⟨hW, hbud⟩ := h.sizes hK
  rw [mul_add] at hbud
  have hPb : ∀ x ∈ resid A n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hn hx
  have hQb : ∀ x ∈ resid B n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hn hx
  have hdefA : ∀ X ∈ resid A K, n / K - ((resid A n).filter (fun x => x % K = X)).card ≤
      (n / K) * (resid A K).card - (resid A n).card := by
    intro X hX
    have := def_le (Xs := resid A n) hK0 hKd hn hPb (c := X) (by rw [h.residAK]; exact hX)
    rwa [h.residAK] at this
  have hdefB : ∀ Y ∈ resid B K, n / K - ((resid B n).filter (fun x => x % K = Y)).card ≤
      (n / K) * (resid B K).card - (resid B n).card := by
    intro Y hY
    have := def_le (Xs := resid B n) hK0 hKd hn hQb (c := Y) (by rw [h.residBK]; exact hY)
    rwa [h.residBK] at this
  have hδ : 0 ≤ ((resid A n ∪ resid B n).card : ℤ) - κ - 1 := by have := h.qd.ha; omega
  have hβ0 := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  have h0U : (0 : ℤ) ∈ resid A K := by
    rw [← h.residAK]; exact mem_resid.2 ⟨0, h.qd.h0P, by simp⟩
  have h0V : (0 : ℤ) ∈ resid B K := by
    rw [← h.residBK]; exact mem_resid.2 ⟨0, h.qd.h0Q, by simp⟩
  have hUW : resid A K ⊆ resid (A + B) K := fun X hX => by
    have := h.W_mem hX h0V
    rwa [add_zero, Int.emod_eq_of_lt (resid_bd hK0 hX).1 (resid_bd hK0 hX).2] at this
  -- the classes outside `U`
  set C := resid (A + B) K \ resid A K
  have hCc : (C.card : ℤ) = (resid B K).card - 1 := by
    have := card_sdiff_add_card_eq_card hUW
    have : ((C.card + (resid A K).card : ℕ) : ℤ) = (resid (A + B) K).card := by exact_mod_cast this
    push_cast at this; omega
  have hCterm : ∀ c ∈ C, n / K - 1 - ((n / K) * (resid A K).card - (resid A n).card) -
      ((n / K) * (resid B K).card - (resid B n).card) ≤
      (((A + B).filter (fun t => t % K = c)).card : ℤ) - n / K := by
    intro c hc
    obtain ⟨hcW, hcU⟩ := mem_sdiff.1 hc
    obtain ⟨X, hX, Y, hY, rfl⟩ := h.mem_W hcW
    have := h.fibre_T hX hY
    have := hdefA X hX; have := hdefB Y hY
    omega
  have hbC := beta_ge (A + B) (resid A n ∪ resid B n) C hn hK0 hKd
    (fun c hc => resid_bd hK0 (mem_sdiff.1 hc).1)
    (fun c hc s hs e => by
      apply (mem_sdiff.1 hc).2
      rcases mem_union.1 hs with hs | hs
      · rw [← e, ← h.residAK]; exact mem_resid.2 ⟨s, hs, rfl⟩
      · apply hVU; rw [← e, ← h.residBK]; exact mem_resid.2 ⟨s, hs, rfl⟩)
  have hsumC := sum_le_sum hCterm
  rw [sum_const, nsmul_eq_mul] at hsumC
  set x := n / K - 1 - ((n / K) * (resid A K).card - (resid A n).card) -
      ((n / K) * (resid B K).card - (resid B n).card) with hxdef
  have hx0 : 0 ≤ x := by omega
  have hx : x = 0 := by
    have : (C.card : ℤ) * x ≤ x := by
      have := hsumC.trans hbC; nlinarith
    rw [hCc] at this
    nlinarith
  have hβ : betaR (A + B) n (resid A n ∪ resid B n) = 0 := by omega
  -- every representation of a class outside `U` carries all missing points
  have hstar : ∀ X ∈ resid A K, ∀ Y ∈ resid B K, (X + Y) % K ∉ resid A K →
      n / K - ((resid A n).filter (fun x => x % K = X)).card =
        (n / K) * (resid A K).card - (resid A n).card ∧
      n / K - ((resid B n).filter (fun x => x % K = Y)).card =
        (n / K) * (resid B K).card - (resid B n).card := by
    intro X hX Y hY hXY
    have h1 := h.beta_one (Int.emod_nonneg _ hK0.ne') (Int.emod_lt_of_pos _ hK0) hXY
      (fun h' => hXY (hVU h'))
    have h2 := h.fibre_T hX hY
    have := hdefA X hX; have := hdefB Y hY
    omega
  have hcrit : ((resid (resid A K + resid B K) K).card : ℤ) + 1 =
      (resid A K).card + (resid B K).card := by rw [← h.W_eq]; omega
  by_cases hi : 0 < (n / K) * (resid A K).card - (resid A n).card
  · obtain ⟨α, hα, hαd⟩ := h.exists_def (Xs := resid A n) hPb (by rw [h.residAK]; exact hi)
    rw [h.residAK] at hα
    have hR := hQL K (resid A K) (resid B K) hK0 (fun x hx => resid_bd hK0 hx)
      (fun x hx => resid_bd hK0 hx) (by omega) (card_pos.2 ⟨0, h0V⟩) h0V hcrit
      (Or.inr (Or.inl ⟨α, hα, fun X hX hXa Y hY => by
        by_contra hXY
        have := (hstar X hX Y hY hXY).1
        have h2 := def_le2 (Xs := resid A n) hK0 hKd hn hPb (c := X) (c' := α)
          (by rw [h.residAK]; exact hX) (by rw [h.residAK]; exact hα) hXa
        rw [h.residAK] at h2
        omega⟩))
    exact res_goal hK0 hKd hR
  · exfalso
    have hj : 0 < (n / K) * (resid B K).card - (resid B n).card := by
      have : 0 ≤ (n / K) * (resid A K).card - (resid A n).card := by
        have := hdefA 0 h0U
        have := class_le (Xs := resid A n) hK0 hKd hn hPb (c := 0) le_rfl hK0
        omega
      omega
    obtain ⟨β0, hβ0, hβd⟩ := h.exists_def (Xs := resid B n) hQb (by rw [h.residBK]; exact hj)
    rw [h.residBK] at hβ0
    have hstab : ∀ Y ∈ resid B K, Y ≠ β0 → ∀ X ∈ resid A K, (X + Y) % K ∈ resid A K := by
      intro Y hY hYb X hX
      by_contra hXY
      have := (hstar X hX Y hY hXY).2
      have h2 := def_le2 (Xs := resid B n) hK0 hKd hn hQb (c := Y) (c' := β0)
        (by rw [h.residBK]; exact hY) (by rw [h.residBK]; exact hβ0) hYb
      rw [h.residBK] at h2
      omega
    have hY1ex : ∃ Y1 ∈ resid B K, Y1 ≠ β0 ∧ Y1 ≠ 0 := by
      by_contra hno; push Not at hno
      have hsub : resid B K ⊆ {β0, 0} := fun y hy => by
        by_cases e : y = β0
        · simp [e]
        · simp [hno y hy e]
      have := card_le_card hsub
      have := card_le_two (a := β0) (b := (0 : ℤ))
      omega
    obtain ⟨Y1, hY1, hY1b, hY10⟩ := hY1ex
    have hY1b' := resid_bd hK0 hY1
    obtain ⟨c, hc, hc'⟩ := h.hWaper Y1 (by omega) hY1b'.2
    obtain ⟨X, hX, Y, hY, rfl⟩ := h.mem_W hc
    apply hc'
    have := h.W_mem (hstab Y1 hY1 hY1b X hX) hY
    have e1 : (X + Y1) % K + Y ≡ X + Y1 + Y [ZMOD K] := (Int.mod_modEq _ K).add_right Y
    have e2 : (X + Y) % K + Y1 ≡ X + Y + Y1 [ZMOD K] := (Int.mod_modEq _ K).add_right Y1
    rw [show X + Y1 + Y = X + Y + Y1 by ring] at e1
    have e3 : ((X + Y1) % K + Y) % K = ((X + Y) % K + Y1) % K := e1.trans e2.symm
    rwa [e3] at this

end QPer

end BridgePlan.Finite.W2
