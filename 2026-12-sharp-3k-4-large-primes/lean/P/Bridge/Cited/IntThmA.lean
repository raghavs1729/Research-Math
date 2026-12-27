import P.Bridge.Cited.IntLS

/-!
# Theorem A (i) of Bardaji–Grynkiewicz from Lev–Smeliansky, up to one narrow instance

`thmA_of_R : RHyp → BG.ThmAHyp`. The proof follows Lev–Smeliansky (Acta Arith. 70 (1995), Lemma 1
(`LS.ls1`) and Lemma 2 (`lemma2`)) and Stanchescu (Acta Arith. 75 (1996), the split of `A` at
`max B`, proof of his Theorem 4); unequal diameters need nothing else. With equal diameters the same
lemmas leave one configuration, `RHyp`: `|A| = |B| = k`, `A ≠ B`, both in `[0, ℓ]` containing `0` and
`ℓ`, `gcd A = gcd B = 1`, `ℓ ≥ 2k − 2`, `|A + B| = 3k − 3` is impossible. `RHyp` is an instance of
Theorem A (i) itself (hypothesis (i) holds with `δ(A, B) = δ(B, A) = 0`, and the conclusion
`ℓ ≤ k + r − 1 = 2k − 3` contradicts `ℓ ≥ 2k − 2`; see `rHyp_of_thmA`); it is the cited residue.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.BG

open BridgePlan.Finite BridgePlan.Cited

/-- **Lev–Smeliansky, Lemma 2** (in the form used). -/
theorem lemma2 {A B : Finset ℤ} {d : ℤ} (hA : A.Nonempty) (hdA : ∀ a ∈ A, d ∣ a) (h0B : (0 : ℤ) ∈ B)
    (hB1 : ∃ b ∈ B, ¬ d ∣ b) : 2 * (A.card : ℤ) + B.card - 2 ≤ (A + B).card := by
  set B0 := B.filter (fun b => d ∣ b); set B1 := B.filter (fun b => ¬ d ∣ b)
  have hB0 : B0.Nonempty := ⟨0, mem_filter.2 ⟨h0B, dvd_zero d⟩⟩
  obtain ⟨b1, hb1, hnb⟩ := hB1
  have hB1n : B1.Nonempty := ⟨b1, mem_filter.2 ⟨hb1, hnb⟩⟩
  have c0 := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hB0
  have c1 := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hB1n
  have hsplit : B0.card + B1.card = B.card := card_filter_add_card_filter_not _
  have hdisj : Disjoint (A + B0) (A + B1) := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
    obtain ⟨a', ha', b', hb', e⟩ := mem_add.1 hz'
    apply (mem_filter.1 hb').2
    have h1 := (mem_filter.1 hb).2
    have : b' = a + b - a' := by linarith
    rw [this]; exact dvd_sub (dvd_add (hdA a ha) h1) (hdA a' ha')
  have hsub : (A + B0) ∪ (A + B1) ⊆ A + B :=
    union_subset (add_subset_add_left (filter_subset _ _)) (add_subset_add_left (filter_subset _ _))
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at this
  have := hA.card_pos; have := hB0.card_pos; have := hB1n.card_pos
  omega

/-- Normalized data. -/
structure NB (A B : Finset ℤ) (M N : ℤ) : Prop where
  hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ M
  hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ N
  h0A : (0 : ℤ) ∈ A
  hMA : M ∈ A
  h0B : (0 : ℤ) ∈ B
  hNB : N ∈ B
  hNM : N ≤ M
  cop : ∀ d : ℤ, (∀ a ∈ A, d ∣ a) → (∀ b ∈ B, d ∣ b) → d ∣ 1

/-- The cited residue (an instance of Theorem A (i), equal diameters and sizes). -/
def RHyp : Prop :=
  ∀ (A B : Finset ℤ) (l : ℤ), (∀ a ∈ A, 0 ≤ a ∧ a ≤ l) → (∀ b ∈ B, 0 ≤ b ∧ b ≤ l) →
    (0 : ℤ) ∈ A → l ∈ A → (0 : ℤ) ∈ B → l ∈ B → A ≠ B → A.card = B.card → A.gcd id = 1 →
    B.gcd id = 1 → 2 * (A.card : ℤ) - 2 ≤ l → ((A + B).card : ℤ) = 3 * A.card - 3 → False

theorem gcd_or {A B : Finset ℤ} (cop : ∀ d : ℤ, (∀ a ∈ A, d ∣ a) → (∀ b ∈ B, d ∣ b) → d ∣ 1) :
    A.gcd id = 1 ∨ ∃ d : ℤ, (∀ a ∈ A, d ∣ a) ∧ ∃ b ∈ B, ¬ d ∣ b := by
  by_cases h : A.gcd id = 1
  · exact Or.inl h
  · right
    refine ⟨A.gcd id, fun a ha => Finset.gcd_dvd (f := id) ha, ?_⟩
    by_contra hc; push Not at hc
    have h1 := cop _ (fun a ha => Finset.gcd_dvd (f := id) ha) hc
    have h0 : 0 ≤ A.gcd id := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
    exact h (Int.eq_one_of_dvd_one h0 h1)

theorem cd {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    (A.card : ℤ) + B.card - 1 ≤ (A + B).card := by
  have := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hB
  have := hA.card_pos; omega

theorem dl_self (A : Finset ℤ) : dl A A = 1 := by
  unfold dl; rw [if_pos]; exact ⟨0, by simp⟩

namespace NB

variable {A B : Finset ℤ} {M N : ℤ} (h : NB A B M N)
include h

theorem symm (hMN : N = M) : NB B A N M := by
  subst hMN
  exact ⟨h.hB, h.hA, h.h0B, h.hNB, h.h0A, h.hMA, le_rfl, fun d h1 h2 => h.cop d h2 h1⟩

/-- Equal diameters, `|B| ≤ |A|`. -/
theorem eqcase (hR : RHyp) (hMN : N = M) (hvu : B.card ≤ A.card)
    (hi : ((A + B).card : ℤ) ≤ A.card + B.card - 3 + min ((B.card : ℤ) - dl A B) (A.card - dl B A)) :
    M ≤ (A + B).card - A.card := by
  subst hMN
  have hAn : A.Nonempty := ⟨0, h.h0A⟩
  have hBn : B.Nonempty := ⟨0, h.h0B⟩
  have hcd := cd hAn hBn
  have m1 := min_le_left ((B.card : ℤ) - dl A B) (A.card - dl B A)
  have m2 := min_le_right ((B.card : ℤ) - dl A B) (A.card - dl B A)
  have d1 := dl_nonneg A B; have d2 := dl_nonneg B A
  rcases gcd_or (fun d h1 h2 => h.cop d h2 h1) with hgB | ⟨d, hdB, a, ha, hna⟩
  · rcases (h.hB N h.hNB).1.lt_or_eq with hpos | h0
    swap
    · -- `N = 0`
      rw [← h0]; omega
    · have l1 := LS.ls1 (A := B) (B := A) (q := N) (by have := h.hB 0 h.h0B; omega) h.hB h.hA h.h0B
        h.hNB h.h0A hgB 1 (by rw [if_pos h.hMA])
      rw [add_comm B A] at l1
      by_cases hc : N ≤ B.card + A.card - 2 - 1
      · rw [min_eq_left hc] at l1; omega
      · rw [min_eq_right (by omega)] at l1
        have huv : A.card = B.card := by omega
        have hd0 : dl A B = 0 := by omega
        have hne : A ≠ B := by rintro rfl; rw [dl_self] at hd0; omega
        rcases gcd_or h.cop with hgA | ⟨d', hdA, b, hb, hnb⟩
        · exact (hR A B N h.hA h.hB h.h0A h.hMA h.h0B h.hNB hne huv hgA hgB (by omega)
            (by omega)).elim
        · have := lemma2 hAn hdA h.h0B ⟨b, hb, hnb⟩; omega
  · have := lemma2 hBn hdB h.h0A ⟨a, ha, hna⟩
    rw [add_comm B A] at this; omega

/-- **Theorem A (i)**, normalized. -/
theorem core (hR : RHyp)
    (hi : ((A + B).card : ℤ) ≤ A.card + B.card - 3 + min ((B.card : ℤ) - dl A B) (A.card - dl B A)) :
    M ≤ A.card + (((A + B).card : ℤ) - A.card - B.card + 1) - 1 ∧
      N ≤ min (A.card : ℤ) B.card + (((A + B).card : ℤ) - A.card - B.card + 1) - 1 := by
  have hAn : A.Nonempty := ⟨0, h.h0A⟩
  have hBn : B.Nonempty := ⟨0, h.h0B⟩
  have hcd := cd hAn hBn
  have m1 := min_le_left ((B.card : ℤ) - dl A B) (A.card - dl B A)
  have m2 := min_le_right ((B.card : ℤ) - dl A B) (A.card - dl B A)
  have d1 := dl_nonneg A B; have d2 := dl_nonneg B A
  rcases h.hNM.lt_or_eq with hlt | heq
  · -- unequal diameters
    have hN0 := (h.hB N h.hNB).1
    have g1 : M ≤ (A + B).card - B.card := by
      rcases gcd_or h.cop with hgA | ⟨d, hdA, b, hb, hnb⟩
      · have l1 := LS.ls1 (q := M) (by omega) h.hA (fun b hb => ⟨(h.hB b hb).1,
          by have := (h.hB b hb).2; omega⟩) h.h0A h.hMA h.h0B hgA 0
          (by rw [if_neg]; intro hm; have := (h.hB M hm).2; omega)
        by_cases hc : M ≤ A.card + B.card - 2 - 0
        · rw [min_eq_left hc] at l1; omega
        · rw [min_eq_right (by omega)] at l1; omega
      · have := lemma2 hAn hdA h.h0B ⟨b, hb, hnb⟩; omega
    refine ⟨by omega, ?_⟩
    rcases le_total A.card B.card with huv | hvu
    · rw [min_eq_left (by exact_mod_cast huv)]; omega
    · rw [min_eq_right (by exact_mod_cast hvu)]
      rcases gcd_or (fun d h1 h2 => h.cop d h2 h1) with hgB | ⟨d, hdB, a, ha, hna⟩
      · rcases hN0.lt_or_eq with hNpos | hN00
        · -- split `A` at `N` (Stanchescu)
          set A1 := A.filter (· < N); set A2 := A.filter (fun a => ¬ a < N)
          have hA1b : ∀ a ∈ A1, 0 ≤ a ∧ a ≤ N := fun a ha => by
            obtain ⟨ha, hlt'⟩ := mem_filter.1 ha; exact ⟨(h.hA a ha).1, by omega⟩
          have h0A1 : (0 : ℤ) ∈ A1 := mem_filter.2 ⟨h.h0A, hNpos⟩
          have l1 := LS.ls1 (A := B) (B := A1) (q := N) hNpos h.hB hA1b h.h0B h.hNB h0A1 hgB 0
            (by rw [if_neg]; intro hm; exact lt_irrefl _ (mem_filter.1 hm).2)
          have hsplit : A1.card + A2.card = A.card := card_filter_add_card_filter_not _
          have hdisj : Disjoint (B + A1) (A2.image (· + N)) := by
            rw [disjoint_left]; intro z hz hz'
            obtain ⟨b, hb, a, ha, rfl⟩ := mem_add.1 hz
            obtain ⟨a', ha', e⟩ := mem_image.1 hz'
            have := (h.hB b hb).2; have := (mem_filter.1 ha).2; have := (mem_filter.1 ha').2
            omega
          have hsub : (B + A1) ∪ A2.image (· + N) ⊆ A + B := by
            apply union_subset
            · rw [add_comm]; exact add_subset_add_right (filter_subset _ _)
            · intro z hz; obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
              exact add_mem_add (mem_filter.1 ha).1 h.hNB
          have hcU := card_le_card hsub
          rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective N)] at hcU
          -- `|A1| ≥ N − h_A`
          have hA1b' : ∀ a ∈ A1, 0 ≤ a ∧ a ≤ N - 1 := fun a ha => by
            obtain ⟨ha, hlt'⟩ := mem_filter.1 ha; exact ⟨(h.hA a ha).1, by omega⟩
          have e1 := card_add_hc hA1b' (by omega)
          have e2 : BG.hc A1 0 (N - 1) = BG.hc A 0 (N - 1) := by
            unfold BG.hc; congr 1; ext x
            simp only [mem_filter, mem_Icc, A1]
            constructor
            · rintro ⟨hx, hn⟩; exact ⟨hx, fun ha => hn ⟨ha, by omega⟩⟩
            · rintro ⟨hx, hn⟩; exact ⟨hx, fun ha => hn ha.1⟩
          have e3 := hc_mono A (a := 0) (b := N - 1) (a' := 0) (b' := M) le_rfl (by omega)
          have e4 := card_add_hc h.hA (by omega)
          rw [e2] at e1
          by_cases hc' : N ≤ B.card + A1.card - 2 - 0
          · rw [min_eq_left hc'] at l1; omega
          · rw [min_eq_right (by omega)] at l1; omega
        · subst hN00
          omega
      · have := lemma2 hBn hdB h.h0A ⟨a, ha, hna⟩
        rw [add_comm B A] at this; omega
  · -- equal diameters
    rcases le_total B.card A.card with hvu | huv
    · have := h.eqcase hR heq hvu hi
      refine ⟨by omega, ?_⟩
      rw [min_eq_right (by exact_mod_cast hvu)]; omega
    · have := (h.symm heq).eqcase hR heq.symm huv (by
        rw [add_comm B A, min_comm]; linarith)
      rw [add_comm B A] at this
      refine ⟨by omega, ?_⟩
      rw [min_eq_left (by exact_mod_cast huv)]; omega

end NB

/-- **Theorem A (i) of Bardaji–Grynkiewicz from the residue `RHyp`.** -/
theorem thmA_of_R (hR : RHyp) : ThmAHyp := by
  intro A B hA hB hg hd hi
  set m := A.min' hA; set n := B.min' hB
  set M := A.max' hA - m; set N := B.max' hB - n
  set A' := A.image (· - m); set B' := B.image (· - n)
  have cA : A'.card = A.card := card_image_of_injective _ (fun a b e => by simpa using e)
  have cB : B'.card = B.card := card_image_of_injective _ (fun a b e => by simpa using e)
  have eA : A = A'.image (fun y => m + 1 * y) := by
    rw [image_image]; conv_lhs => rw [← image_id (s := A)]
    refine image_congr fun x _ => ?_; simp
  have eB : B = B'.image (fun y => n + 1 * y) := by
    rw [image_image]; conv_lhs => rw [← image_id (s := B)]
    refine image_congr fun x _ => ?_; simp
  have hsum : A + B = (A' + B').image (· + (m + n)) := by
    ext z; simp only [mem_add, mem_image, A', B']
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(a - m) + (b - n), ⟨a - m, ⟨a, ha, rfl⟩, b - n, ⟨b, hb, rfl⟩, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by ring⟩
  have cS : (A' + B').card = (A + B).card := by
    rw [hsum, card_image_of_injective _ (fun a b e => by simpa using e)]
  have d1 : dl A' B' ≤ dl A B := by rw [eA, eB]; exact dl_aff one_pos
  have d2 : dl B' A' ≤ dl B A := by rw [eA, eB]; exact dl_aff one_pos
  have hNB : NB A' B' M N := by
    refine ⟨fun a ha => ?_, fun b hb => ?_, mem_image.2 ⟨m, A.min'_mem hA, by ring⟩,
      mem_image.2 ⟨A.max' hA, A.max'_mem hA, rfl⟩, mem_image.2 ⟨n, B.min'_mem hB, by ring⟩,
      mem_image.2 ⟨B.max' hB, B.max'_mem hB, rfl⟩, hd, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      exact ⟨by have := A.min'_le x hx; omega, by have := A.le_max' x hx; omega⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      exact ⟨by have := B.min'_le x hx; omega, by have := B.le_max' x hx; omega⟩
    · intro d h1 h2
      rw [← hg, sumdiff]
      apply Finset.dvd_gcd
      intro z hz
      obtain ⟨_, hx, _, hy, rfl⟩ := mem_add.1 hz
      obtain ⟨a1, ha1, a2, ha2, rfl⟩ := mem_sub.1 hx
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := mem_sub.1 hy
      have := dvd_sub (h1 _ (mem_image_of_mem (· - m) ha1)) (h1 _ (mem_image_of_mem (· - m) ha2))
      have := dvd_sub (h2 _ (mem_image_of_mem (· - n) hb1)) (h2 _ (mem_image_of_mem (· - n) hb2))
      simp only [id]
      have e : a1 - a2 + (b1 - b2) = (a1 - m - (a2 - m)) + (b1 - n - (b2 - n)) := by ring
      rw [e]; exact dvd_add (by assumption) (by assumption)
  have hi' : ((A' + B').card : ℤ) ≤ A'.card + B'.card - 3 +
      min ((B'.card : ℤ) - dl A' B') (A'.card - dl B' A') := by
    rw [cA, cB, cS]
    have := min_le_min (show (B.card : ℤ) - dl A B ≤ B.card - dl A' B' by linarith)
      (show (A.card : ℤ) - dl B A ≤ A.card - dl B' A' by linarith)
    linarith
  have := hNB.core hR hi'
  rw [cA, cB, cS] at this
  exact this

/-- `RHyp` is an instance of Theorem A (i). -/
theorem rHyp_of_thmA (hT : ThmAHyp) : RHyp := by
  intro A B l hA hB h0A hlA h0B hlB hne hc hgA hgB hl hs
  have hAn : A.Nonempty := ⟨0, h0A⟩
  have hBn : B.Nonempty := ⟨0, h0B⟩
  have mA : A.min' hAn = 0 := le_antisymm (A.min'_le _ h0A) (A.le_min' _ _ fun a ha => (hA a ha).1)
  have MA : A.max' hAn = l := le_antisymm (A.max'_le _ _ fun a ha => (hA a ha).2) (A.le_max' _ hlA)
  have mB : B.min' hBn = 0 := le_antisymm (B.min'_le _ h0B) (B.le_min' _ _ fun a ha => (hB a ha).1)
  have MB : B.max' hBn = l := le_antisymm (B.max'_le _ _ fun a ha => (hB a ha).2) (B.le_max' _ hlB)
  have hdl : ∀ {X Y : Finset ℤ}, (∀ x ∈ X, 0 ≤ x ∧ x ≤ l) → (∀ y ∈ Y, 0 ≤ y ∧ y ≤ l) →
      (0 : ℤ) ∈ X → l ∈ X → X.card = Y.card → X ≠ Y → dl X Y = 0 := by
    intro X Y hX hY h0X hlX hcXY hXY
    unfold dl; rw [if_neg]
    rintro ⟨x, hx⟩
    have h1 := hY _ (hx (mem_image.2 ⟨0, h0X, rfl⟩))
    have h2 := hY _ (hx (mem_image.2 ⟨l, hlX, rfl⟩))
    have hx0 : x = 0 := by simp only [zero_add] at h1; omega
    subst hx0
    apply hXY
    refine eq_of_subset_of_card_le (fun z hz => by simpa using hx (mem_image.2 ⟨z, hz, rfl⟩)) ?_
    omega
  have hg : ((A + B) - (A + B)).gcd id = 1 := by
    rw [sumdiff]
    have h1 : ((A - A) + (B - B)).gcd id ∣ A.gcd id := by
      apply Finset.dvd_gcd; intro a ha
      exact Finset.gcd_dvd (f := id) (mem_add.2 ⟨a - 0, mem_sub.2 ⟨a, ha, 0, h0A, rfl⟩, 0,
        mem_sub.2 ⟨0, h0B, 0, h0B, by ring⟩, by simp⟩)
    rw [hgA] at h1
    exact Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) h1
  have := hT A B hAn hBn hg (by rw [MA, mA, MB, mB]) (by
    rw [hdl hA hB h0A hlA hc hne, hdl hB hA h0B hlB hc.symm (Ne.symm hne), hc]; push_cast
    rw [hc] at hs; push_cast at hs; rw [min_self]; omega)
  rw [MA, mA] at this
  rw [hc] at this hs hl
  push_cast at this hs hl
  omega

end BridgePlan.Cited.BG

#print axioms BridgePlan.Cited.BG.thmA_of_R
#print axioms BridgePlan.Cited.BG.rHyp_of_thmA
