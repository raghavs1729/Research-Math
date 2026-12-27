import P.Bridge.Limit.Gain

/-!
# Block `Limit`: exchange, saturation and first exits at a fixed prime (3.7; FIRSTEXIT (1)–(2))

* `Exch X Y Z`: shrinking `X` to a nonempty `S` and enlarging `Y` to `U` with `S, U, Z` still avoiding
  zero gains at most twice the loss. `exch_of_extremal` proves it for the sides of an extremal failure
  from `Prop211` (lowdensity `Extremal.exchange` and `Extremal.saturated`, proofs copied, prefix `lim_`).
* `spill E P z` = points outside `E` reached from `E` by one of the shifts `z i`, `i ∈ P`.
  `spill_compl_le`: `|spill (Yᶜ) P z| ≤ 2 |spill X P (−z)|` if the right side is `< 2|X|` (first exits);
  `spill_le`: `|spill Y P z| ≤ 2 |spill (Xᶜ) P (−z)|` under the same proviso.
-/

open Finset
open scoped Pointwise

namespace BridgePlan

open LowDensity

section Finite

variable {p : ℕ} [Fact p.Prime]

/-! ### Copies from lowdensity (`Trio.lean`, `Extremal.lean`, `Density.lean`) -/

theorem lim_card_eq_of_translate {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : X.card = Y.card := by
  obtain ⟨t, rfl⟩ := h
  exact Finset.card_image_of_injective _ (add_left_injective t)

omit [Fact p.Prime] in
theorem lim_delta_le_one (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z ≤ 1 := by
  unfold delta; split_ifs <;> norm_num

omit [Fact p.Prime] in
theorem lim_delta_cases (r : ℤ) (X Y Z : Finset (ZMod p)) :
    delta r X Y Z = 0 ∨
    ((0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
      (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)) := by
  unfold delta; split_ifs with h
  · exact Or.inr h
  · exact Or.inl rfl

theorem lim_translate_symm {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : IsTranslate Y X := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨-t, by ext x; simp⟩

theorem lim_delta_swap (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z = delta r X Z Y := by
  have key : ((0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
      (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)) ↔
      ((0 ≤ r ∧ (IsTranslate X Z ∨ IsTranslate X Y)) ∨
      (2 ≤ r ∧ IsTranslate Z Y ∧ (Z.card : ℤ) = r + 4 ∧ (Y.card : ℤ) = r + 4)) := by
    constructor
    · rintro (⟨h, h1⟩ | ⟨h, t, a, b⟩)
      · exact Or.inl ⟨h, h1.symm⟩
      · exact Or.inr ⟨h, lim_translate_symm t, b, a⟩
    · rintro (⟨h, h1⟩ | ⟨h, t, a, b⟩)
      · exact Or.inl ⟨h, h1.symm⟩
      · exact Or.inr ⟨h, lim_translate_symm t, b, a⟩
  unfold delta
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl

theorem lim_adm_rotate {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B C A := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h
  have hr : trioR B C A = trioR A B C := by unfold trioR; ring
  refine ⟨hB, hC, hA, ?_, ?_, ?_, ?_⟩
  · intro b hb c hc a ha h0
    exact hav a ha b hb c hc (by linear_combination h0)
  · rw [hr, lim_delta_swap]; exact cB
  · rw [hr, lim_delta_swap]; exact cC
  · rw [hr]; exact cA

theorem lim_adm_swap {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B A C := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h
  have hr : trioR B A C = trioR A B C := by unfold trioR; ring
  refine ⟨hB, hA, hC, ?_, ?_, ?_, ?_⟩
  · intro b hb a ha c hc h0
    exact hav a ha b hb c hc (by linear_combination h0)
  · rw [hr]; exact cB
  · rw [hr]; exact cA
  · rw [hr, lim_delta_swap]; exact cC

theorem lim_bad_rotate {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B C A := by
  have hr : trioR B C A = trioR A B C := by unfold trioR; ring
  refine ⟨lim_adm_rotate h.1, fun s => h.2 ?_⟩
  rw [hr] at s
  obtain ⟨d, hd, b, c, a⟩ := s
  exact ⟨d, hd, a, b, c⟩

theorem lim_bad_swap {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B A C := by
  have hr : trioR B A C = trioR A B C := by unfold trioR; ring
  refine ⟨lim_adm_swap h.1, fun s => h.2 ?_⟩
  rw [hr] at s
  obtain ⟨d, hd, b, a, c⟩ := s
  exact ⟨d, hd, a, b, c⟩

theorem lim_ext_rotate {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B C A := by
  have hr : trioR B C A = trioR A B C := by unfold trioR; ring
  have hs : squares B C A = squares A B C := by unfold squares; ring
  refine ⟨lim_bad_rotate h.bad, fun S U V b => ?_, fun S U V b e => ?_⟩
  · rw [hr]; exact h.least S U V b
  · rw [hs]; exact h.greatest S U V b (e.trans hr)

theorem lim_ext_swap {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B A C := by
  have hr : trioR B A C = trioR A B C := by unfold trioR; ring
  have hs : squares B A C = squares A B C := by unfold squares; ring
  refine ⟨lim_bad_swap h.bad, fun S U V b => ?_, fun S U V b e => ?_⟩
  · rw [hr]; exact h.least S U V b
  · rw [hs]; exact h.greatest S U V b (e.trans hr)

/-- Every ordering of the sides of an extremal failure is an extremal failure. -/
theorem extremal_perm {A B C : Finset (ZMod p)} (h : Extremal A B C) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Extremal (side A B C i) (side A B C j) (side A B C k) := by
  have h1 := lim_ext_rotate h
  have h2 := lim_ext_rotate h1
  have h3 := lim_ext_swap h
  have h4 := lim_ext_rotate h3
  have h5 := lim_ext_rotate h4
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik <;>
    first | exact h | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

/-- Saturation: nothing can be added to the first side. -/
theorem lim_saturated {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (x : ZMod p) (hx : x ∉ A) : ∃ b ∈ B, ∃ c ∈ C, x + b + c = 0 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨⟨hA, hB, hC, hav, cA, cB, cC⟩, hns⟩ := h.bad
  have hcard : ((insert x A).card : ℤ) = A.card + 1 := by
    rw [Finset.card_insert_of_notMem hx]; push_cast; ring
  have hr : trioR (insert x A) B C = trioR A B C - 1 := by
    unfold trioR; rw [hcard]; ring
  have bad : Bad (insert x A) B C := by
    refine ⟨⟨Finset.insert_nonempty _ _, hB, hC, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha b hb c hc
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hno b hb c hc
      · exact hav a ha b hb c hc
    · have := lim_delta_le_one (trioR (insert x A) B C) (insert x A) B C
      have := delta_nonneg' (trioR A B C) A B C
      linarith
    · have := lim_delta_le_one (trioR (insert x A) B C) B (insert x A) C
      have := delta_nonneg' (trioR A B C) B A C
      linarith
    · have := lim_delta_le_one (trioR (insert x A) B C) C (insert x A) B
      have := delta_nonneg' (trioR A B C) C A B
      linarith
    · intro s
      apply hns
      rw [hr] at s
      obtain ⟨d, hd, ⟨a, n, hn, ha⟩, ⟨b, m, hm, hb⟩, ⟨c, k, hk, hc⟩⟩ := s
      exact ⟨d, hd, ⟨a, n, by linarith, (Finset.subset_insert x A).trans ha⟩,
        ⟨b, m, by linarith, hb⟩, ⟨c, k, by linarith, hc⟩⟩
  have := h.least _ _ _ bad
  linarith

/-- The exchanged trio is again a failure if the excess drops (lowdensity `Exchange.bad`). -/
theorem lim_exchange_bad {X Y Z S U : Finset (ZMod p)} (P : Prop211 p) (h : Bad X Y Z)
    (hSne : S.Nonempty) (hlt : S.card < X.card) (hYU : Y ⊆ U) (hav' : Avoids S U Z)
    (enough : trioR S U Z + 3 ≤ S.card) (drop : trioR S U Z < trioR X Y Z) : Bad S U Z := by
  obtain ⟨hX, hY, hZ, hav, cX, cY, cZ⟩ := h.1
  have dy0 := delta_nonneg' (trioR X Y Z) Y X Z
  have dz0 := delta_nonneg' (trioR X Y Z) Z X Y
  have yu := Finset.card_le_card hYU
  have hr : trioR S U Z = (p : ℤ) - S.card - U.card - Z.card := rfl
  have hr0 : trioR X Y Z = (p : ℤ) - X.card - Y.card - Z.card := rfl
  refine ⟨⟨hSne, hY.mono hYU, hZ, hav', ?_, ?_, ?_⟩, ?_⟩
  · rcases lim_delta_cases (trioR S U Z) S U Z with h0 | ⟨_, t | t⟩ | ⟨_, _, u, v⟩
    · rw [h0]; omega
    · have := lim_card_eq_of_translate t
      have := lim_delta_le_one (trioR S U Z) S U Z
      omega
    · have := lim_card_eq_of_translate t
      have := lim_delta_le_one (trioR S U Z) S U Z
      omega
    · omega
  · have := lim_delta_le_one (trioR S U Z) U S Z
    omega
  · have := lim_delta_le_one (trioR S U Z) Z S U
    omega
  · intro s
    apply h.2
    obtain ⟨d, hd, _, ⟨a, n, hn, hu⟩, ⟨b, m, hm, hv⟩⟩ := s
    exact P X Y Z h.1 ⟨d, hd, a, b, n, m, by omega, hYU.trans hu, hv⟩

/-! ### The exchange bound in the form used here -/

/-- Shrinking `X` to a nonempty `S` allows `Y` to grow by at most twice the loss. -/
def Exch (X Y Z : Finset (ZMod p)) : Prop :=
  ∀ S U : Finset (ZMod p), S ⊆ X → S.Nonempty → Y ⊆ U → Avoids S U Z →
    U.card + 2 * S.card ≤ Y.card + 2 * X.card

/-- A strict loss of `t` points allows a gain of at most `2t − 1`. -/
theorem exch_strict (P : Prop211 p) {X Y Z S U : Finset (ZMod p)} (h : Extremal X Y Z)
    (hSX : S ⊆ X) (hEq : S ≠ X) (hS : S.Nonempty) (hYU : Y ⊆ U) (hav : Avoids S U Z) :
    U.card + 2 * S.card + 1 ≤ Y.card + 2 * X.card := by
  have hlt : S.card < X.card := Finset.card_lt_card (hSX.ssubset_of_ne hEq)
  by_contra large
  have hr : trioR S U Z = (p : ℤ) - S.card - U.card - Z.card := rfl
  have hr0 : trioR X Y Z = (p : ℤ) - X.card - Y.card - Z.card := rfl
  have cX := h.bad.1.2.2.2.2.1
  have := delta_nonneg' (trioR X Y Z) X Y Z
  have enough : trioR S U Z + 3 ≤ S.card := by omega
  have drop : trioR S U Z < trioR X Y Z := by omega
  have := h.least S U Z (lim_exchange_bad P h.bad hS hlt hYU hav enough drop)
  omega

theorem exch_of_extremal (P : Prop211 p) {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z) :
    Exch X Y Z := by
  classical
  intro S U hSX hS hYU hav
  by_cases hEq : S = X
  · subst hEq
    have hUY : U ⊆ Y := by
      intro u hu
      by_contra huY
      obtain ⟨a, ha, c, hc, e⟩ := lim_saturated (lim_ext_swap h) u huY
      exact hav a ha u hu c hc (by linear_combination e)
    have := Finset.card_le_card hUY
    omega
  · have := exch_strict P h hSX hEq hS hYU hav
    omega

/-! ### First exits -/

variable {ι : Type*}

open Classical in
/-- Points outside `E` reached from `E` by one of the shifts `z i`, `i ∈ P`. -/
noncomputable def spill (E : Finset (ZMod p)) (P : Finset ι) (z : ι → ZMod p) : Finset (ZMod p) :=
  univ.filter fun x => x ∉ E ∧ ∃ i ∈ P, x - z i ∈ E

open Classical in
/-- Points outside `E` first reached by the shift `d` (not by the shifts of `P`). -/
noncomputable def firstHit (E : Finset (ZMod p)) (P : Finset ι) (z : ι → ZMod p) (d : ZMod p) :
    Finset (ZMod p) :=
  univ.filter fun x => x ∉ E ∧ (∀ i ∈ P, x - z i ∉ E) ∧ x - d ∈ E

theorem spill_insert [DecidableEq ι] (E : Finset (ZMod p)) (P : Finset ι) (z : ι → ZMod p) (i : ι) :
    (spill E (insert i P) z).card = (spill E P z).card + (firstHit E P z (z i)).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [spill, firstHit, mem_filter, mem_univ, true_and, mem_union, mem_insert,
      exists_eq_or_imp]
    by_cases h : ∃ i ∈ P, x - z i ∈ E
    · simp [h]
    · have h' : ∀ i ∈ P, x - z i ∉ E := fun j hj hc => h ⟨j, hj, hc⟩
      simp only [h, or_false, and_false, false_or]
      tauto
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [spill, firstHit, mem_filter, mem_univ, true_and] at hx hx'
    obtain ⟨j, hj, hc⟩ := hx.2
    exact hx'.2.1 j hj hc

/-- One class of first exits. -/
theorem firstHit_le {X Y Z : Finset (ZMod p)} (hav : Avoids X Y Z) (hE : Exch X Y Z)
    (P : Finset ι) (z : ι → ZMod p) (d : ZMod p)
    (small : (firstHit X P (fun i => -z i) (-d)).card < X.card) :
    (firstHit (univ \ Y) P z d).card ≤ 2 * (firstHit X P (fun i => -z i) (-d)).card := by
  classical
  set DX := (firstHit X P (fun i => -z i) (-d)).image fun x => x + d
  set DY := (firstHit (univ \ Y) P z d).image fun y => y - d
  have cX : DX.card = (firstHit X P (fun i => -z i) (-d)).card :=
    Finset.card_image_of_injective _ (add_left_injective d)
  have cY : DY.card = (firstHit (univ \ Y) P z d).card :=
    Finset.card_image_of_injective _ (sub_left_injective)
  have sX : DX ⊆ X := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    simp only [firstHit, mem_filter, mem_univ, true_and, sub_neg_eq_add] at hw
    exact hw.2.2
  have dY : Disjoint Y DY := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy'
    simp only [firstHit, mem_filter, mem_univ, true_and, mem_sdiff] at hw
    exact hw.2.2 hy
  have cS : (X \ DX).card = X.card - DX.card := Finset.card_sdiff_of_subset sX
  have hS : (X \ DX).Nonempty := by
    rw [← Finset.card_pos, cS]; omega
  have key := hE (X \ DX) (Y ∪ DY) Finset.sdiff_subset hS Finset.subset_union_left ?_
  · rw [Finset.card_union_of_disjoint dY, cS] at key
    omega
  · intro x hx u hu c hc h0
    rw [mem_sdiff] at hx
    rcases Finset.mem_union.1 hu with hu | hu
    · exact hav x hx.1 u hu c hc h0
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
      simp only [firstHit, mem_filter, mem_univ, true_and, mem_sdiff, not_not] at hy
      apply hx.2
      refine Finset.mem_image.2 ⟨x - d, ?_, by ring⟩
      simp only [firstHit, mem_filter, mem_univ, true_and, sub_neg_eq_add, sub_add_cancel]
      refine ⟨fun h => hav _ h y hy.1 c hc (by linear_combination h0), fun i hi h => ?_, hx.1⟩
      exact hav _ h (y - z i) (hy.2.1 i hi) c hc (by linear_combination h0)

/-- **First exits, FIRSTEXIT (1).** `|Y ∖ ⋂(Y + z_i)| ≤ 2 |⋃(X − z_i) ∖ X|`. -/
theorem spill_compl_le {X Y Z : Finset (ZMod p)} (hav : Avoids X Y Z) (hE : Exch X Y Z)
    (P : Finset ι) (z : ι → ZMod p) (small : (spill X P fun i => -z i).card < X.card) :
    (spill (univ \ Y) P z).card ≤ 2 * (spill X P fun i => -z i).card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [spill]
  | insert i P _ ih =>
    rw [spill_insert] at small ⊢
    rw [spill_insert]
    have h1 := ih (by omega)
    have h2 := firstHit_le hav hE P z (z i) (by omega)
    omega

/-- **FIRSTEXIT (2).** `|⋃(Y + z_i) ∖ Y| ≤ 2 |X ∖ ⋂(X − z_i)|`. -/
theorem spill_le {X Y Z : Finset (ZMod p)} (hav : Avoids X Y Z) (hE : Exch X Y Z)
    (P : Finset ι) (z : ι → ZMod p) (small : (spill (univ \ X) P fun i => -z i).card < X.card) :
    (spill Y P z).card ≤ 2 * (spill (univ \ X) P fun i => -z i).card := by
  classical
  set L := spill (univ \ X) P fun i => -z i
  have sL : L ⊆ X := by
    intro x hx
    simp only [L, spill, mem_filter, mem_univ, true_and, mem_sdiff, not_not] at hx
    exact hx.1
  have dY : Disjoint Y (spill Y P z) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [spill, mem_filter, mem_univ, true_and] at hy'
    exact hy'.1 hy
  have cS : (X \ L).card = X.card - L.card := Finset.card_sdiff_of_subset sL
  have hS : (X \ L).Nonempty := by rw [← Finset.card_pos, cS]; omega
  have key := hE (X \ L) (Y ∪ spill Y P z) Finset.sdiff_subset hS Finset.subset_union_left ?_
  · rw [Finset.card_union_of_disjoint dY, cS] at key
    omega
  · intro x hx u hu c hc h0
    rw [mem_sdiff] at hx
    rcases Finset.mem_union.1 hu with hu | hu
    · exact hav x hx.1 u hu c hc h0
    · simp only [spill, mem_filter, mem_univ, true_and] at hu
      obtain ⟨-, i, hi, hy⟩ := hu
      have hxi : x + z i ∈ X := by
        by_contra hn
        apply hx.2
        simp only [L, spill, mem_filter, mem_univ, true_and, mem_sdiff, not_not, sub_neg_eq_add]
        exact ⟨hx.1, i, hi, hn⟩
      exact hav _ hxi _ hy c hc (by linear_combination h0)

/-- A set contained in its translate by `t` is stable under `−t`. -/
theorem stable_of_inter_eq {X : Finset (ZMod p)} {t : ZMod p}
    (h : X ∩ X.image (fun x => x + t) = X) (x : ZMod p) (hx : x ∈ X) (k : ℕ) : x - k * t ∈ X := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [← h, Finset.mem_inter, Finset.mem_image] at ih
    obtain ⟨-, y, hy, e⟩ := ih
    have : x - ((k + 1 : ℕ) : ZMod p) * t = y := by push_cast; linear_combination -e
    rw [this]; exact hy

/-- lowdensity `Extremal.run_exchange` for all ordered pairs, from the exchange bound. -/
theorem runExchange_of_prop211 (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) : RunExchangeHyp := by
  classical
  intro p _ A B C hE t ht i j hij hov
  obtain ⟨k, hjk, hik⟩ : ∃ k : Fin 3, j ≠ k ∧ i ≠ k := by
    exact (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, j ≠ k ∧ i ≠ k) i j hij
  have h := extremal_perm hE (Ne.symm hij) hik hjk
  set X := side A B C j
  set Y := side A B C i
  set Z := side A B C k
  have hav : Avoids X Y Z := h.bad.1.2.2.2.1
  set S := X ∩ X.image (fun x => x + t)
  have hS : S.Nonempty := Finset.card_pos.1 hov
  have hprop : S ≠ X := by
    intro heq
    obtain ⟨y, hy⟩ := h.bad.1.2.1
    obtain ⟨z, hz⟩ := h.bad.1.2.2.1
    obtain ⟨x, hx⟩ := h.bad.1.1
    refine hav (-(y + z)) ?_ y hy z hz (by ring)
    have := stable_of_inter_eq heq x hx ((x + y + z) * t⁻¹).val
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ht, mul_one] at this
    convert this using 1; ring
  have key := exch_strict (hP p) h Finset.inter_subset_left hprop hS
    (U := Y ∪ Y.image fun y => y + (-t)) Finset.subset_union_left ?_
  · have e1 : (Y ∪ Y.image fun y => y + (-t)).card + ovl Y (-t) = Y.card + Y.card := by
      unfold ovl
      rw [Finset.card_union_add_card_inter, Finset.card_image_of_injective _ (add_left_injective _)]
    have e2 : ovl Y (-t) = ovl Y t := by
      unfold ovl
      rw [← Finset.card_image_of_injective (Y ∩ Y.image fun y => y + (-t)) (add_left_injective t)]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨_, ⟨hy, w, hw, rfl⟩, rfl⟩
        exact ⟨by simpa using hw, _, hy, rfl⟩
      · rintro ⟨hx, w, hw, rfl⟩
        exact ⟨w, ⟨hw, _, hx, by ring⟩, rfl⟩
    have e3 : ovl X t = S.card := rfl
    rw [e2] at e1
    have e4 : (X ∩ X.image fun x => x + t).card = S.card := rfl
    rw [e3]
    rw [e4] at key
    omega
  · intro s hs u hu c hc h0
    rw [Finset.mem_inter, Finset.mem_image] at hs
    obtain ⟨hsX, x, hx, rfl⟩ := hs
    rcases Finset.mem_union.1 hu with hu | hu
    · exact hav _ hsX u hu c hc h0
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
      exact hav x hx y hy c hc (by linear_combination h0)

end Finite

end BridgePlan
