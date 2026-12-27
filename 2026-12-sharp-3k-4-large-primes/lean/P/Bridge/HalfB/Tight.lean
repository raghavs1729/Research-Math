import Mathlib

/-!
# Block `HalfB`: Lemma w8b-tight (tight colourings), part (a) and the class structure

w8b-s4.tex, Lemmas w8b-colour and w8b-tight, in an integer colour model: positions `[0, k]`, finite sets
`blue`, `red ⊆ [0, k]`, disjoint, `0` blue, `k` red, and the rule: no blue `j` below a red `j'` with
`j' − j ∈ H`. `H ⊆ [0, t]`, `0, t ∈ H`, `t ≥ 1`, `G = [1, t] ∖ H`, `g = |G|`; the colouring is *tight*
if the blanks of `(0, k)` number at most `t − 2g` (Lemma w8b-colour gives at least).

For a blue `β` and a red `ρ` with `ρ − β ≥ t + 1`, the positions of `(β, ρ)` fall into the `t` classes
modulo `t` (class `u ∈ [1, t]`: first member `β + u`, last member `lst u`, last jump `J u = ρ − lst u`,
`J` an involution of `[1, t]`). Main results (`Pair`):
* `blank_mem`: every blank of `(0, k)` lies in `(β, ρ)` (Lemma w8b-tight (a), first half);
* `red_of_G`: `β + u` is red for `u ∈ G`; `blue_of_G`: `ρ − u` is blue for `u ∈ G` ((a), second half);
* `blue_or_red`: for `β < w ≤ β + t` with `w + t < ρ`, `w` is blue or `w + t` is red (used in (d)).
-/

open Finset

namespace BridgePlan.HalfB.Tight

/-- The colour model. -/
structure Col (H : Finset ℤ) (t k : ℤ) (blue red : Finset ℤ) : Prop where
  h0 : (0 : ℤ) ∈ H
  hnn : ∀ w ∈ H, 0 ≤ w
  ht : t ∈ H
  hle : ∀ w ∈ H, w ≤ t
  t1 : 1 ≤ t
  b0 : (0 : ℤ) ∈ blue
  rk : k ∈ red
  bsub : ∀ j ∈ blue, 0 ≤ j ∧ j ≤ k
  rsub : ∀ j ∈ red, 0 ≤ j ∧ j ≤ k
  disj : ∀ j, j ∈ blue → j ∉ red
  rule : ∀ j ∈ blue, ∀ j' ∈ red, j < j' → j' - j ∉ H

/-- Blanks of `(0, k)`. -/
def blanks (k : ℤ) (blue red : Finset ℤ) : Finset ℤ :=
  (Ioo 0 k).filter (fun w => w ∉ blue ∧ w ∉ red)

/-- `G = [1, t] ∖ H`. -/
def G (H : Finset ℤ) (t : ℤ) : Finset ℤ := (Icc 1 t).filter (fun u => u ∉ H)

variable {H : Finset ℤ} {t k : ℤ} {blue red : Finset ℤ}

/-- Blue propagates up along jumps `t` through coloured positions. -/
theorem up_blue (c : Col H t k blue red) (x : ℤ) :
    ∀ n : ℕ, (∀ i : ℕ, i ≤ n → (x + t * i ∈ blue ∨ x + t * i ∈ red)) → x ∈ blue →
      x + t * n ∈ blue := by
  intro n
  induction n with
  | zero => intro _ hx; simpa using hx
  | succ n ih =>
    intro hc hx
    have hb := ih (fun i hi => hc i (by omega)) hx
    rcases hc (n + 1) le_rfl with h | h
    · exact h
    · exfalso
      apply c.rule _ hb _ h (by push_cast; nlinarith [c.t1])
      push_cast; rw [show x + t * (n + 1) - (x + t * n) = t by ring]; exact c.ht

/-- Red propagates down along jumps `t` through coloured positions. -/
theorem down_red (c : Col H t k blue red) (x : ℤ) :
    ∀ n : ℕ, (∀ i : ℕ, i ≤ n → (x + t * i ∈ blue ∨ x + t * i ∈ red)) → x + t * n ∈ red →
      x ∈ red := by
  intro n
  induction n generalizing x with
  | zero => intro _ hx; simpa using hx
  | succ n ih =>
    intro hc hx
    have h1 : x + t ∈ red := by
      apply ih (x + t) (fun i hi => by
        have := hc (i + 1) (by omega); push_cast at this ⊢
        rwa [show x + t + t * i = x + t * (i + 1) by ring])
      push_cast at hx ⊢; rwa [show x + t + t * n = x + t * (n + 1) by ring]
    rcases hc 0 (Nat.zero_le _) with h | h
    · exfalso; simp only [Nat.cast_zero, mul_zero, add_zero] at h
      exact c.rule _ h _ h1 (by linarith [c.t1]) (by rw [show x + t - x = t by ring]; exact c.ht)
    · simpa using h

/-- Data of a blue–red pair at distance more than `t`. -/
structure Pair (H : Finset ℤ) (t k : ℤ) (blue red : Finset ℤ) (β ρ : ℤ) : Prop where
  col : Col H t k blue red
  hb : β ∈ blue
  hr : ρ ∈ red
  far : β + t < ρ
  tight : ((blanks k blue red).card : ℤ) + 2 * (G H t).card ≤ t

namespace Pair

variable {β ρ : ℤ} (P : Pair H t k blue red β ρ)
include P

/-- Last jump of class `u`. -/
def J (t β ρ u : ℤ) : ℤ := 1 + (ρ - 1 - β - u) % t

omit P in
theorem J_mem (ht : 1 ≤ t) (u : ℤ) : 1 ≤ J t β ρ u ∧ J t β ρ u ≤ t := by
  unfold J
  have := Int.emod_nonneg (ρ - 1 - β - u) (by omega : t ≠ 0)
  have := Int.emod_lt_of_pos (ρ - 1 - β - u) (by omega : 0 < t)
  omega

omit P in
theorem J_invol (ht : 1 ≤ t) {u : ℤ} (hu1 : 1 ≤ u) (hut : u ≤ t) : J t β ρ (J t β ρ u) = u := by
  unfold J
  have e : (ρ - 1 - β - (1 + (ρ - 1 - β - u) % t)) % t = (u - 1) % t := by
    rw [show ρ - 1 - β - (1 + (ρ - 1 - β - u) % t) = (u - 1) + t * ((ρ - 1 - β - u) / t) by
      have := Int.emod_add_mul_ediv (ρ - 1 - β - u) t; linarith, Int.add_mul_emod_self_left]
  rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

/-- Class index of a position. -/
def cls (t β w : ℤ) : ℤ := (w - β - 1) % t + 1

omit P in
theorem cls_mem (ht : 1 ≤ t) (w : ℤ) : 1 ≤ cls t β w ∧ cls t β w ≤ t := by
  unfold cls
  have := Int.emod_nonneg (w - β - 1) (by omega : t ≠ 0)
  have := Int.emod_lt_of_pos (w - β - 1) (by omega : 0 < t)
  omega

omit P in
/-- Every position `w > β` is `β + cls w + t·i` with `i ≥ 0`. -/
theorem cls_decomp (ht : 1 ≤ t) {w : ℤ} (hw : β < w) :
    ∃ i : ℕ, w = β + cls t β w + t * i := by
  unfold cls
  refine ⟨((w - β - 1) / t).toNat, ?_⟩
  have h0 : 0 ≤ (w - β - 1) / t := Int.ediv_nonneg (by omega) (by omega)
  rw [Int.toNat_of_nonneg h0]
  have := Int.emod_add_mul_ediv (w - β - 1) t
  linarith

omit P in
theorem cls_of (ht : 1 ≤ t) {u : ℤ} (hu1 : 1 ≤ u) (hut : u ≤ t) (i : ℤ) :
    cls t β (β + u + t * i) = u := by
  unfold cls
  rw [show β + u + t * i - β - 1 = (u - 1) + t * i by ring, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]
  ring

/-- The number of members of class `u` minus one: the last member is `β + u + t·A u`. -/
def A (t β ρ u : ℤ) : ℕ := ((ρ - β - u - J t β ρ u) / t).toNat

omit P in
theorem lst_eq (ht : 1 ≤ t) (hfar : β + t < ρ) {u : ℤ} (hu1 : 1 ≤ u) (hut : u ≤ t) :
    β + u + t * (A t β ρ u : ℤ) = ρ - J t β ρ u := by
  unfold A J
  set c := ρ - 1 - β - u with hc
  have e1 := Int.emod_add_mul_ediv c t
  have hm := Int.emod_lt_of_pos c (by omega : 0 < t)
  have hm0 := Int.emod_nonneg c (by omega : t ≠ 0)
  have e2 : ρ - β - u - (1 + c % t) = t * (c / t) := by rw [hc] at e1 ⊢; linarith
  have h0 : 0 ≤ c / t := Int.ediv_nonneg (by omega) (by omega)
  rw [e2, Int.mul_ediv_cancel_left _ (by omega : t ≠ 0), Int.toNat_of_nonneg h0]
  linarith

theorem β_nn : 0 ≤ β := (P.col.bsub β P.hb).1
theorem ρ_le : ρ ≤ k := (P.col.rsub ρ P.hr).2

/-- Members of class `u` lie in `(β, ρ)`. -/
theorem mem_range {u : ℤ} (hu1 : 1 ≤ u) (hut : u ≤ t) {i : ℕ} (hi : i ≤ A t β ρ u) :
    β < β + u + t * i ∧ β + u + t * i < ρ := by
  have e := lst_eq P.col.t1 P.far hu1 hut
  have hJ := J_mem (β := β) (ρ := ρ) P.col.t1 u
  have : t * (i : ℤ) ≤ t * (A t β ρ u : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by linarith [P.col.t1])
  have : 0 ≤ t * (i : ℤ) := mul_nonneg (by linarith [P.col.t1]) (by positivity)
  constructor <;> linarith

/-- A position of `(β, ρ)` that is not blank is coloured. -/
theorem col_of {w : ℤ} (h1 : β < w) (h2 : w < ρ) (hw : w ∉ blanks k blue red) :
    w ∈ blue ∨ w ∈ red := by
  have := P.β_nn; have := P.ρ_le
  by_contra hc; push Not at hc
  exact hw (mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, hc⟩)

/-- Good classes (both end jumps in `H`). -/
def good (H : Finset ℤ) (t β ρ : ℤ) : Finset ℤ :=
  (Icc 1 t).filter (fun u => u ∈ H ∧ J t β ρ u ∈ H)

/-- A good class contains a blank. -/
theorem good_blank {u : ℤ} (hu : u ∈ good H t β ρ) :
    ∃ w ∈ blanks k blue red, β < w ∧ w < ρ ∧ cls t β w = u := by
  obtain ⟨hu, huH, hJH⟩ := mem_filter.1 hu
  obtain ⟨hu1, hut⟩ := mem_Icc.1 hu
  by_contra hno
  push Not at hno
  have hcol : ∀ i : ℕ, i ≤ A t β ρ u → (β + u + t * i ∈ blue ∨ β + u + t * i ∈ red) := by
    intro i hi
    obtain ⟨h1, h2⟩ := P.mem_range hu1 hut hi
    refine P.col_of h1 h2 fun hb => hno _ hb h1 h2 ?_
    exact cls_of P.col.t1 hu1 hut i
  have h0 : β + u ∈ blue := by
    rcases hcol 0 (Nat.zero_le _) with h | h
    · simpa using h
    · exfalso; simp only [Nat.cast_zero, mul_zero, add_zero] at h
      exact P.col.rule _ P.hb _ h (by omega) (by rw [show β + u - β = u by ring]; exact huH)
  have hl := up_blue P.col (β + u) (A t β ρ u) hcol h0
  rw [lst_eq P.col.t1 P.far hu1 hut] at hl
  have hJ := J_mem (β := β) (ρ := ρ) P.col.t1 u
  exact P.col.rule _ hl _ P.hr (by omega) (by rw [show ρ - (ρ - J t β ρ u) = J t β ρ u by ring]; exact hJH)

/-- The chosen blank of a good class. -/
noncomputable def fb (u : ℤ) : ℤ :=
  if hu : u ∈ good H t β ρ then (P.good_blank hu).choose else 0

theorem fb_spec {u : ℤ} (hu : u ∈ good H t β ρ) :
    P.fb u ∈ blanks k blue red ∧ β < P.fb u ∧ P.fb u < ρ ∧ cls t β (P.fb u) = u := by
  unfold fb; rw [dif_pos hu]; exact (P.good_blank hu).choose_spec

/-- `|good| ≥ t − 2g` when no class is bad at both ends fails; in general
`|good| = |A| + |B| − |A ∪ B|`. -/
theorem good_card :
    ((good H t β ρ).card : ℤ) + ((Icc 1 t).filter (fun u => u ∈ H ∨ J t β ρ u ∈ H)).card =
      2 * (t - (G H t).card) := by
  set As := (Icc 1 t).filter (fun u => u ∈ H)
  set Bs := (Icc 1 t).filter (fun u => J t β ρ u ∈ H)
  have hA : (As.card : ℤ) = t - (G H t).card := by
    have h := card_filter_add_card_filter_not (s := Icc 1 t) (fun u => u ∈ H)
    have h' : (As.card : ℤ) + ((Icc 1 t).filter (fun u => ¬ u ∈ H)).card = (Icc 1 t).card := by
      exact_mod_cast h
    have h2 : ((Icc 1 t).card : ℤ) = t := by rw [Int.card_Icc]; have := P.col.t1; omega
    have h3 : (G H t) = (Icc 1 t).filter (fun u => ¬ u ∈ H) := rfl
    rw [h3]; omega
  have hB : Bs.card = As.card := by
    have hi : Bs.image (J t β ρ) = As := by
      ext v; simp only [As, Bs, mem_image, mem_filter, mem_Icc]
      constructor
      · rintro ⟨u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨J_mem P.col.t1 u, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨J t β ρ v, ⟨J_mem P.col.t1 v, ?_⟩, J_invol P.col.t1 h1 h2⟩
        rw [J_invol P.col.t1 h1 h2]; exact h3
    rw [← hi, card_image_of_injOn]
    intro a ha b hb hab
    simp only [Bs, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    rw [← J_invol (β := β) (ρ := ρ) P.col.t1 ha.1.1 ha.1.2,
      ← J_invol (β := β) (ρ := ρ) P.col.t1 hb.1.1 hb.1.2, hab]
  have hgood : good H t β ρ = As ∩ Bs := by
    ext u; simp only [good, As, Bs, mem_inter, mem_filter]; tauto
  have hunion : (Icc 1 t).filter (fun u => u ∈ H ∨ J t β ρ u ∈ H) = As ∪ Bs := by
    ext u; simp only [As, Bs, mem_union, mem_filter]; tauto
  rw [hgood, hunion]
  have := card_union_add_card_inter As Bs
  omega

theorem good_le_blanks : ((good H t β ρ).card : ℤ) ≤ (blanks k blue red).card := by
  have : (good H t β ρ).card ≤ (blanks k blue red).card := by
    apply card_le_card_of_injOn P.fb (fun u hu => (P.fb_spec hu).1)
    intro a ha b hb hab
    rw [← (P.fb_spec ha).2.2.2, ← (P.fb_spec hb).2.2.2, hab]
  exact_mod_cast this

/-- No class is bad at both ends. -/
theorem no_double_bad {u : ℤ} (hu1 : 1 ≤ u) (hut : u ≤ t) : u ∈ H ∨ J t β ρ u ∈ H := by
  by_contra hc
  have hgc := P.good_card
  have hlt : ((Icc 1 t).filter (fun u => u ∈ H ∨ J t β ρ u ∈ H)).card < (Icc 1 t).card :=
    card_lt_card ⟨filter_subset _ _, fun h => hc (mem_filter.1 (h (mem_Icc.2 ⟨hu1, hut⟩))).2⟩
  rw [Int.card_Icc] at hlt
  have := P.good_le_blanks; have := P.tight
  omega

/-- Every blank of `(0, k)` is the chosen blank of its (good) class. -/
theorem blank_eq {w : ℤ} (hw : w ∈ blanks k blue red) :
    ∃ u ∈ good H t β ρ, w = P.fb u := by
  have hsub : (good H t β ρ).image P.fb ⊆ blanks k blue red := by
    intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.1 hx; exact (P.fb_spec hu).1
  have hcard : (blanks k blue red).card ≤ ((good H t β ρ).image P.fb).card := by
    rw [card_image_of_injOn]
    · have hgc := P.good_card
      have : ((Icc 1 t).filter (fun u => u ∈ H ∨ J t β ρ u ∈ H)).card ≤ (Icc 1 t).card :=
        card_le_card (filter_subset _ _)
      rw [Int.card_Icc] at this
      have := P.tight
      omega
    · intro a ha b hb hab
      rw [← (P.fb_spec ha).2.2.2, ← (P.fb_spec hb).2.2.2, hab]
  have := eq_of_subset_of_card_le hsub hcard
  rw [← this] at hw
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
  exact ⟨u, hu, rfl⟩

/-- **Lemma w8b-tight (a)**, first half: every blank of `(0, k)` lies in `(β, ρ)`. -/
theorem blank_mem {w : ℤ} (hw : w ∈ blanks k blue red) : β < w ∧ w < ρ := by
  obtain ⟨u, hu, rfl⟩ := P.blank_eq hw
  exact ⟨(P.fb_spec hu).2.1, (P.fb_spec hu).2.2.1⟩

theorem blank_good {w : ℤ} (hw : w ∈ blanks k blue red) : cls t β w ∈ good H t β ρ := by
  obtain ⟨u, hu, rfl⟩ := P.blank_eq hw
  rw [(P.fb_spec hu).2.2.2]; exact hu

theorem blank_unique {w w' : ℤ} (hw : w ∈ blanks k blue red) (hw' : w' ∈ blanks k blue red)
    (h : cls t β w = cls t β w') : w = w' := by
  obtain ⟨u, hu, rfl⟩ := P.blank_eq hw
  obtain ⟨u', hu', rfl⟩ := P.blank_eq hw'
  rw [(P.fb_spec hu).2.2.2, (P.fb_spec hu').2.2.2] at h
  rw [h]

/-- In a class whose blank-free part starts at member `i₀`, red propagates down from the last
member when the last jump is in `H`. -/
theorem red_from_last {u : ℤ} (hu1 : 1 ≤ u) (hut : u ≤ t) (hJ : J t β ρ u ∈ H) (i₀ : ℕ)
    (hi₀ : i₀ ≤ A t β ρ u)
    (hcol : ∀ i : ℕ, i₀ ≤ i → i ≤ A t β ρ u → β + u + t * i ∉ blanks k blue red) :
    β + u + t * i₀ ∈ red := by
  have hc : ∀ i : ℕ, i ≤ A t β ρ u - i₀ →
      (β + u + t * i₀ + t * i ∈ blue ∨ β + u + t * i₀ + t * i ∈ red) := by
    intro i hi
    obtain ⟨h1, h2⟩ := P.mem_range hu1 hut (i := i₀ + i) (by omega)
    have := P.col_of h1 h2 (hcol (i₀ + i) (by omega) (by omega))
    push_cast at this
    rwa [show β + u + t * (i₀ + i : ℤ) = β + u + t * i₀ + t * i by ring] at this
  apply down_red P.col _ (A t β ρ u - i₀) hc
  have e : β + u + t * (i₀ : ℤ) + t * ((A t β ρ u - i₀ : ℕ) : ℤ) = ρ - J t β ρ u := by
    rw [← lst_eq P.col.t1 P.far hu1 hut]; push_cast [Nat.cast_sub hi₀]; ring
  rw [e]
  obtain ⟨h1, h2⟩ := P.mem_range hu1 hut (le_refl (A t β ρ u))
  rw [lst_eq P.col.t1 P.far hu1 hut] at h1 h2
  rcases P.col_of h1 h2 (hcol _ hi₀ le_rfl |> fun h => by
      rw [lst_eq P.col.t1 P.far hu1 hut] at h; exact h) with h | h
  · exfalso
    have hJ' := J_mem (β := β) (ρ := ρ) P.col.t1 u
    exact P.col.rule _ h _ P.hr (by omega) (by rw [show ρ - (ρ - J t β ρ u) = J t β ρ u by ring]; exact hJ)
  · exact h

/-- **Lemma w8b-tight (a)**: for `u ∈ G`, `β + u` is red. -/
theorem red_of_G {u : ℤ} (hu : u ∈ G H t) : β + u ∈ red := by
  obtain ⟨hu, huH⟩ := mem_filter.1 hu
  obtain ⟨hu1, hut⟩ := mem_Icc.1 hu
  have hJ := (P.no_double_bad hu1 hut).resolve_left huH
  have := P.red_from_last hu1 hut hJ 0 (Nat.zero_le _) (fun i _ hi hb => by
    have := P.blank_good hb
    rw [cls_of P.col.t1 hu1 hut] at this
    exact huH (mem_filter.1 this).2.1)
  simpa using this

/-- **Lemma w8b-tight (a)**: for `u ∈ G`, `ρ − u` is blue. -/
theorem blue_of_G {u : ℤ} (hu : u ∈ G H t) : ρ - u ∈ blue := by
  obtain ⟨hu, huH⟩ := mem_filter.1 hu
  obtain ⟨hu1, hut⟩ := mem_Icc.1 hu
  set u₀ := J t β ρ u
  obtain ⟨h01, h0t⟩ := J_mem (β := β) (ρ := ρ) P.col.t1 u
  have hJ0 : J t β ρ u₀ = u := J_invol P.col.t1 hu1 hut
  have hu₀ : u₀ ∈ H := by
    have := P.no_double_bad h01 h0t; rw [hJ0] at this; exact this.resolve_right huH
  have hcol : ∀ i : ℕ, i ≤ A t β ρ u₀ → (β + u₀ + t * i ∈ blue ∨ β + u₀ + t * i ∈ red) := by
    intro i hi
    obtain ⟨h1, h2⟩ := P.mem_range h01 h0t hi
    refine P.col_of h1 h2 fun hb => ?_
    have := P.blank_good hb
    rw [cls_of P.col.t1 h01 h0t] at this
    have := (mem_filter.1 this).2.2; rw [hJ0] at this; exact huH this
  have h0 : β + u₀ ∈ blue := by
    rcases hcol 0 (Nat.zero_le _) with h | h
    · simpa using h
    · exfalso; simp only [Nat.cast_zero, mul_zero, add_zero] at h
      exact P.col.rule _ P.hb _ h (by omega) (by rw [show β + u₀ - β = u₀ by ring]; exact hu₀)
  have := up_blue P.col _ _ hcol h0
  rw [lst_eq P.col.t1 P.far h01 h0t, hJ0] at this
  exact this

/-- For `β < w ≤ β + t` with `w + t < ρ`: `w` is blue or `w + t` is red. -/
theorem blue_or_red {w : ℤ} (h1 : β < w) (h2 : w ≤ β + t) (h3 : w + t < ρ) :
    w ∈ blue ∨ w + t ∈ red := by
  set u := w - β with hu
  have hu1 : 1 ≤ u := by omega
  have hut : u ≤ t := by omega
  have hA : 1 ≤ A t β ρ u := by
    by_contra hc; push Not at hc
    have hA0 : A t β ρ u = 0 := by omega
    have e := lst_eq P.col.t1 P.far hu1 hut
    rw [hA0] at e
    have := J_mem (β := β) (ρ := ρ) P.col.t1 u
    push_cast at e; omega
  have hw : w = β + u + t * ((0 : ℕ) : ℤ) := by push_cast; omega
  by_cases hcase : w ∉ blanks k blue red ∧ u ∈ H
  · left
    rcases P.col_of h1 (by omega) hcase.1 with h | h
    · exact h
    · exfalso
      exact P.col.rule _ P.hb _ h h1 (by rw [← hu]; exact hcase.2)
  · right
    have hJ : J t β ρ u ∈ H := by
      by_cases hb : w ∈ blanks k blue red
      · have := P.blank_good hb
        rw [show w = β + u + t * 0 by ring, cls_of P.col.t1 hu1 hut] at this
        exact (mem_filter.1 this).2.2
      · have : u ∉ H := fun h => hcase ⟨hb, h⟩
        exact (P.no_double_bad hu1 hut).resolve_left this
    have := P.red_from_last hu1 hut hJ 1 hA (fun i hi1 hi hb => by
      have hg := P.blank_good hb
      rw [cls_of P.col.t1 hu1 hut] at hg
      by_cases hwb : w ∈ blanks k blue red
      · have := P.blank_unique hb hwb (by
          rw [cls_of P.col.t1 hu1 hut, show w = β + u + t * 0 by ring, cls_of P.col.t1 hu1 hut])
        have : t * (i : ℤ) = 0 := by linarith
        have : (i : ℤ) = 0 := by
          rcases mul_eq_zero.1 this with h | h
          · linarith [P.col.t1]
          · exact h
        omega
      · exact hcase ⟨hwb, (mem_filter.1 hg).2.1⟩)
    push_cast at this
    rwa [show β + u + t * 1 = w + t by ring] at this

end Pair

end BridgePlan.HalfB.Tight
