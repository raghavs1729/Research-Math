/-
Tier 2, first step: Vosper's theorem in ZMod p and the case r = -1 of Conjecture 1.2.

A. G. Vosper, "The critical pairs of subsets of a group of prime order",
J. London Math. Soc. 31 (1956), 200–205; Addendum, 280–282.
-/
import LowDensity.Inputs

open Finset
open scoped Pointwise

namespace LowDensityLib

variable {p : ℕ} [Fact p.Prime]

/-- `X` is an arithmetic progression with difference `d`: exactly `{a + i d : i < |X|}`. -/
def IsAP (d : ZMod p) (X : Finset (ZMod p)) : Prop :=
  ∃ a : ZMod p, X = (Finset.range X.card).image (fun i : ℕ => a + (i : ZMod p) * d)

/-- The progression `{a + i d : i < n}`. -/
def apSet (a d : ZMod p) (n : ℕ) : Finset (ZMod p) :=
  (Finset.range n).image (fun i : ℕ => a + (i : ZMod p) * d)

theorem mem_apSet {a d x : ZMod p} {n : ℕ} :
    x ∈ apSet a d n ↔ ∃ i < n, a + (i : ZMod p) * d = x := by
  simp [apSet]

theorem natCast_inj_of_lt {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : (i : ZMod p) = (j : ZMod p)) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' i j p).mp h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem ap_inj {a d : ZMod p} (hd : d ≠ 0) {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : a + (i : ZMod p) * d = a + (j : ZMod p) * d) : i = j :=
  natCast_inj_of_lt hi hj (mul_right_cancel₀ hd (add_left_cancel h))

theorem card_apSet {a d : ZMod p} (hd : d ≠ 0) {n : ℕ} (hn : n ≤ p) : (apSet a d n).card = n := by
  unfold apSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact ap_inj hd (by omega) (by omega) h

theorem exists_ap_index (a : ZMod p) {d : ZMod p} (hd : d ≠ 0) (x : ZMod p) :
    ∃ j < p, a + (j : ZMod p) * d = x := by
  refine ⟨((x - a) / d).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd]; ring

theorem isAP_iff {d : ZMod p} {X : Finset (ZMod p)} : IsAP d X ↔ ∃ a, X = apSet a d X.card :=
  Iff.rfl

theorem isAP_of_eq_apSet {a d : ZMod p} (hd : d ≠ 0) {n : ℕ} (hn : n ≤ p) {X : Finset (ZMod p)}
    (h : X = apSet a d n) : IsAP d X := by
  refine ⟨a, ?_⟩
  have : X.card = n := by rw [h, card_apSet hd hn]
  rw [this]; exact h

theorem card_le_prime (X : Finset (ZMod p)) : X.card ≤ p := by
  have := Finset.card_le_univ X
  rwa [ZMod.card] at this

/-- A proper nonempty set with at most one element `x` such that `x - d` is outside the set is a
progression with difference `d`. -/
theorem isAP_of_card_sdiff_le_one {d : ZMod p} (hd : d ≠ 0) {X : Finset (ZMod p)}
    (hne : X.Nonempty) (hu : X ≠ Finset.univ)
    (h1 : ∀ x ∈ X, ∀ y ∈ X, x - d ∉ X → y - d ∉ X → x = y) : IsAP d X := by
  classical
  -- there is a starting point
  have hstart : ∃ s ∈ X, s - d ∉ X := by
    by_contra hc
    push Not at hc
    apply hu
    have himg : X.image (fun x => x + (-d)) = X := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        simpa [sub_eq_add_neg] using hc x hx
      · rw [Finset.card_image_of_injective _ (add_left_injective _)]
    exact eq_univ_of_image_add_eq (neg_ne_zero.mpr hd) himg hne
  obtain ⟨s, hs, hsd⟩ := hstart
  -- membership is closed downwards along the progression from `s`
  have hdown : ∀ j < p, s + (j : ZMod p) * d ∈ X → ∀ k ≤ j, s + ((j - k : ℕ) : ZMod p) * d ∈ X := by
    intro j hj hmem k
    induction k with
    | zero => intro _; simpa using hmem
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      by_contra hc
      have hpred : s + ((j - k : ℕ) : ZMod p) * d - d = s + ((j - (k + 1) : ℕ) : ZMod p) * d := by
        have : j - k = (j - (k + 1)) + 1 := by omega
        rw [this]; push_cast; ring
      have := h1 _ ih' s hs (by rw [hpred]; exact hc) hsd
      have h0 : s + ((j - k : ℕ) : ZMod p) * d = s + ((0 : ℕ) : ZMod p) * d := by
        simpa using this
      have := ap_inj hd (by omega) (Fact.out : p.Prime).pos h0
      omega
  have hcard := card_le_prime X
  refine isAP_of_eq_apSet hd hcard (a := s) ?_
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_apSet.mp hx
    by_contra hc
    have hsub : X ⊆ apSet s d i := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := exists_ap_index s hd y
      refine mem_apSet.mpr ⟨j, ?_, rfl⟩
      by_contra hji
      have := hdown j hj hy (j - i) (by omega)
      have e : j - (j - i) = i := by omega
      rw [e] at this
      exact hc this
    have := Finset.card_le_card hsub
    rw [card_apSet hd (by omega)] at this
    omega
  · rw [card_apSet hd hcard]

/-- If `|{0, d} + X| ≤ |X| + 1` for a proper nonempty set `X`, then `X` is a progression with
difference `d`. -/
theorem isAP_of_pair_add {d : ZMod p} (hd : d ≠ 0) {X : Finset (ZMod p)}
    (hne : X.Nonempty) (hlt : X.card < p)
    (h : (({0, d} : Finset (ZMod p)) + X).card ≤ X.card + 1) : IsAP d X := by
  classical
  have hu : X ≠ Finset.univ := by
    intro hc; rw [hc, Finset.card_univ, ZMod.card] at hlt; omega
  apply isAP_of_card_sdiff_le_one hd hne hu
  intro x hx y hy hxd hyd
  by_contra hxy
  have hsub : insert (x - d) (insert (y - d) X) ⊆
      (({0, d} : Finset (ZMod p)) + X).image (fun z => z - d) := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_insert] at hz
    rw [Finset.mem_image]
    rcases hz with rfl | rfl | hz
    · exact ⟨0 + x, Finset.add_mem_add (by simp) hx, by ring⟩
    · exact ⟨0 + y, Finset.add_mem_add (by simp) hy, by ring⟩
    · exact ⟨d + z, Finset.add_mem_add (by simp) hz, by ring⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ sub_left_injective,
    Finset.card_insert_of_notMem (by
      rw [Finset.mem_insert]; push Not
      exact ⟨fun e => hxy (sub_left_injective e), hxd⟩),
    Finset.card_insert_of_notMem hyd] at hc
  omega

theorem apSet_add_pair (a d : ZMod p) {n : ℕ} (hn : 1 ≤ n) :
    apSet a d n + ({0, d} : Finset (ZMod p)) = apSet a d (n + 1) := by
  classical
  ext x
  rw [Finset.mem_add, mem_apSet]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_apSet.mp hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨i, by omega, by ring⟩
    · exact ⟨i + 1, by omega, by push_cast; ring⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < n
    · exact ⟨_, mem_apSet.mpr ⟨i, h, rfl⟩, 0, by simp, by ring⟩
    · refine ⟨_, mem_apSet.mpr ⟨n - 1, by omega, rfl⟩, d, by simp, ?_⟩
      have : i = (n - 1) + 1 := by omega
      rw [this]; push_cast; ring

theorem apSet_add_apSet (a b d : ZMod p) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    apSet a d m + apSet b d n = apSet (a + b) d (m + n - 1) := by
  classical
  ext x
  rw [Finset.mem_add, mem_apSet]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_apSet.mp hy
    obtain ⟨j, hj, rfl⟩ := mem_apSet.mp hz
    exact ⟨i + j, by omega, by push_cast; ring⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases h : k < m
    · exact ⟨_, mem_apSet.mpr ⟨k, h, rfl⟩, _, mem_apSet.mpr ⟨0, by omega, rfl⟩, by
        push_cast; ring⟩
    · refine ⟨_, mem_apSet.mpr ⟨m - 1, by omega, rfl⟩, _,
        mem_apSet.mpr ⟨k - (m - 1), by omega, rfl⟩, ?_⟩
      have : k = (m - 1) + (k - (m - 1)) := by omega
      conv_rhs => rw [this]
      push_cast; ring

theorem apSet_compl {a d : ZMod p} (hd : d ≠ 0) {m : ℕ} (hm : m ≤ p) :
    (apSet a d m)ᶜ = apSet (a + (m : ZMod p) * d) d (p - m) := by
  classical
  ext x
  rw [Finset.mem_compl, mem_apSet, mem_apSet]
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := exists_ap_index a hd x
    have him : m ≤ i := by
      by_contra hc
      exact hx ⟨i, by omega, rfl⟩
    refine ⟨i - m, by omega, ?_⟩
    have : i = m + (i - m) := by omega
    conv_rhs => rw [this]
    push_cast; ring
  · rintro ⟨j, hj, rfl⟩ ⟨i, hi, h⟩
    have e : a + (i : ZMod p) * d = a + ((m + j : ℕ) : ZMod p) * d := by
      rw [h]; push_cast; ring
    have := ap_inj hd (by omega) (by omega) e
    omega

theorem neg_apSet (a d : ZMod p) {n : ℕ} (hn : 1 ≤ n) :
    -(apSet a d n) = apSet (-a - ((n - 1 : ℕ) : ZMod p) * d) d n := by
  classical
  ext x
  rw [Finset.mem_neg, mem_apSet]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_apSet.mp hy
    refine ⟨n - 1 - i, by omega, ?_⟩
    have : ((n - 1 : ℕ) : ZMod p) = ((n - 1 - i : ℕ) : ZMod p) + (i : ZMod p) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [this]; ring
  · rintro ⟨j, hj, rfl⟩
    refine ⟨_, mem_apSet.mpr ⟨n - 1 - j, by omega, rfl⟩, ?_⟩
    have : ((n - 1 : ℕ) : ZMod p) = ((n - 1 - j : ℕ) : ZMod p) + (j : ZMod p) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [this]; ring

theorem IsAP.neg {d : ZMod p} (hd : d ≠ 0) {X : Finset (ZMod p)} (hne : X.Nonempty)
    (h : IsAP d X) : IsAP d (-X) := by
  obtain ⟨a, ha⟩ := h
  have hX : X = apSet a d X.card := ha
  have h1 : 1 ≤ X.card := hne.card_pos
  exact isAP_of_eq_apSet hd (card_le_prime X) (by rw [← neg_apSet a d h1, ← hX])

/-- If `A` is a progression with difference `d` and `(A, B)` is a critical pair with
`|A + B| < p`, then `B` is a progression with difference `d`. -/
theorem isAP_right {d : ZMod p} (hd : d ≠ 0) {A B : Finset (ZMod p)} (hAP : IsAP d A)
    (hA : 2 ≤ A.card) (hB : B.Nonempty) (hcard : (A + B).card + 1 = A.card + B.card)
    (hlt : (A + B).card < p) : IsAP d B := by
  classical
  obtain ⟨a, ha⟩ := hAP
  have hA' : A = apSet a d (A.card - 1) + ({0, d} : Finset (ZMod p)) := by
    rw [apSet_add_pair a d (by omega)]
    have : A.card - 1 + 1 = A.card := by omega
    rw [this]; exact ha
  have hc1 : (apSet a d (A.card - 1)).card = A.card - 1 := card_apSet hd (by omega)
  have hsum : A + B = apSet a d (A.card - 1) + (({0, d} : Finset (ZMod p)) + B) := by
    conv_lhs => rw [hA']
    rw [add_assoc]
  have hne1 : (apSet a d (A.card - 1)).Nonempty := by
    rw [← Finset.card_pos, hc1]; omega
  have hne2 : (({0, d} : Finset (ZMod p)) + B).Nonempty := Finset.Nonempty.add (by simp) hB
  have cd := ZMod.cauchy_davenport (Fact.out : p.Prime) hne1 hne2
  rw [← hsum, hc1] at cd
  have hpos := hne2.card_pos
  apply isAP_of_pair_add hd hB (by omega)
  rcases min_le_iff.mp cd with h | h <;> omega

/-- If `A + B` is a progression with difference `d` and `(A, B)` is a critical pair with
`|A + B| ≤ p - 2`, then `A` and `B` are progressions with difference `d`. -/
theorem isAP_of_add {d : ZMod p} (hd : d ≠ 0) {A B : Finset (ZMod p)} (hAP : IsAP d (A + B))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hcard : (A + B).card + 1 = A.card + B.card)
    (hsmall : (A + B).card + 2 ≤ p) : IsAP d A ∧ IsAP d B := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s, hs⟩ := hAP
  have hS : A + B = apSet s d (A + B).card := hs
  set m := (A + B).card with hm
  set C := (A + B)ᶜ with hC
  have hCeq : C = apSet (s + (m : ZMod p) * d) d (p - m) := by
    rw [hC, hS, apSet_compl hd (by omega)]
  have hCcard : C.card = p - m := by rw [hCeq, card_apSet hd (by omega)]
  have hCAP : IsAP d C := isAP_of_eq_apSet hd (by omega) hCeq
  have hsub : C + (-A) ⊆ Bᶜ := by
    intro x hx
    obtain ⟨c, hc, y, hy, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a', ha', rfl⟩ := Finset.mem_neg.mp hy
    rw [Finset.mem_compl]
    intro hb
    rw [hC, Finset.mem_compl] at hc
    apply hc
    have : c = a' + (c + -a') := by ring
    rw [this]
    exact Finset.add_mem_add ha' hb
  have hle := Finset.card_le_card hsub
  have hBc := Finset.card_add_card_compl B
  rw [ZMod.card] at hBc
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hnA : (-A).card = A.card := Finset.card_neg A
  have cd := ZMod.cauchy_davenport (Fact.out : p.Prime) hCne hAne.neg
  rw [hnA, hCcard] at cd
  have hnegA : IsAP d (-A) := by
    apply isAP_right hd hCAP (by omega) hAne.neg
    · rw [hnA, hCcard]
      rcases min_le_iff.mp cd with h | h <;> omega
    · omega
  have hAAP : IsAP d A := by
    have := hnegA.neg hd hAne.neg
    rwa [neg_neg] at this
  exact ⟨hAAP, isAP_right hd hAAP hA hBne hcard (by omega)⟩

/-- Vosper's theorem, by strong induction on `|B|` (Dyson transform). -/
theorem vosper_aux : ∀ (n : ℕ) (A B : Finset (ZMod p)), B.card = n → 2 ≤ A.card → 2 ≤ B.card →
    (A + B).card + 1 = A.card + B.card → (A + B).card + 2 ≤ p →
    ∃ d : ZMod p, d ≠ 0 ∧ IsAP d A ∧ IsAP d B := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hA hB hcard hsmall
  have hp := (Fact.out : p.Prime)
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hB2 : B.card = 2
  · -- `B = {b, b + d}`: then `A ∪ (A + d)` has `|A| + 1` elements
    obtain ⟨b, b', hbb, rfl⟩ := Finset.card_eq_two.mp hB2
    have hd : b' - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbb)
    refine ⟨b' - b, hd, ?_⟩
    have hsub : (({0, b' - b} : Finset (ZMod p)) + A).image (fun z => z + b) ⊆ A + {b, b'} := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨u, hu, x, hx, rfl⟩ := Finset.mem_add.mp hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · have : (0 : ZMod p) + x + b = x + b := by ring
        rw [this]; exact Finset.add_mem_add hx (by simp)
      · have : b' - b + x + b = x + b' := by ring
        rw [this]; exact Finset.add_mem_add hx (by simp)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (add_left_injective b)] at hc
    have hAP : IsAP (b' - b) A := isAP_of_pair_add hd hAne (by omega) (by omega)
    exact ⟨hAP, isAP_right hd hAP hA hBne hcard (by omega)⟩
  · have hB3 : 3 ≤ B.card := by omega
    obtain ⟨b0, hb0⟩ := hBne
    by_cases hex : ∃ a ∈ A, 2 ≤ (B.filter (fun b => b + (a - b0) ∈ A)).card ∧
        (B.filter (fun b => b + (a - b0) ∈ A)).card < B.card
    · -- a transform with a strictly smaller second set of size at least two
      obtain ⟨a, ha, h2, hlt⟩ := hex
      set e := a - b0 with he
      set B' := B.filter (fun b => b + e ∈ A) with hB'
      set A' := A ∪ B.image (fun b => b + e) with hA'
      have hinter : A ∩ B.image (fun b => b + e) = B'.image (fun b => b + e) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_image, hB', Finset.mem_filter]
        constructor
        · rintro ⟨hx, b, hb, rfl⟩
          exact ⟨b, ⟨hb, hx⟩, rfl⟩
        · rintro ⟨b, ⟨hb, hx⟩, rfl⟩
          exact ⟨hx, b, hb, rfl⟩
      have hsum : A'.card + B'.card = A.card + B.card := by
        have := Finset.card_union_add_card_inter A (B.image (fun b => b + e))
        rw [hinter, Finset.card_image_of_injective _ (add_left_injective e),
          Finset.card_image_of_injective _ (add_left_injective e)] at this
        exact this
      have hsub : A' + B' ⊆ A + B := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
        rw [hB', Finset.mem_filter] at hy
        rw [hA', Finset.mem_union] at hx
        rcases hx with hx | hx
        · exact Finset.add_mem_add hx hy.1
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
          have : b + e + y = (y + e) + b := by ring
          rw [this]; exact Finset.add_mem_add hy.2 hb
      have hA'card : A.card ≤ A'.card := Finset.card_le_card Finset.subset_union_left
      have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
      have hB'ne : B'.Nonempty := Finset.card_pos.mp (by omega)
      have cd := ZMod.cauchy_davenport hp hA'ne hB'ne
      have hle := Finset.card_le_card hsub
      have hcard' : (A' + B').card + 1 = A'.card + B'.card := by
        rcases min_le_iff.mp cd with h | h <;> omega
      have heq : A' + B' = A + B := Finset.eq_of_subset_of_card_le hsub (by omega)
      obtain ⟨d, hd, ⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ :=
        ih B'.card (by omega) A' B' rfl (by omega) h2 hcard' (by omega)
      have hAB : A + B = apSet (a1 + b1) d (A'.card + B'.card - 1) := by
        rw [← heq, ← apSet_add_apSet a1 b1 d (by omega) (by omega)]
        unfold apSet
        rw [← ha1, ← hb1]
      have hAPsum : IsAP d (A + B) := isAP_of_eq_apSet hd (by omega) hAB
      exact ⟨d, hd, isAP_of_add hd hAPsum hA hB hcard hsmall⟩
    · -- otherwise every transform has second set `{b₀}` or `B`, which is impossible
      exfalso
      push Not at hex
      set X := A.filter (fun a => ∀ b ∈ B, b + (a - b0) ∈ A) with hX
      set Y := A.filter (fun a => ∀ b ∈ B, b ≠ b0 → b + (a - b0) ∉ A) with hY
      have hcover : A ⊆ X ∪ Y := by
        intro a ha
        rw [Finset.mem_union, hX, hY, Finset.mem_filter, Finset.mem_filter]
        by_cases hx : ∀ b ∈ B, b + (a - b0) ∈ A
        · exact Or.inl ⟨ha, hx⟩
        · right
          refine ⟨ha, ?_⟩
          have hb0mem : b0 ∈ B.filter (fun b => b + (a - b0) ∈ A) := by
            rw [Finset.mem_filter]
            exact ⟨hb0, by simpa using ha⟩
          have hlt : (B.filter (fun b => b + (a - b0) ∈ A)).card < B.card := by
            apply Finset.card_lt_card
            refine (Finset.filter_subset _ _).ssubset_of_ne (fun heq => hx ?_)
            intro b hb
            rw [← heq] at hb
            exact (Finset.mem_filter.mp hb).2
          have h1 : (B.filter (fun b => b + (a - b0) ∈ A)).card ≤ 1 := by
            by_contra hc
            have := hex a ha (by omega)
            omega
          intro b hb hbne hmem
          have hbmem : b ∈ B.filter (fun b => b + (a - b0) ∈ A) :=
            Finset.mem_filter.mpr ⟨hb, hmem⟩
          exact hbne (Finset.card_le_one.mp h1 b hbmem b0 hb0mem)
      have hXY : A.card ≤ X.card + Y.card :=
        (Finset.card_le_card hcover).trans (Finset.card_union_le X Y)
      have hBstar : (B.erase b0).card = B.card - 1 := Finset.card_erase_of_mem hb0
      have hBsne : (B.erase b0).Nonempty := Finset.card_pos.mp (by omega)
      have himg : A.image (fun x => x + b0) ⊆ A + B := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.add_mem_add hx hb0
      have himgc : (A.image (fun x => x + b0)).card = A.card :=
        Finset.card_image_of_injective _ (add_left_injective b0)
      have hY1 : Y.card ≤ 1 := by
        by_contra hc
        have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
        have hsub : Y + B.erase b0 ⊆ (A + B) \ A.image (fun x => x + b0) := by
          intro z hz
          obtain ⟨y, hy, b, hb, rfl⟩ := Finset.mem_add.mp hz
          rw [hY, Finset.mem_filter] at hy
          rw [Finset.mem_erase] at hb
          rw [Finset.mem_sdiff]
          refine ⟨Finset.add_mem_add hy.1 hb.2, fun hmem => ?_⟩
          obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
          apply hy.2 b hb.2 hb.1
          have : b + (y - b0) = x := by linear_combination -hxe
          rw [this]; exact hx
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset himg, himgc] at hle
        have cd := ZMod.cauchy_davenport hp hYne hBsne
        rcases min_le_iff.mp cd with h | h <;> omega
      have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
      have hsub : X + B ⊆ A.image (fun x => x + b0) := by
        intro z hz
        obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_add.mp hz
        rw [hX, Finset.mem_filter] at hx
        exact Finset.mem_image.mpr ⟨b + (x - b0), hx.2 b hb, by ring⟩
      have hle := Finset.card_le_card hsub
      rw [himgc] at hle
      have cd := ZMod.cauchy_davenport hp hXne ⟨b0, hb0⟩
      rcases min_le_iff.mp cd with h | h <;> omega

/-- Vosper's theorem: if `|A|, |B| ≥ 2` and `|A + B| = |A| + |B| - 1 ≤ p - 2`, then `A` and `B`
are arithmetic progressions with a common nonzero difference. -/
theorem vosper (A B : Finset (ZMod p)) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hcard : (A + B).card + 1 = A.card + B.card) (hsmall : (A + B).card + 2 ≤ p) :
    ∃ d : ZMod p, d ≠ 0 ∧ IsAP d A ∧ IsAP d B :=
  vosper_aux B.card A B rfl hA hB hcard hsmall

/-- PUBLISHED INPUT 2′.  Conjecture 1.2 for excess `r = 0` only (pair form), as asserted in
arXiv:2402.15028v1, p. 6: "Conjecture 1.2 is true without restriction for r = 0". -/
def KnownExcessZero (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B : Finset (ZMod p), Hyp A B → excess A B = 0 → Concl A B

/-- The case `r = -1` of Conjecture 1.2 follows from Vosper's theorem, so the input
`KnownSmallExcess` reduces to its `r = 0` part. -/
theorem knownSmallExcess_of_excessZero (K0 : KnownExcessZero p) : KnownSmallExcess p := by
  classical
  intro A B hyp hr
  have hyp' := hyp
  obtain ⟨hA, hB, hne, hle, h1, h2⟩ := hyp
  have hp := (Fact.out : p.Prime)
  have cd := ZMod.cauchy_davenport hp hA hB
  have hltp : (A + B).card < p := by
    have h1 := card_le_prime (A + B)
    have h2 : (A + B).card ≠ p := fun h =>
      hne ((Finset.card_eq_iff_eq_univ _).mp (by rw [h, ZMod.card]))
    omega
  have hApos := hA.card_pos
  have hBpos := hB.card_pos
  have hge : (A + B).card + 1 ≥ A.card + B.card := by
    rcases min_le_iff.mp cd with h | h <;> omega
  have hdB := delta_nonneg (excess A B) B A (negCompl A B)
  have hdC := delta_nonneg (excess A B) (negCompl A B) A B
  have hex : excess A B = ((A + B).card : ℤ) - A.card - B.card := rfl
  by_cases h0 : excess A B = 0
  · exact K0 A B hyp' h0
  have hr1 : excess A B = -1 := by omega
  rw [hr1] at h1 h2 hdB hdC
  have hcard : (A + B).card + 1 = A.card + B.card := by omega
  obtain ⟨d, hd, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := vosper A B (by omega) (by omega) hcard (by omega)
  have hAeq : A = apSet a0 d A.card := ha0
  have hBeq : B = apSet b0 d B.card := hb0
  have hsum : A + B = apSet (a0 + b0) d (A.card + B.card - 1) := by
    rw [← apSet_add_apSet a0 b0 d (by omega) (by omega), ← hAeq, ← hBeq]
  have hC : negCompl A B = -(apSet (a0 + b0 + ((A.card + B.card - 1 : ℕ) : ZMod p) * d) d
      (p - (A.card + B.card - 1))) := by
    unfold negCompl
    rw [hsum, apSet_compl hd (by omega), Finset.image_neg_eq_neg]
  rw [neg_apSet _ _ (by omega)] at hC
  have hCcard := card_negCompl A B
  unfold Concl
  rw [hr1]
  refine ⟨d, hd, ⟨a0, A.card, by omega, hAeq.subset⟩, ⟨b0, B.card, by omega, hBeq.subset⟩,
    ⟨_, p - (A.card + B.card - 1), by omega, hC.subset⟩⟩

end LowDensityLib

#print axioms LowDensityLib.vosper
#print axioms LowDensityLib.knownSmallExcess_of_excessZero
