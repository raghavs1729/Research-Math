import P.Bridge.FiniteStatements

/-!
# TORUS, part 2: a set with at most two runs is a union of two progressions

`two_runs_decomp`: a set `X ⊆ ℤ/p` with `4 ≤ |X| < p` and at most two `1`-runs is
`{s + i : i < u} ∪ {s + t + j : j < v}` with `v ≤ u`, `1 ≤ v`, `2 ≤ u`, `u + v = |X|` (the normalization
of w9-torus.tex: two runs, the longer first; one run split in halves).
-/

open Finset

namespace BridgePlan.Finite.Torus

variable {p : ℕ} [Fact p.Prime]

/-- The progression `{s, s + 1, …, s + ℓ − 1}`. -/
def Ivl (s : ZMod p) (ℓ : ℕ) : Finset (ZMod p) := (range ℓ).image (fun i : ℕ => s + (i : ZMod p))

theorem mem_Ivl {s a : ZMod p} {ℓ : ℕ} : a ∈ Ivl s ℓ ↔ ∃ i < ℓ, a = s + i := by
  unfold Ivl
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem card_Ivl (s : ZMod p) {ℓ : ℕ} (h : ℓ ≤ p) : (Ivl s ℓ).card = ℓ := by
  unfold Ivl
  rw [card_image_of_injOn, card_range]
  intro i hi j hj e
  simp only [coe_range, Set.mem_Iio] at hi hj
  have : (i : ZMod p) = j := add_left_cancel e
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem exists_out {X : Finset (ZMod p)} (h : X.card < p) : ∃ y, y ∉ X := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have : X = univ := eq_univ_of_forall hc
  rw [this, card_univ, ZMod.card] at h
  omega

theorem back_walk {X : Finset (ZMod p)} (hlt : X.card < p) {x : ZMod p} (hx : x ∈ X) :
    ∃ k : ℕ, x - k ∈ X ∧ x - k - 1 ∉ X ∧ ∀ j ≤ k, x - (j : ZMod p) ∈ X := by
  classical
  obtain ⟨y, hy⟩ := exists_out hlt
  have hex : ∃ k : ℕ, x - ((k + 1 : ℕ) : ZMod p) ∉ X := by
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    have hv : (x - y).val ≠ 0 := by rw [Ne, ZMod.val_eq_zero]; exact sub_ne_zero.2 hxy
    refine ⟨(x - y).val - 1, ?_⟩
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hv), ZMod.natCast_zmod_val]
    simpa using hy
  have hk : x - ((Nat.find hex + 1 : ℕ) : ZMod p) ∉ X := Nat.find_spec hex
  have hj : ∀ j ≤ Nat.find hex, x - (j : ZMod p) ∈ X := by
    intro j hjk
    rcases j with _ | j
    · simpa using hx
    · have := Nat.find_min hex (show j < Nat.find hex by omega)
      simpa using this
  refine ⟨Nat.find hex, hj _ le_rfl, ?_, hj⟩
  have : x - ((Nat.find hex : ℕ) : ZMod p) - 1 = x - ((Nat.find hex + 1 : ℕ) : ZMod p) := by
    push_cast; ring
  rw [this]; exact hk

theorem fwd_len {X : Finset (ZMod p)} (hlt : X.card < p) (s : ZMod p) :
    ∃ ℓ : ℕ, s + (ℓ : ZMod p) ∉ X ∧ ∀ i < ℓ, s + (i : ZMod p) ∈ X := by
  classical
  obtain ⟨y, hy⟩ := exists_out hlt
  have hex : ∃ ℓ : ℕ, s + (ℓ : ZMod p) ∉ X :=
    ⟨(y - s).val, by rw [ZMod.natCast_zmod_val]; simpa using hy⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => by simpa using Nat.find_min hex hi⟩

theorem split_form (X : Finset (ZMod p)) (s1 s2 : ZMod p) (l1 l2 : ℕ) (h21 : l2 ≤ l1) (h1 : 1 ≤ l2)
    (h4 : 4 ≤ l1 + l2) (hX : ∀ a, a ∈ X ↔ a ∈ Ivl s1 l1 ∨ a ∈ Ivl s2 l2) (hc : X.card = l1 + l2) :
    ∃ (s t : ZMod p) (u v : ℕ), v ≤ u ∧ 1 ≤ v ∧ 2 ≤ u ∧ u + v = X.card ∧
      ∀ a, a ∈ X ↔ (∃ i < u, a = s + i) ∨ (∃ j < v, a = s + (t + j)) := by
  refine ⟨s1, s2 - s1, l1, l2, h21, h1, by omega, hc.symm, fun a => ?_⟩
  rw [hX, mem_Ivl, mem_Ivl]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, by ring⟩
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, by ring⟩

/-- **Normalization of w9-torus.tex.** -/
theorem two_runs_decomp {X : Finset (ZMod p)} (hlt : X.card < p) (h4 : 4 ≤ X.card)
    (hr : BridgePlan.runs X 1 ≤ 2) : ∃ (s t : ZMod p) (u v : ℕ), v ≤ u ∧ 1 ≤ v ∧ 2 ≤ u ∧
      u + v = X.card ∧ ∀ a, a ∈ X ↔ (∃ i < u, a = s + i) ∨ (∃ j < v, a = s + (t + j)) := by
  classical
  have hSt2 : (X.filter (fun x => x - 1 ∉ X)).card ≤ 2 := hr
  choose ℓ hℓ1 hℓ2 using fwd_len hlt
  have cover : ∀ x ∈ X, ∃ s ∈ X.filter (fun x => x - 1 ∉ X), ∃ i < ℓ s, x = s + i := by
    intro x hx
    obtain ⟨k, hk1, hk2, hk3⟩ := back_walk hlt hx
    refine ⟨x - k, mem_filter.2 ⟨hk1, hk2⟩, k, ?_, by ring⟩
    by_contra hc
    simp only [not_lt] at hc
    have := hk3 (k - ℓ (x - k)) (by omega)
    apply hℓ1 (x - k)
    have e : x - (k : ZMod p) + (ℓ (x - k) : ZMod p) = x - ((k - ℓ (x - k) : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hc]; ring
    rw [e]; exact this
  have hle : ∀ s, ℓ s ≤ p := by
    intro s
    by_contra hc
    simp only [not_le] at hc
    have h1 : Ivl s p ⊆ X := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := mem_Ivl.1 ha; exact hℓ2 s i (by omega)
    have := card_le_card h1
    rw [card_Ivl s le_rfl] at this
    omega
  have sub : ∀ s, Ivl s (ℓ s) ⊆ X := fun s a ha => by
    obtain ⟨i, hi, rfl⟩ := mem_Ivl.1 ha; exact hℓ2 s i hi
  have disj : ∀ s1 ∈ X.filter (fun x => x - 1 ∉ X), ∀ s2 ∈ X.filter (fun x => x - 1 ∉ X),
      s1 ≠ s2 → Disjoint (Ivl s1 (ℓ s1)) (Ivl s2 (ℓ s2)) := by
    have g : ∀ {s s' : ZMod p} {i j : ℕ}, s' ∈ X.filter (fun x => x - 1 ∉ X) → i < ℓ s → j ≤ i →
        s + i = s' + j → s ≠ s' → False := by
      intro s s' i j hs' hi hji e hne
      have hs'' := (mem_filter.1 hs').2
      rcases Nat.lt_or_ge j i with h | h
      · apply hs''
        have : s' - 1 = s + ((i - j - 1 : ℕ) : ZMod p) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub h.le]
          push_cast
          linear_combination -e
        rw [this]; exact hℓ2 s _ (by omega)
      · have : i = j := by omega
        subst this
        exact hne (add_right_cancel e)
    intro s1 h1 s2 h2 hne
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := mem_Ivl.1 ha
    obtain ⟨j, hj, e⟩ := mem_Ivl.1 hb
    rcases le_total j i with h | h
    · exact g h2 hi h e hne
    · exact g h1 hj h e.symm hne.symm
  obtain ⟨x0, hx0⟩ : X.Nonempty := by rw [← card_pos]; omega
  obtain ⟨s0, hs0, -⟩ := cover x0 hx0
  have hpos : 0 < (X.filter (fun x => x - 1 ∉ X)).card := card_pos.2 ⟨s0, hs0⟩
  rcases (show (X.filter (fun x => x - 1 ∉ X)).card = 1 ∨
      (X.filter (fun x => x - 1 ∉ X)).card = 2 by omega) with hc | hc
  · obtain ⟨s1, hs1⟩ := card_eq_one.1 hc
    have hX : X = Ivl s1 (ℓ s1) := by
      apply Subset.antisymm _ (sub s1)
      intro a ha
      obtain ⟨s, hs, i, hi, rfl⟩ := cover a ha
      rw [hs1, mem_singleton] at hs
      subst hs
      exact mem_Ivl.2 ⟨i, hi, rfl⟩
    have hcard : X.card = ℓ s1 := by rw [hX]; exact card_Ivl s1 (hle s1)
    refine split_form X s1 (s1 + ((ℓ s1 - ℓ s1 / 2 : ℕ) : ZMod p)) (ℓ s1 - ℓ s1 / 2) (ℓ s1 / 2)
      (by omega) (by omega) (by omega) (fun a => ?_) (by omega)
    rw [hX, mem_Ivl, mem_Ivl, mem_Ivl]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (ℓ s1 - ℓ s1 / 2) with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · refine Or.inr ⟨i - (ℓ s1 - ℓ s1 / 2), by omega, ?_⟩
        rw [Nat.cast_sub h]; ring
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · refine ⟨(ℓ s1 - ℓ s1 / 2) + j, by omega, ?_⟩
        push_cast; ring
  · obtain ⟨s1, s2, hne, hs12⟩ := card_eq_two.1 hc
    have m1 : s1 ∈ X.filter (fun x => x - 1 ∉ X) := by rw [hs12]; simp
    have m2 : s2 ∈ X.filter (fun x => x - 1 ∉ X) := by rw [hs12]; simp
    have hX : X = Ivl s1 (ℓ s1) ∪ Ivl s2 (ℓ s2) := by
      apply Subset.antisymm _ (union_subset (sub s1) (sub s2))
      intro a ha
      obtain ⟨s, hs, i, hi, rfl⟩ := cover a ha
      rw [hs12, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact mem_union_left _ (mem_Ivl.2 ⟨i, hi, rfl⟩)
      · exact mem_union_right _ (mem_Ivl.2 ⟨i, hi, rfl⟩)
    have hcard : X.card = ℓ s1 + ℓ s2 := by
      rw [hX, card_union_of_disjoint (disj s1 m1 s2 m2 hne), card_Ivl s1 (hle s1),
        card_Ivl s2 (hle s2)]
    have p1 : 1 ≤ ℓ s1 := by
      by_contra h0
      have : ℓ s1 = 0 := by omega
      apply hℓ1 s1; rw [this]; simpa using (mem_filter.1 m1).1
    have p2 : 1 ≤ ℓ s2 := by
      by_contra h0
      have : ℓ s2 = 0 := by omega
      apply hℓ1 s2; rw [this]; simpa using (mem_filter.1 m2).1
    rcases le_total (ℓ s2) (ℓ s1) with h | h
    · exact split_form X s1 s2 (ℓ s1) (ℓ s2) h p2 (by omega)
        (fun a => by rw [hX, mem_union]) hcard
    · exact split_form X s2 s1 (ℓ s2) (ℓ s1) h p1 (by omega)
        (fun a => by rw [hX, mem_union, or_comm]) (by omega)

end BridgePlan.Finite.Torus
