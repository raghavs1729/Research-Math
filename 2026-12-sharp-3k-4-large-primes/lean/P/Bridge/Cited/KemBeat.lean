import P.Bridge.Cited.KemTrio
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Towards `KemCore`: beat stability (Boothby–DeVos–Montejano, Lemmas 5.2 and 5.3)

* `quasi_sum` (BDM Lemma 5.2, first part): if `(A, B)` is critical and `H` is the smallest subgroup with
  `A` inside one `H`-coset, then at most one `H`-coset meeting `A + B` is not contained in `A + B`.
* `beat` (BDM Lemma 5.3, first-step form): in a maximal critical trio, if `A` lies in a coset of a proper
  subgroup, then for `H = ⟨A − A⟩` (proper) `A` lies in one `H`-coset and `B`, `C` are `H`-quasi-stable
  (full outside one `H`-coset each). This is the "beat" alternative of Kemperman's theorem.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.Trio

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `X` is `H`-quasi-stable: full over every `H`-coset it meets except that of `x0`. -/
def QStab (H : AddSubgroup G) (X : Finset G) : Prop :=
  ∃ x0, ∀ x ∈ X, x - x0 ∉ H → ∀ h ∈ H, x + h ∈ X

/-- `X` lies in one `H`-coset. -/
def InCoset (H : AddSubgroup G) (X : Finset G) : Prop := ∃ x0, ∀ x ∈ X, x - x0 ∈ H

set_option maxHeartbeats 800000 in
/-- **BDM Lemma 5.2** (first part). -/
theorem quasi_sum {A B : Finset G} {H : AddSubgroup G} (hA : A.Nonempty)
    (hAH : ∀ a ∈ A, ∀ a' ∈ A, a' - a ∈ H)
    (hmin : ∀ K : AddSubgroup G, (∀ a ∈ A, ∀ a' ∈ A, a' - a ∈ K) → H ≤ K)
    (hcr : (A + B).card < A.card + B.card) {a0 : G} (ha0 : a0 ∈ A) :
    ∀ b1 ∈ B, ∀ b2 ∈ B, b2 - b1 ∉ H →
      (∀ h ∈ H, a0 + b1 + h ∈ A + B) ∨ (∀ h ∈ H, a0 + b2 + h ∈ A + B) := by
  classical
  intro b1 hb1 b2 hb2 hne
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨h1, hh1, hn1⟩, ⟨h2, hh2, hn2⟩⟩ := hcon
  set π := QuotientAddGroup.mk' H
  set Bj : G ⧸ H → Finset G := fun j => B.filter (fun b => π b = j)
  have hπA : ∀ a ∈ A, π a = π a0 := fun a ha => by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
    have := hAH a0 ha0 a ha
    rw [show -a + a0 = -(a - a0) by abel]; exact H.neg_mem this
  -- a partial class gains `|A|/2`
  have hpart : ∀ b ∈ B, ∀ h ∈ H, a0 + b + h ∉ A + B →
      A.card + 2 * (Bj (π b)).card ≤ 2 * (A + Bj (π b)).card := by
    intro b hb h hh hnot
    have hbj : b ∈ Bj (π b) := mem_filter.2 ⟨hb, rfl⟩
    apply half_bound hA ⟨b, hbj⟩
    by_contra hall; push Not at hall
    have hne' : (A + Bj (π b)).Nonempty := hA.add ⟨b, hbj⟩
    have hle := hmin ((A + Bj (π b)).addStabSubgroup hne') (fun a ha a' ha' => by
      rw [mem_addStabSubgroup]; exact hall a ha a' ha')
    have hhK : h ∈ (A + Bj (π b)).addStab := (mem_addStabSubgroup hne').1 (hle hh)
    apply hnot
    have := (mem_addStab' hne').1 hhK (a0 + b) (add_mem_add ha0 hbj)
    rw [add_comm h (a0 + b)] at this
    exact add_subset_add_left (filter_subset _ _) this
  -- decomposition of `A + B` and `B` over the classes of `B`
  have hdecomp : A + B = (B.image π).biUnion (fun j => A + Bj j) := by
    ext x
    simp only [mem_biUnion, mem_image]
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hx
      exact ⟨π b, ⟨b, hb, rfl⟩, add_mem_add ha (mem_filter.2 ⟨hb, rfl⟩)⟩
    · rintro ⟨j, -, hx⟩
      exact add_subset_add_left (filter_subset _ _) hx
  have hdisj : (B.image π : Set (G ⧸ H)).PairwiseDisjoint (fun j => A + Bj j) := by
    intro j _ j' _ hjj'
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hx
    obtain ⟨a', ha', b', hb', e⟩ := mem_add.1 hx'
    obtain ⟨-, hbj⟩ := mem_filter.1 hb
    obtain ⟨-, hbj'⟩ := mem_filter.1 hb'
    apply hjj'
    rw [← hbj, ← hbj']
    have := congrArg π e
    rw [map_add, map_add, hπA a ha, hπA a' ha'] at this
    exact (add_left_cancel this).symm
  have hcardS : (A + B).card = ∑ j ∈ B.image π, (A + Bj j).card := by
    rw [hdecomp, card_biUnion hdisj]
  have hcardB : B.card = ∑ j ∈ B.image π, (Bj j).card := card_eq_sum_card_image π B
  have hj12 : π b1 ≠ π b2 := by
    intro e
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at e
    apply hne
    rw [show b2 - b1 = -b1 + b2 by abel]; exact e
  have hmem1 : π b1 ∈ B.image π := mem_image_of_mem _ hb1
  have hmem2 : π b2 ∈ B.image π := mem_image_of_mem _ hb2
  have hp1 := hpart b1 hb1 h1 hh1 hn1
  have hp2 := hpart b2 hb2 h2 hh2 hn2
  have hpt : ∀ j ∈ B.image π, 2 * (Bj j).card + (if j = π b1 then A.card else 0) +
      (if j = π b2 then A.card else 0) ≤ 2 * (A + Bj j).card := by
    intro j hj
    have hbase : (Bj j).card ≤ (A + Bj j).card := by
      have := card_le_card (show a0 +ᵥ Bj j ⊆ A + Bj j from fun x hx => by
        obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 hx; exact add_mem_add ha0 hb)
      rwa [card_vadd_finset] at this
    by_cases e1 : j = π b1
    · subst e1; rw [if_pos rfl, if_neg hj12]; omega
    · by_cases e2 : j = π b2
      · subst e2; rw [if_neg e1, if_pos rfl]; omega
      · rw [if_neg e1, if_neg e2]; omega
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' _ _ (fun _ => A.card),
    sum_ite_eq' _ _ (fun _ => A.card), if_pos hmem1, if_pos hmem2, ← mul_sum, ← mul_sum,
    ← hcardS, ← hcardB] at hsum
  omega

/-- The smallest subgroup with `A` inside one coset: `⟨A − A⟩`. -/
def clo (A : Finset G) : AddSubgroup G :=
  AddSubgroup.closure {d | ∃ a ∈ A, ∃ a' ∈ A, d = a' - a}

theorem sub_mem_clo {A : Finset G} {a a' : G} (ha : a ∈ A) (ha' : a' ∈ A) : a' - a ∈ clo A :=
  AddSubgroup.subset_closure ⟨a, ha, a', ha', rfl⟩

theorem clo_le {A : Finset G} {K : AddSubgroup G} (h : ∀ a ∈ A, ∀ a' ∈ A, a' - a ∈ K) :
    clo A ≤ K := by
  rw [clo, AddSubgroup.closure_le]
  rintro _ ⟨a, ha, a', ha', rfl⟩; exact h a ha a' ha'

set_option maxHeartbeats 1600000 in
/-- **BDM Lemma 5.3** (beat stability), first-step form. -/
theorem beat {A B C : Finset G} (hM : IsMax A B C) (hd : 0 < defi A B C) (hA : A.Nonempty)
    {K : AddSubgroup G} (hK : K ≠ ⊤) (hAK : ∀ a ∈ A, ∀ a' ∈ A, a' - a ∈ K) :
    ∃ H : AddSubgroup G, H ≠ ⊤ ∧ InCoset H A ∧ QStab H B ∧ QStab H C := by
  classical
  set H := clo A
  have hHK : H ≤ K := clo_le hAK
  obtain ⟨a0, ha0⟩ := hA
  obtain ⟨hC, hA', hB'⟩ := hM
  have hCc : (C.card : ℤ) = Fintype.card G - (A + B).card := by rw [hC]; exact card_compl_neg _
  have hcr : (A + B).card < A.card + B.card := by
    unfold defi at hd; rw [hCc] at hd; omega
  have hq := quasi_sum (H := H) ⟨a0, ha0⟩ (fun a ha a' ha' => sub_mem_clo ha ha')
    (fun K' hK' => clo_le hK') hcr ha0
  -- a full class of `A + B` gives a full class of `B`
  have hfullB : ∀ b ∈ B, (∀ h ∈ H, a0 + b + h ∈ A + B) → ∀ h ∈ H, b + h ∈ B := by
    intro b hb hfull h hh
    rw [hB', mem_compl]
    intro hmem
    obtain ⟨a, ha, c, hc, e⟩ := mem_neg_add.1 hmem
    have hs : a + b + h ∈ A + B := by
      have := hfull (h + (a - a0)) (H.add_mem hh (sub_mem_clo ha0 ha))
      rwa [show a0 + b + (h + (a - a0)) = a + b + h by abel] at this
    obtain ⟨a', ha', b', hb', es⟩ := mem_add.1 hs
    rw [hC, mem_compl] at hc
    exact hc (mem_neg_add.2 ⟨a', ha', b', hb', by rw [es, ← e]; abel⟩)
  -- the representative of the partial class (if any)
  obtain ⟨b1, hb1⟩ : ∃ b1 : G, ∀ b ∈ B, b - b1 ∉ H →
      ∀ h ∈ H, a0 + b + h ∈ A + B := by
    by_cases hall : ∀ b ∈ B, ∀ h ∈ H, a0 + b + h ∈ A + B
    · exact ⟨0, fun b hb _ => hall b hb⟩
    · push Not at hall
      obtain ⟨b1, hb1, h1, hh1, hn1⟩ := hall
      refine ⟨b1, fun b hb hbne => ?_⟩
      rcases hq b1 hb1 b hb hbne with h | h
      · exact absurd (h h1 hh1) hn1
      · exact h
  refine ⟨H, fun hT => hK (top_le_iff.1 (hT ▸ hHK)), ⟨a0, fun a ha => sub_mem_clo ha0 ha⟩,
    ⟨b1, fun b hb hbne => hfullB b hb (hb1 b hb hbne)⟩, ⟨-(a0 + b1), ?_⟩⟩
  intro c hc hcne h hh
  rw [hC, mem_compl]
  intro hmem
  obtain ⟨a, ha, b, hb, e⟩ := mem_neg_add.1 hmem
  by_cases hbH : b - b1 ∈ H
  · apply hcne
    have : c - -(a0 + b1) = -(h + (a - a0) + (b - b1)) := by
      rw [show c = -(a + b + h) by rw [← sub_eq_zero, sub_neg_eq_add, add_comm c]; rw [← e]; abel]
      abel
    rw [this]
    exact H.neg_mem (H.add_mem (H.add_mem hh (sub_mem_clo ha0 ha)) hbH)
  · have hs : a + b + h ∈ A + B := by
      have := hb1 b hb hbH (h + (a - a0)) (H.add_mem hh (sub_mem_clo ha0 ha))
      rwa [show a0 + b + (h + (a - a0)) = a + b + h by abel] at this
    obtain ⟨a', ha', b', hb', es⟩ := mem_add.1 hs
    have hc' := hc
    rw [hC, mem_compl] at hc'
    exact hc' (mem_neg_add.2 ⟨a', ha', b', hb', by rw [es, ← e]; abel⟩)

end BridgePlan.Cited.Trio
