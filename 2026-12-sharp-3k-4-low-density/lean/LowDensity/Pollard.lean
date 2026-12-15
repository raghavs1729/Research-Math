/-
Pollard-type counting bound without truncation (step S13 of PROOF-OUTLINE).
Published: J. M. Pollard, "A generalisation of the theorem of Cauchy and Davenport",
J. London Math. Soc. (2) 8 (1974).  Reproved in the working note COVARIANCE, display (2).
-/
import Mathlib

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Number of representations `z = u + v` with `u ∈ U`, `v ∈ V`. -/
def repCount (U V : Finset (ZMod p)) (z : ZMod p) : ℕ :=
  ((U ×ˢ V).filter (fun uv => uv.1 + uv.2 = z)).card

theorem repCount_eq_sum (U V : Finset (ZMod p)) (z : ZMod p) :
    repCount U V z = ∑ u ∈ U, ∑ v ∈ V, if u + v = z then 1 else 0 := by
  unfold repCount
  rw [Finset.card_filter, Finset.sum_product]

theorem repCount_comm (U V : Finset (ZMod p)) (z : ZMod p) :
    repCount U V z = repCount V U z := by
  rw [repCount_eq_sum, repCount_eq_sum, Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [add_comm]

theorem repCount_union_left {A A' : Finset (ZMod p)} (h : Disjoint A A')
    (B : Finset (ZMod p)) (z : ZMod p) :
    repCount (A ∪ A') B z = repCount A B z + repCount A' B z := by
  simp only [repCount_eq_sum]
  rw [Finset.sum_union h]

theorem repCount_union_right {B B' : Finset (ZMod p)} (h : Disjoint B B')
    (A : Finset (ZMod p)) (z : ZMod p) :
    repCount A (B ∪ B') z = repCount A B z + repCount A B' z := by
  rw [repCount_comm, repCount_union_left h, repCount_comm B, repCount_comm B']

theorem sum_repCount (U V : Finset (ZMod p)) :
    ∑ z : ZMod p, repCount U V z = U.card * V.card := by
  unfold repCount
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

theorem repCount_le_right (U V : Finset (ZMod p)) (z : ZMod p) :
    repCount U V z ≤ V.card := by
  unfold repCount
  apply card_le_card_of_injOn Prod.snd
  · intro x hx
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hx
    exact hx.1.2
  · intro x hx y hy hxy
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hx hy
    have h2 : x.2 = y.2 := hxy
    have h1 : x.1 = y.1 := by
      have := hx.2.trans hy.2.symm
      rw [h2] at this
      exact add_right_cancel this
    exact Prod.ext h1 h2

theorem repCount_decomp3 {I P Q : Finset (ZMod p)} (hIP : Disjoint I P) (hIQ : Disjoint I Q)
    (hPQ : Disjoint P Q) (z : ZMod p) :
    repCount (I ∪ P) (I ∪ Q) z = repCount ((I ∪ P) ∪ Q) I z + repCount P Q z := by
  have hJ : Disjoint (I ∪ P) Q := disjoint_union_left.mpr ⟨hIQ, hPQ⟩
  rw [repCount_union_left hIP, repCount_union_right hIQ, repCount_union_right hIQ,
    repCount_union_left hJ, repCount_union_left hIP, repCount_comm Q I]
  omega

theorem repCount_decomp (U V : Finset (ZMod p)) (z : ZMod p) :
    repCount U V z = repCount (U ∪ V) (U ∩ V) z + repCount (U \ V) (V \ U) z := by
  have hU : (U ∩ V) ∪ (U \ V) = U := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hV : (U ∩ V) ∪ (V \ U) = V := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hJ : ((U ∩ V) ∪ (U \ V)) ∪ (V \ U) = U ∪ V := by rw [hU]; ext x; simp only [mem_union, mem_sdiff]; tauto
  have h := repCount_decomp3 (I := U ∩ V) (P := U \ V) (Q := V \ U)
    (by rw [disjoint_left]; intro x; simp only [mem_inter, mem_sdiff]; tauto)
    (by rw [disjoint_left]; intro x; simp only [mem_inter, mem_sdiff]; tauto)
    (by rw [disjoint_left]; intro x; simp only [mem_sdiff]; tauto) z
  rw [hJ] at h
  rw [hU, hV] at h
  exact h

theorem repCount_translate (U V : Finset (ZMod p)) (t z : ZMod p) :
    repCount U (V.image (· + t)) z = repCount U V (z - t) := by
  simp only [repCount_eq_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_image (fun a _ b _ h => add_right_cancel h)]
  refine sum_congr rfl fun v _ => ?_
  simp only [eq_sub_iff_add_eq, add_assoc]

theorem exists_translate (U V : Finset (ZMod p)) (hU : U.Nonempty) (hUp : U.card < p)
    (hV : 2 ≤ V.card) :
    ∃ t, (U ∩ V.image (· + t)).Nonempty ∧ ¬ V.image (· + t) ⊆ U := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, v', hv', hne⟩ := Finset.one_lt_card.mp hV
  have hd : ∀ u ∈ U, u + (v' - v) ∈ U := by
    intro u hu
    have h := hcon (u - v) ⟨u, mem_inter.mpr ⟨hu, mem_image.mpr ⟨v, hv, by ring⟩⟩⟩
    have h2 : v' + (u - v) ∈ V.image (· + (u - v)) := mem_image.mpr ⟨v', hv', rfl⟩
    have h3 := h h2
    convert h3 using 1
    ring
  obtain ⟨u0, hu0⟩ := hU
  have hk : ∀ k : ℕ, u0 + (k : ZMod p) * (v' - v) ∈ U := by
    intro k
    induction k with
    | zero => simpa using hu0
    | succ k ih =>
      have h := hd _ ih
      convert h using 1
      push_cast
      ring
  have huniv : U = univ := by
    apply eq_univ_of_forall
    intro x
    have hdne : v' - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h := hk ((x - u0) / (v' - v)).val
    rw [ZMod.natCast_zmod_val] at h
    convert h using 1
    field_simp
    ring
  rw [huniv, card_univ, ZMod.card] at hUp
  exact lt_irrefl _ hUp

theorem card_le_sum_min_one (U V : Finset (ZMod p)) (hV : V.Nonempty) :
    U.card ≤ ∑ z : ZMod p, min 1 (repCount U V z) := by
  obtain ⟨v, hv⟩ := hV
  calc U.card = (U.image (· + v)).card :=
        (card_image_of_injective _ (add_left_injective v)).symm
    _ = ∑ z ∈ U.image (· + v), 1 := by simp
    _ ≤ ∑ z ∈ U.image (· + v), min 1 (repCount U V z) := by
        apply sum_le_sum
        intro z hz
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
        have : 0 < repCount U V (u + v) :=
          card_pos.mpr ⟨(u, v), by simp [hu, hv]⟩
        omega
    _ ≤ ∑ z : ZMod p, min 1 (repCount U V z) :=
        sum_le_sum_of_subset (subset_univ _)

theorem pollard_arith (i a b m n J j k S S2 : ℕ) (hm : i + a = m) (hn : i + b = n)
    (hJ : J + i = m + n) (hj : j = i + k) (h : k * (a + b) ≤ S2 + k * k)
    (hS : J * i + S2 ≤ S) : j * (m + n) ≤ S + j * j := by
  subst hm hn hj
  have : J = i + a + b := by omega
  subst this
  nlinarith

/-- Symmetric form of Pollard's bound, without subtraction. -/
theorem pollard_aux : ∀ n : ℕ, ∀ (U V : Finset (ZMod p)) (j : ℕ), V.card = n →
    U.card + V.card ≤ p → j ≤ V.card → j ≤ U.card →
    j * (U.card + V.card) ≤ ∑ z : ZMod p, min j (repCount U V z) + j * j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U V j hn hp hjV hjU
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have hUne : U.Nonempty := card_pos.mp (by omega)
  have hVne : V.Nonempty := card_pos.mp (by omega)
  by_cases hn1 : V.card = 1
  · have hj1 : j = 1 := by omega
    subst hj1
    have := card_le_sum_min_one U V hVne
    omega
  have hV2 : 2 ≤ V.card := by omega
  obtain ⟨t, hne, hns⟩ := exists_translate U V hUne (by omega) hV2
  have hcV' : (V.image (· + t)).card = V.card :=
    card_image_of_injective _ (add_left_injective t)
  have hsum : ∑ z, min j (repCount U V z) = ∑ z, min j (repCount U (V.image (· + t)) z) := by
    simp only [repCount_translate]
    exact (Fintype.sum_equiv (Equiv.subRight t) _ _ (fun _ => rfl)).symm
  rw [hsum, ← hcV']
  rw [← hcV'] at hp hjV hn
  generalize V.image (· + t) = V' at *
  have hIpos : 0 < (U ∩ V').card := card_pos.mpr hne
  have hIlt : (U ∩ V').card < V'.card :=
    card_lt_card ⟨inter_subset_right, fun h => hns (fun x hx => (mem_inter.mp (h hx)).1)⟩
  have hcU : (U ∩ V').card + (U \ V').card = U.card := by
    rw [add_comm]; exact card_sdiff_add_card_inter U V'
  have hcV : (U ∩ V').card + (V' \ U).card = V'.card := by
    rw [add_comm, inter_comm]; exact card_sdiff_add_card_inter V' U
  have hcJ : (U ∪ V').card + (U ∩ V').card = U.card + V'.card := card_union_add_card_inter U V'
  have hdec := repCount_decomp U V'
  rcases le_or_gt j (U ∩ V').card with hji | hij
  · have h := ih (U ∩ V').card (by omega) (U ∪ V') (U ∩ V') j rfl (by omega) hji (by omega)
    rw [hcJ] at h
    refine h.trans (Nat.add_le_add_right (sum_le_sum fun z _ => ?_) _)
    rw [hdec z]
    omega
  · have h := ih (V' \ U).card (by omega) (U \ V') (V' \ U) (j - (U ∩ V').card) rfl
      (by omega) (by omega) (by omega)
    have hS : (U ∪ V').card * (U ∩ V').card
        + ∑ z, min (j - (U ∩ V').card) (repCount (U \ V') (V' \ U) z)
        ≤ ∑ z, min j (repCount U V' z) := by
      rw [← sum_repCount, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      have := repCount_le_right (U ∪ V') (U ∩ V') z
      rw [hdec z]
      omega
    exact pollard_arith _ _ _ _ _ _ _ (j - (U ∩ V').card) _ _ hcU hcV hcJ (by omega) h hS

/-- COVARIANCE (2): for `|V| ≤ |U|`, `|U| + |V| ≤ p`, `1 ≤ j ≤ |V|`:
`∑_z min(j, R(z)) ≥ j (|U| + |V| - j)`. -/
theorem pollard_min (U V : Finset (ZMod p)) (hV : V.Nonempty) (hVU : V.card ≤ U.card)
    (hp : U.card + V.card ≤ p) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ V.card) :
    j * (U.card + V.card - j) ≤ ∑ z : ZMod p, min j (repCount U V z) := by
  have h := pollard_aux _ U V j rfl hp hj (hj.trans hVU)
  have h2 : j * (U.card + V.card - j) + j * j = j * (U.card + V.card) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

end LowDensity

#print axioms LowDensity.pollard_min
