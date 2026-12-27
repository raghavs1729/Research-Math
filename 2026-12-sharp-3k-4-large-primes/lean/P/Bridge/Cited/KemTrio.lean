import P.Kneser.Kneser
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Towards `KemCore`: trios (Boothby–DeVos–Montejano, arXiv:1301.0095, Sections 3 and 5)

First layer of a Lean proof of Kemperman's theorem from Kneser's theorem (`Finset.add_kneser`),
following T. Boothby, M. DeVos, A. Montejano, *A new proof of Kemperman's theorem* (2013), for finite
abelian groups.

* `IsTrio A B C`: `0 ∉ A + B + C`; `defi A B C = |A| + |B| + |C| − |G|`; `IsMax A B C`: each set is
  the complement of minus the sum of the other two.
* `kneser_trio` (their Theorem 3.5, Kneser version II): in a maximal critical trio with `A, B`
  nonempty, `K = stab(A + B)` stabilizes `A`, `B`, `C`, and the deficiency is `|K|`.
* `half_bound` (their Lemma 5.1): if `A` is not inside one coset of `K = stab(A + B)`, then
  `2|A + B| ≥ |A| + 2|B|`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.Trio

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `(A, B, C)` is a trio: `0 ∉ A + B + C`. -/
def IsTrio (A B C : Finset G) : Prop := ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a + b + c ≠ 0

/-- Deficiency of a trio. -/
def defi (A B C : Finset G) : ℤ := (A.card : ℤ) + B.card + C.card - Fintype.card G

/-- Maximal trio: each set is the complement of minus the sum of the other two. -/
def IsMax (A B C : Finset G) : Prop := C = (-(A + B))ᶜ ∧ A = (-(B + C))ᶜ ∧ B = (-(A + C))ᶜ

theorem mem_neg_add {A B : Finset G} {c : G} : c ∈ -(A + B) ↔ ∃ a ∈ A, ∃ b ∈ B, a + b + c = 0 := by
  rw [mem_neg]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hy
    exact ⟨a, ha, b, hb, by abel⟩
  · rintro ⟨a, ha, b, hb, e⟩
    exact ⟨a + b, add_mem_add ha hb, neg_eq_of_add_eq_zero_right e⟩

theorem IsMax.trio {A B C : Finset G} (h : IsMax A B C) : IsTrio A B C := by
  intro a ha b hb c hc e
  rw [h.1, mem_compl] at hc
  exact hc (mem_neg_add.2 ⟨a, ha, b, hb, e⟩)

/-- Elementwise stability under a set `K`. -/
def Stb (K X : Finset G) : Prop := ∀ x ∈ X, ∀ k ∈ K, x + k ∈ X

theorem add_eq_of_stb {K X : Finset G} (h0 : (0 : G) ∈ K) (h : Stb K X) : X + K = X := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, k, hk, rfl⟩ := mem_add.1 hx
    exact h y hy k hk
  · intro hx; exact mem_add.2 ⟨x, hx, 0, h0, add_zero x⟩

theorem card_compl_neg (S : Finset G) : ((-S)ᶜ.card : ℤ) = Fintype.card G - S.card := by
  rw [card_compl, card_neg]
  have := card_le_univ S
  push_cast [this]; ring

/-- **Kneser for trios** (BDM Theorem 3.5). -/
theorem kneser_trio {A B C : Finset G} (hM : IsMax A B C) (hA : A.Nonempty) (hB : B.Nonempty)
    (hd : 0 < defi A B C) :
    Stb (A + B).addStab A ∧ Stb (A + B).addStab B ∧ Stb (A + B).addStab C ∧
      defi A B C = (A + B).addStab.card := by
  set K := (A + B).addStab with hK
  have hne : (A + B).Nonempty := hA.add hB
  have hSK : ∀ s ∈ A + B, ∀ k ∈ K, s + k ∈ A + B := fun s hs k hk => by
    have := (mem_addStab' hne).1 hk s hs; rwa [add_comm k s] at this
  have h0 : (0 : G) ∈ K := zero_mem_addStab hne
  obtain ⟨hC, hA', hB'⟩ := hM
  -- `c ∈ C` is never `−(a + b + k)`
  have key : ∀ a ∈ A, ∀ b ∈ B, ∀ k ∈ K, ∀ c ∈ C, a + b + k + c ≠ 0 := by
    intro a ha b hb k hk c hc e
    obtain ⟨a', ha', b', hb', es⟩ := mem_add.1 (hSK (a + b) (add_mem_add ha hb) k hk)
    rw [hC, mem_compl] at hc
    exact hc (mem_neg_add.2 ⟨a', ha', b', hb', by rw [es]; exact e⟩)
  have stA : Stb K A := by
    intro a ha k hk
    rw [hA', mem_compl]
    intro hmem
    obtain ⟨b, hb, c, hc, e⟩ := mem_neg_add.1 hmem
    exact key a ha b hb k hk c hc (by rw [← e]; abel)
  have stB : Stb K B := by
    intro b hb k hk
    rw [hB', mem_compl]
    intro hmem
    obtain ⟨a, ha, c, hc, e⟩ := mem_neg_add.1 hmem
    exact key a ha b hb k hk c hc (by rw [← e]; abel)
  have stC : Stb K C := by
    intro c hc k hk
    rw [hC, mem_compl]
    intro hmem
    obtain ⟨a, ha, b, hb, e⟩ := mem_neg_add.1 hmem
    exact key a ha b hb k hk c hc (by rw [← e]; abel)
  refine ⟨stA, stB, stC, ?_⟩
  have eA := add_eq_of_stb h0 stA
  have eB := add_eq_of_stb h0 stB
  have hkn := add_kneser A B
  rw [← hK, eA, eB] at hkn
  have dA := card_addStab_dvd hne A
  have dB := card_addStab_dvd hne B
  have dS := card_addStab_dvd hne (A + B)
  rw [← hK, eA] at dA; rw [← hK, eB] at dB; rw [← hK, add_addStab] at dS
  have hCc : (C.card : ℤ) = Fintype.card G - (A + B).card := by rw [hC]; exact card_compl_neg _
  have hdef : defi A B C = (A.card : ℤ) + B.card - (A + B).card := by
    unfold defi; rw [hCc]; ring
  rw [hdef] at hd ⊢
  obtain ⟨u, hu⟩ := dA; obtain ⟨v, hv⟩ := dB; obtain ⟨w, hw⟩ := dS
  have hKpos : 0 < K.card := card_pos.2 ⟨0, h0⟩
  rw [hu, hv, hw] at hkn hd ⊢
  push_cast at hd ⊢
  have h1 : u + v ≤ w + 1 := by
    have : K.card * (u + v) ≤ K.card * (w + 1) := by rw [mul_add, mul_add, mul_one]; exact hkn
    exact Nat.le_of_mul_le_mul_left this hKpos
  have h2 : w < u + v := by
    have : (K.card : ℤ) * w < K.card * (u + v) := by rw [mul_add]; linarith
    exact_mod_cast lt_of_mul_lt_mul_left this (by positivity)
  have : u + v = w + 1 := by omega
  have : (u : ℤ) + v = w + 1 := by exact_mod_cast this
  linear_combination (K.card : ℤ) * this

/-- **BDM Lemma 5.1**: if `A` is not inside one coset of `K = stab(A + B)`, then
`2|A + B| ≥ |A| + 2|B|`. -/
theorem half_bound {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hcos : ∃ a ∈ A, ∃ a' ∈ A, a' - a ∉ (A + B).addStab) :
    A.card + 2 * B.card ≤ 2 * (A + B).card := by
  set K := (A + B).addStab with hK
  have hne : (A + B).Nonempty := hA.add hB
  obtain ⟨a, ha, a', ha', hnot⟩ := hcos
  have hkn := add_kneser A B
  rw [← hK] at hkn
  have hBK : B.card ≤ (B + K).card := card_le_card (subset_add_addStab hne)
  have hAK : A.card ≤ (A + K).card := card_le_card (subset_add_addStab hne)
  have h2 : 2 * K.card ≤ (A + K).card := by
    have hsub : (a +ᵥ K) ∪ (a' +ᵥ K) ⊆ A + K := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.1 hx; exact add_mem_add ha hk
      · obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.1 hx; exact add_mem_add ha' hk
    have hdisj : Disjoint (a +ᵥ K) (a' +ᵥ K) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.1 hx
      obtain ⟨k', hk', e⟩ := mem_vadd_finset.1 hx'
      apply hnot
      have : a' - a = k - k' := by
        simp only [vadd_eq_add] at e; rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
      rw [this]; exact sub_mem_addStab hne hk hk'
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_vadd_finset, card_vadd_finset] at this
    omega
  omega

end BridgePlan.Cited.Trio
