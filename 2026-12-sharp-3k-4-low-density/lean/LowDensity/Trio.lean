/-
Symmetric ("additive trio") form of Conjecture 1.2: arXiv:2402.15028, display (8) and the
paragraph around it.  Definitions and the statement of the equivalence (step S1 of PROOF-OUTLINE).
-/
import LowDensity.Statement

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- `0 ∉ A + B + C`. -/
def Avoids (A B C : Finset (ZMod p)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a + b + c ≠ 0

/-- `r(T) = p - |A| - |B| - |C|`. -/
def trioR (A B C : Finset (ZMod p)) : ℤ :=
  (p : ℤ) - A.card - B.card - C.card

/-- Hypotheses (8): a zero-avoiding trio with `|X| ≥ r + 3 + δ_X` for all three sets. -/
def Admissible (A B C : Finset (ZMod p)) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ Avoids A B C ∧
  (A.card : ℤ) ≥ trioR A B C + 3 + delta (trioR A B C) A B C ∧
  (B.card : ℤ) ≥ trioR A B C + 3 + delta (trioR A B C) B A C ∧
  (C.card : ℤ) ≥ trioR A B C + 3 + delta (trioR A B C) C A B

/-- The three sets lie in progressions with a common nonzero difference of lengths `≤ |X| + r + 1`. -/
def Solved (r : ℤ) (A B C : Finset (ZMod p)) : Prop :=
  ∃ d : ZMod p, d ≠ 0 ∧
    CoveredBy d (A.card + r + 1) A ∧ CoveredBy d (B.card + r + 1) B ∧ CoveredBy d (C.card + r + 1) C

/-- The trio form of the conjecture at the prime `p`. -/
def TrioConjecture (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B C : Finset (ZMod p), Admissible A B C → Solved (trioR A B C) A B C

theorem IsTranslate.symm {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : IsTranslate Y X := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨-t, ?_⟩
  ext x
  simp

theorem IsTranslate.card_eq {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : X.card = Y.card := by
  obtain ⟨t, rfl⟩ := h
  exact Finset.card_image_of_injective _ (add_left_injective t)

theorem delta_nonneg (r : ℤ) (X Y Z : Finset (ZMod p)) : 0 ≤ delta r X Y Z := by
  unfold delta; split_ifs <;> norm_num

theorem delta_le_one (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z ≤ 1 := by
  unfold delta; split_ifs <;> norm_num

theorem delta_eq_one {r : ℤ} {X Y Z : Finset (ZMod p)}
    (h : (0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
      (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)) :
    delta r X Y Z = 1 := by
  unfold delta; rw [ite_eq_left h]

theorem delta_cases (r : ℤ) (X Y Z : Finset (ZMod p)) :
    delta r X Y Z = 0 ∨
    ((0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
      (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)) := by
  unfold delta; split_ifs with h
  · exact Or.inr h
  · exact Or.inl rfl

theorem card_negCompl (A B : Finset (ZMod p)) :
    ((negCompl A B).card : ℤ) = (p : ℤ) - (A + B).card := by
  have h1 : (negCompl A B).card = ((A + B)ᶜ).card :=
    Finset.card_image_of_injective _ neg_injective
  have h2 := Finset.card_add_card_compl (A + B)
  rw [ZMod.card] at h2
  rw [h1]
  have h3 : (((A + B).card + ((A + B)ᶜ).card : ℕ) : ℤ) = (p : ℤ) := by rw [h2]
  push_cast at h3
  linarith

/-- S1 (one direction, the one the main theorem needs): the trio form at density `K`
implies the pair form at density `K`. -/
theorem lowDensityTarget_of_trio (K : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)),
      Admissible A B C → (K : ℤ) * (trioR A B C + 3) ≤ p → Solved (trioR A B C) A B C) :
    LowDensityTarget K := by
  intro p _ A B hyp hK
  obtain ⟨hA, hB, hne, hle, h1, h2⟩ := hyp
  have hcard := card_negCompl A B
  have hr : trioR A B (negCompl A B) = excess A B := by
    unfold trioR excess; rw [hcard]; ring
  have hCne : (negCompl A B).Nonempty := by
    unfold negCompl
    apply Finset.Nonempty.image
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hc
    exact hne hc
  have hav : Avoids A B (negCompl A B) := by
    intro a ha b hb c hc h0
    unfold negCompl at hc
    rw [Finset.mem_image] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [Finset.mem_compl] at hx
    apply hx
    have : a + b = x := by linear_combination h0
    rw [← this]
    exact Finset.add_mem_add ha hb
  have hle' : (B.card : ℤ) ≤ A.card := by exact_mod_cast hle
  have hBge : (B.card : ℤ) ≥ excess A B + 3 + delta (excess A B) B A (negCompl A B) := by
    have : excess A B = ((A + B).card : ℤ) - A.card - B.card := rfl
    linarith
  have hCge : ((negCompl A B).card : ℤ) ≥
      excess A B + 3 + delta (excess A B) (negCompl A B) A B := by
    rw [hcard]; linarith
  have hAge : (A.card : ℤ) ≥ excess A B + 3 + delta (excess A B) A B (negCompl A B) := by
    have hd1 := delta_le_one (excess A B) A B (negCompl A B)
    have hdB := delta_nonneg (excess A B) B A (negCompl A B)
    rcases delta_cases (excess A B) A B (negCompl A B) with h0 | ⟨hr0, ht | ht⟩ | ⟨_, _, hb4, _⟩
    · rw [h0]; linarith
    · have := delta_eq_one (r := excess A B) (X := B) (Y := A) (Z := negCompl A B)
        (Or.inl ⟨hr0, Or.inl ht.symm⟩)
      linarith
    · have := delta_eq_one (r := excess A B) (X := negCompl A B) (Y := A) (Z := B)
        (Or.inl ⟨hr0, Or.inl ht.symm⟩)
      have hc : (A.card : ℤ) = (negCompl A B).card := by exact_mod_cast ht.card_eq
      linarith
    · linarith
  have adm : Admissible A B (negCompl A B) := by
    refine ⟨hA, hB, hCne, hav, ?_, ?_, ?_⟩ <;> rw [hr] <;> assumption
  have hs := h p A B (negCompl A B) adm (by rw [hr]; exact hK)
  rw [hr] at hs
  exact hs

/-- `SmallSetTarget` follows from `LowDensityTarget`. -/
theorem smallSetTarget_of_lowDensityTarget (K : ℕ) (h : LowDensityTarget K) :
    SmallSetTarget K := by
  intro p _ A B hyp hK
  apply h p A B hyp
  obtain ⟨_, _, _, _, h1, _⟩ := hyp
  have hd := delta_nonneg (excess A B) B A (negCompl A B)
  have hr : excess A B + 3 ≤ (B.card : ℤ) := by
    have : excess A B = ((A + B).card : ℤ) - A.card - B.card := rfl
    linarith
  have hK' : (K : ℤ) * (B.card : ℤ) ≤ p := by exact_mod_cast hK
  have hK0 : (0 : ℤ) ≤ K := Int.natCast_nonneg K
  have := mul_le_mul_of_nonneg_left hr hK0
  linarith

end LowDensity

#print axioms LowDensity.lowDensityTarget_of_trio
#print axioms LowDensity.smallSetTarget_of_lowDensityTarget
