import P.Bridge.Defs

/-!
# Elementary low-density lemmas in the bridge notation

These are the results of `LowDensity/Trio.lean`, `Extremal.lean` and `LargePrime/T63.lean`
(in particular `concl_of_trio_cond`) for the definitions of `P/Bridge/Defs.lean`.
They use the namespace `BridgePlan.Port`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Pointwise

namespace BridgePlan.Port

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem isTranslate_symm {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : IsTranslate Y X := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨-t, ?_⟩
  ext x
  simp

theorem isTranslate_card_eq {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : X.card = Y.card := by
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

theorem delta_swap (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z = delta r X Z Y := by
  have key : ((0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
      (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)) ↔
      ((0 ≤ r ∧ (IsTranslate X Z ∨ IsTranslate X Y)) ∨
      (2 ≤ r ∧ IsTranslate Z Y ∧ (Z.card : ℤ) = r + 4 ∧ (Y.card : ℤ) = r + 4)) := by
    constructor
    · rintro (⟨h, h1⟩ | ⟨h, t, a, b⟩)
      · exact Or.inl ⟨h, h1.symm⟩
      · exact Or.inr ⟨h, isTranslate_symm t, b, a⟩
    · rintro (⟨h, h1⟩ | ⟨h, t, a, b⟩)
      · exact Or.inl ⟨h, h1.symm⟩
      · exact Or.inr ⟨h, isTranslate_symm t, b, a⟩
  unfold delta
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl

theorem adm_rotate {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B C A := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h
  have hr : trioR B C A = trioR A B C := by unfold trioR; ring
  refine ⟨hB, hC, hA, ?_, ?_, ?_, ?_⟩
  · intro b hb c hc a ha h0
    exact hav a ha b hb c hc (by linear_combination h0)
  · rw [hr, delta_swap]; exact cB
  · rw [hr, delta_swap]; exact cC
  · rw [hr]; exact cA

theorem adm_swap {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B A C := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h
  have hr : trioR B A C = trioR A B C := by unfold trioR; ring
  refine ⟨hB, hA, hC, ?_, ?_, ?_, ?_⟩
  · intro b hb a ha c hc h0
    exact hav a ha b hb c hc (by linear_combination h0)
  · rw [hr]; exact cB
  · rw [hr]; exact cA
  · rw [hr, delta_swap]; exact cC

theorem bad_rotate {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B C A := by
  have hr : trioR B C A = trioR A B C := by unfold trioR; ring
  refine ⟨adm_rotate h.1, fun s => h.2 ?_⟩
  rw [hr] at s
  obtain ⟨d, hd, b, c, a⟩ := s
  exact ⟨d, hd, a, b, c⟩

theorem bad_swap {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B A C := by
  have hr : trioR B A C = trioR A B C := by unfold trioR; ring
  refine ⟨adm_swap h.1, fun s => h.2 ?_⟩
  rw [hr] at s
  obtain ⟨d, hd, b, a, c⟩ := s
  exact ⟨d, hd, a, b, c⟩

theorem extremal_rotate {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B C A := by
  have hr : trioR B C A = trioR A B C := by unfold trioR; ring
  have hs : squares B C A = squares A B C := by unfold squares; ring
  refine ⟨bad_rotate h.bad, fun S U V b => ?_, fun S U V b e => ?_⟩
  · rw [hr]; exact h.least S U V b
  · rw [hs]; exact h.greatest S U V b (e.trans hr)

theorem extremal_swap {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B A C := by
  have hr : trioR B A C = trioR A B C := by unfold trioR; ring
  have hs : squares B A C = squares A B C := by unfold squares; ring
  refine ⟨bad_swap h.bad, fun S U V b => ?_, fun S U V b e => ?_⟩
  · rw [hr]; exact h.least S U V b
  · rw [hs]; exact h.greatest S U V b (e.trans hr)

/-- From any failure one gets an extremal failure with no larger `r` (lowdensity
`exists_extremal`). -/
theorem exists_extremal {A B C : Finset (ZMod p)} (h : Bad A B C) :
    ∃ A' B' C' : Finset (ZMod p), Extremal A' B' C' ∧ trioR A' B' C' ≤ trioR A B C := by
  classical
  let T := (Finset.univ : Finset (Finset (ZMod p) × Finset (ZMod p) × Finset (ZMod p))).filter
    (fun t => Bad t.1 t.2.1 t.2.2)
  have hne : T.Nonempty := ⟨(A, B, C), by simpa [T] using h⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image T (fun t => trioR t.1 t.2.1 t.2.2) hne
  let T2 := T.filter (fun s => trioR s.1 s.2.1 s.2.2 = trioR t.1 t.2.1 t.2.2)
  have hne2 : T2.Nonempty := ⟨t, by simp [T2, ht]⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image T2 (fun s => squares s.1 s.2.1 s.2.2) hne2
  have hu' : Bad u.1 u.2.1 u.2.2 ∧ trioR u.1 u.2.1 u.2.2 = trioR t.1 t.2.1 t.2.2 := by
    simpa [T2, T] using hu
  refine ⟨u.1, u.2.1, u.2.2, ⟨hu'.1, fun S U V b => ?_, fun S U V b e => ?_⟩, ?_⟩
  · rw [hu'.2]
    exact hmin (S, U, V) (by simpa [T] using b)
  · exact hmax (S, U, V) (by simp [T2, T, b, e, hu'.2])
  · rw [hu'.2]
    exact hmin (A, B, C) (by simpa [T] using h)

/-- The transfer from the trio form to the pair form under a condition `Q p r` (lowdensity
`concl_of_trio_cond`, `LargePrime/T63.lean`). -/
theorem concl_of_trio_cond (Q : ℕ → ℤ → Prop)
    (h : ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)),
      Admissible A B C → Q p (trioR A B C) → Solved (trioR A B C) A B C) :
    ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), Hyp A B → Q p (excess A B) → Concl A B := by
  intro p _ A B hyp hQ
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
        (Or.inl ⟨hr0, Or.inl (isTranslate_symm ht)⟩)
      linarith
    · have := delta_eq_one (r := excess A B) (X := negCompl A B) (Y := A) (Z := B)
        (Or.inl ⟨hr0, Or.inl (isTranslate_symm ht)⟩)
      have hc : (A.card : ℤ) = (negCompl A B).card := by exact_mod_cast isTranslate_card_eq ht
      linarith
    · linarith
  have adm : Admissible A B (negCompl A B) := by
    refine ⟨hA, hB, hCne, hav, ?_, ?_, ?_⟩ <;> rw [hr] <;> assumption
  have hs := h p A B (negCompl A B) adm (by rw [hr]; exact hQ)
  rw [hr] at hs
  exact hs

end BridgePlan.Port
