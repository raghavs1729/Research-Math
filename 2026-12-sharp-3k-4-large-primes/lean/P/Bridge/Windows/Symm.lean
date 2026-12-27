import P.Bridge.Windows.Transfer

/-!
# Rotation symmetry of extremal failures; `PairDiam` from `diam_pair`

`extremal_rot`: `Extremal A B C → Extremal B C A`. Hence `diam_pair` (block B1, stated for
the pair `(B, C)`) gives the two-diameter bound for every pair of sides: `pairDiam_of_diamPair`.
-/

open Finset

namespace BridgePlan.Windows

open LowDensity

section
variable {p : ℕ} [Fact p.Prime]

lemma isTranslate_symm {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : IsTranslate Y X := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨-t, ?_⟩
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := Y)]
  congr 1; funext y; simp

lemma delta_swap (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z = delta r X Z Y := by
  unfold delta
  congr 1
  apply propext
  constructor
  · rintro (⟨h0, h | h⟩ | ⟨h2, ht, hY, hZ⟩)
    · exact Or.inl ⟨h0, Or.inr h⟩
    · exact Or.inl ⟨h0, Or.inl h⟩
    · exact Or.inr ⟨h2, isTranslate_symm ht, hZ, hY⟩
  · rintro (⟨h0, h | h⟩ | ⟨h2, ht, hY, hZ⟩)
    · exact Or.inl ⟨h0, Or.inr h⟩
    · exact Or.inl ⟨h0, Or.inl h⟩
    · exact Or.inr ⟨h2, isTranslate_symm ht, hZ, hY⟩

omit [Fact p.Prime] in
lemma trioR_rot (A B C : Finset (ZMod p)) : trioR B C A = trioR A B C := by
  unfold trioR; ring

omit [Fact p.Prime] in
lemma squares_rot (A B C : Finset (ZMod p)) : squares B C A = squares A B C := by
  unfold squares; ring

lemma solved_rot (r : ℤ) (A B C : Finset (ZMod p)) : Solved r B C A ↔ Solved r A B C := by
  unfold Solved
  constructor
  · rintro ⟨d, hd, hB, hC, hA⟩; exact ⟨d, hd, hA, hB, hC⟩
  · rintro ⟨d, hd, hA, hB, hC⟩; exact ⟨d, hd, hB, hC, hA⟩

lemma admissible_rot {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B C A := by
  obtain ⟨hA, hB, hC, hav, h1, h2, h3⟩ := h
  refine ⟨hB, hC, hA, ?_, ?_, ?_, ?_⟩
  · intro b hb c hc a ha
    have := hav a ha b hb c hc
    rwa [show b + c + a = a + b + c by ring]
  · rw [trioR_rot, delta_swap]; exact h2
  · rw [trioR_rot, delta_swap]; exact h3
  · rw [trioR_rot]; exact h1

lemma bad_rot {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B C A :=
  ⟨admissible_rot h.1, by rw [trioR_rot, solved_rot]; exact h.2⟩

/-- **Rotation of an extremal failure.** -/
theorem extremal_rot {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B C A where
  bad := bad_rot h.bad
  least S U V hS := by rw [trioR_rot A B C]; exact h.least S U V hS
  greatest S U V hS hr := by
    rw [squares_rot A B C]; rw [trioR_rot A B C] at hr; exact h.greatest S U V hS hr

end

/-- `diam_pair` (block B1) as a hypothesis. -/
def DiamPairStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → ∀ d : ZMod p, d ≠ 0 →
    ∀ n m : ℕ, DiamLE d B n → DiamLE d C m → p ≤ n + m

/-- `diam_pair` for the pair `(B, C)` gives the bound for every pair of sides. -/
theorem pairDiam_of_diamPair (h : DiamPairStmt) (F : FailSeq) : PairDiam F := by
  intro n i j hij d hd a b hi hj
  let _ := F.fact n
  have e := F.extremal n
  have e1 := extremal_rot e
  have e2 := extremal_rot e1
  -- positions (B, C) of the three rotations: (B, C), (C, A), (A, B)
  have k0 : ∀ a b, DiamLE d (F.B n) a → DiamLE d (F.C n) b → F.p n ≤ a + b :=
    fun a b => h _ _ _ _ e d hd a b
  have k1 : ∀ a b, DiamLE d (F.C n) a → DiamLE d (F.A n) b → F.p n ≤ a + b :=
    fun a b => h _ _ _ _ e1 d hd a b
  have k2 : ∀ a b, DiamLE d (F.A n) a → DiamLE d (F.B n) b → F.p n ≤ a + b :=
    fun a b => h _ _ _ _ e2 d hd a b
  fin_cases i <;> fin_cases j <;> simp only [FailSeq.X, side] at hi hj <;>
    first
    | exact absurd rfl hij
    | exact k0 _ _ hi hj
    | exact k1 _ _ hi hj
    | exact k2 _ _ hi hj
    | (rw [add_comm]; exact k0 _ _ hj hi)
    | (rw [add_comm]; exact k1 _ _ hj hi)
    | (rw [add_comm]; exact k2 _ _ hj hi)

end BridgePlan.Windows
