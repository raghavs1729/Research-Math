import P.Bridge.Finite.E0Int
import P.Bridge.Finite.LQL5
import P.Bridge.Finite.LTS4
import P.Bridge.Finite.W4bE0Statement

/-!
# Prop E0 from its part (b)

`PropE0b`: part (b) of Prop E0 (`m ≤ 2a`, or few runs), assuming the conclusions of part (a).
`propE0_of`: `PropE0` from Kneser, Kemperman and `PropE0b` (part (a) is `propE0a`, with the quotient
lemma and the two-singletons lemma proved from Kneser).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- **Prop E0 (b)** (w4b l.826–893), integer form, given part (a). -/
def PropE0b : Prop :=
  ∀ (m a b c : ℤ) (A B : Finset ℤ), 13 ≤ a → InIcc A m → InIcc B m →
    0 ∈ A → 0 ∈ B → m ∈ A → m ∈ B →
    (A.card : ℤ) = a → (B.card : ℤ) = b → a ≤ b → b ≤ a + 1 → b ≤ c →
    ((A + B).card : ℤ) = 2 * a + b - 1 → 2 * a + b + c - 2 ≤ 2 * m →
    (A ∪ B).gcd id = 1 → A ≠ B → Rigid A B →
    ((resid (A + B) m).card : ℤ) = a + b - 2 → ((A ∪ B).card : ℤ) = a + 1 →
    (∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ A ∪ B → ¬ (s ∈ A + B ∧ s + m ∈ A + B)) →
    (FewRuns A B m ∧ m ≤ 2 * a + 2) ∨ m ≤ 2 * a

theorem propE0_of (hK : KneserRes) (hKem : KempermanHyp) (hE0b : PropE0b) : PropE0 := by
  intro m a b c A B ha hA hB h0A h0B hmA hmB hcA hcB hab hb1 hbc hT hm2 hgcd hAB hR
  obtain ⟨h1, h2, h3⟩ := propE0a hK hKem (quotLemma_proof hK) (twoSing_proof hK) ha hA hB h0A h0B
    hmA hmB hcA hcB hab hb1 hbc hT hm2 hgcd hAB hR
  rcases hE0b m a b c A B ha hA hB h0A h0B hmA hmB hcA hcB hab hb1 hbc hT hm2 hgcd hAB hR h1 h2 h3
    with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h⟩

end BridgePlan.Finite
