import P.Bridge.Cited.KemNm1

/-!
# Kemperman's structure theorem: reduction of `Finite.KempermanHyp` to its core `KemCore`

`KemCore` (residue form, `ℤ/n`): a critical pair `(P, Q)` (`|P + Q| = |P| + |Q| − 1`) with
`|P|, |Q| ≥ 2`, `P + Q` aperiodic and `|P + Q| ≤ n − 2` is either a pair of arithmetic progressions with
a common difference `d` (`|P| + |Q| − 1 ≤ ord d`), or there is a proper divisor `k` of `n`
(`2 ≤ k < n`, i.e. a proper nonzero subgroup `kℤ/nℤ`) such that `P`, `Q` are full outside one class
modulo `k` each. This is the first level of Kemperman's theorem (Kemperman 1960, Theorem 5.1; Lev 2006,
Theorem C) for aperiodic sums: by Theorem C there are a nonzero `H` and elementary `(A₀, B₀)` in single
`H`-cosets with `A ∖ A₀`, `B ∖ B₀` unions of `H`-cosets; if `H` is proper this is the second
alternative; if `H = G` the pair is elementary, and types (I), (III), (IV) are excluded by
`|P|, |Q| ≥ 2`, `|P + Q| ≤ n − 2` (type (III) has `|P + Q| = n`, type (IV) `|P + Q| = n − 1`), leaving
type (II).

`kempermanHyp_of_core`: `KemCore → Finite.KempermanHyp`, with no other input (Kneser's theorem, used for
the periodic case, is proved in the tree: `Finset.add_kneser`). The other cases: a side of size one
(type (I)); `P + Q = ℤ/n`; `P + Q` periodic with a uniquely represented element (`per_case`);
`|P + Q| = n − 1` (`nm1_case`, or type (IV) when no element is uniquely represented); the quotient
conditions from quasi-stability (lemma QS).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited

open BridgePlan.Finite

/-- **The core of Kemperman's structure theorem**, residue form (see the module doc). -/
def KemCore : Prop :=
  ∀ (n : ℤ) (P Q : Finset ℤ), 0 < n → (∀ x ∈ P, 0 ≤ x ∧ x < n) → (∀ y ∈ Q, 0 ≤ y ∧ y < n) →
    2 ≤ P.card → 2 ≤ Q.card → ((resid (P + Q) n).card : ℤ) + 1 = P.card + Q.card →
    ((resid (P + Q) n).card : ℤ) + 2 ≤ n → Aper n (resid (P + Q) n) →
    (∃ g g' d : ℤ, P = (range P.card).image (fun i : ℕ => (g + i * d) % n) ∧
      Q = (range Q.card).image (fun j : ℕ => (g' + j * d) % n) ∧
      ((P.card + Q.card : ℕ) : ℤ) - 1 ≤ n / (Int.gcd d n : ℤ)) ∨
    ∃ k : ℤ, 2 ≤ k ∧ k < n ∧ k ∣ n ∧ ∃ x0 ∈ P, ∃ y0 ∈ Q, FullOut n k P x0 ∧ FullOut n k Q y0

/-- **`Finite.KempermanHyp` from `KemCore`.** -/
theorem kempermanHyp_of_core (hC : KemCore) : KempermanHyp := by
  intro n P Q hn hP hQ hPne hQne hcr hcond
  set S := resid (P + Q) n with hSdef
  have hSle : (S.card : ℤ) ≤ n := by
    have := card_le_card (show S ⊆ Ico 0 n from fun s hs => mem_Ico.2 (resid_bd hn hs))
    rw [Int.card_Ico] at this; omega
  by_cases h1 : P.card = 1
  · exact Or.inl (Or.inl h1)
  by_cases h2 : Q.card = 1
  · exact Or.inl (Or.inr (Or.inl h2))
  have hP2 : 2 ≤ P.card := by have := hPne.card_pos; omega
  have hQ2 : 2 ≤ Q.card := by have := hQne.card_pos; omega
  by_cases hSn : (S.card : ℤ) = n
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hSn))))
  by_cases hap : Aper n S
  · by_cases hS1 : (S.card : ℤ) + 1 = n
    · by_cases hU : ∃ x ∈ P, ∃ y ∈ Q, UniqRep n P Q x y
      · obtain ⟨x0, hx0, y0, hy0, hu⟩ := hU
        rcases nm1_case hn hP hQ hx0 hy0 hcr hS1 hu with hAP | ⟨k, hk2, hkn, hkd, hfP, hfQ, hcrk, huq⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inl hAP)))
        · exact Or.inr ⟨k, hk2, hkn, hkd, x0, hx0, y0, hy0, hfP, hfQ, hcrk, huq⟩
      · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hS1, ?_⟩))))
        intro x hx y hy
        push Not at hU
        obtain ⟨x', hx', y', hy', e, hne⟩ : ∃ x' ∈ P, ∃ y' ∈ Q, (x' + y') % n = (x + y) % n ∧
            ¬ (x' = x ∧ y' = y) := by
          have := hU x hx y hy
          unfold UniqRep at this; push Not at this
          obtain ⟨x', hx', y', hy', e, h⟩ := this
          exact ⟨x', hx', y', hy', e, fun ⟨a, b⟩ => h a b⟩
        refine ⟨x', hx', y', hy', fun hxx => hne ⟨hxx, ?_⟩, e⟩
        subst hxx
        have := Int.ModEq.add_left_cancel' x' (show x' + y' ≡ x' + y [ZMOD n] from e)
        have hy'b := hQ y' hy'; have hyb := hQ y hy
        rwa [Int.ModEq, Int.emod_eq_of_lt hy'b.1 hy'b.2, Int.emod_eq_of_lt hyb.1 hyb.2] at this
    · have hS2 : (S.card : ℤ) + 2 ≤ n := by omega
      rcases hC n P Q hn hP hQ hP2 hQ2 hcr hS2 hap with hAP | ⟨k, hk2, hkn, hkd, x0, hx0, y0, hy0, hfP, hfQ⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inl hAP)))
      · have hk0 : 0 < k := by omega
        exact Or.inr ⟨k, hk2, hkn, hkd, x0, hx0, y0, hy0, hfP, hfQ,
          qs_crit hk0 hkn hkd hn hP hQ hx0 hy0 hfP hfQ hap hcr, qs_uniq hk0 hkn hkd hn hfP hfQ hap⟩
  · obtain ⟨x0, hx0, y0, hy0, hu⟩ := hcond.resolve_left hap
    rcases per_case hn hP hQ hx0 hy0 hcr hap hu with h | ⟨k, hk2, hkn, hkd, hfP, hfQ, hcrk, huq⟩
    · exact absurd h hSn
    · exact Or.inr ⟨k, hk2, hkn, hkd, x0, hx0, y0, hy0, hfP, hfQ, hcrk, huq⟩

end BridgePlan.Cited

#print axioms BridgePlan.Cited.kempermanHyp_of_core
