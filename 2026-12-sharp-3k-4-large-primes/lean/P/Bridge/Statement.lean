import P.Statement
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum.Prime

/-!
# The sharp 3k-4 conjecture at large primes, and the bridge, as `Prop`s

Source of the definition: D. J. Grynkiewicz, arXiv:2402.15028v1, Conjecture 1.2 (p. 3; TeX source
`3k-4-Distinct-039.tex`, lines 186–198). Line-by-line check of the copy against it:

| paper (v1) | Lean (`LowDensity`) | agrees |
|---|---|---|
| `G = Z/pZ`, `p ≥ 2` prime | `Finset (ZMod p)`, `[Fact p.Prime]` | yes |
| `A, B ⊆ G` nonempty, `A+B ≠ G` | `Hyp`: `A.Nonempty ∧ B.Nonempty ∧ A + B ≠ univ` | yes |
| `C = −(G ∖ (A+B))` | `negCompl A B = (A+B)ᶜ.image (−·)` | yes |
| `\|A\| ≥ \|B\|` | `B.card ≤ A.card` | yes |
| `\|A+B\| = \|A\|+\|B\|+r` defines `r ∈ Z` | `excess A B : ℤ` | yes |
| `\|A+B\| ≤ \|A\|+2\|B\|−3−δ_B` | first inequality of `Hyp`, `δ_B = delta r B A C` | yes |
| `\|A+B\| ≤ p−r−3−δ_C` | second inequality, `δ_C = delta r C A B` | yes |
| `δ_X = 1` if `r ≥ 0` and `X` a translate of `Y` or `Z` | first disjunct of `delta` (`IsTranslate` is symmetric in a group) | yes |
| `δ_X = 1` if `r ≥ 2`, `Y, Z` translates, `\|Y\| = \|Z\| = r+4` | second disjunct | yes |
| progressions `P_A, P_B, P_C` with common difference, `X ⊆ P_X`, `\|P_X\| ≤ \|X\|+r+1` | `Concl`: `∃ d ≠ 0`, `CoveredBy d (\|X\|+r+1) X` for `X = A, B, C` | yes (*) |

(*) `CoveredBy d L X` says `X ⊆ {a + i·d : i < n}` with `n ≤ L`. Every progression of `k` elements
and difference `d` has this form with `n = k`, and a set of this form has at most `n` elements, so the
two readings agree. Requiring `d ≠ 0` changes nothing: the hypotheses force `\|X\| ≥ r+3 ≥ 2` for every
`X` (the symmetric form (8), p. 13), and a progression with difference `0` has one element.
The order of `Y, Z` in `delta` is immaterial since both clauses are symmetric in `Y, Z`.
-/

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- `X` is a translate of `Y`. -/
def IsTranslate (X Y : Finset (ZMod p)) : Prop :=
  ∃ t : ZMod p, X = Y.image (fun y => y + t)

/-- `X` lies in an arithmetic progression with difference `d` having at most `L` terms. -/
def CoveredBy (d : ZMod p) (L : ℤ) (X : Finset (ZMod p)) : Prop :=
  ∃ (a : ZMod p) (n : ℕ), (n : ℤ) ≤ L ∧
    X ⊆ (Finset.range n).image (fun i : ℕ => a + (i : ZMod p) * d)

/-- The excess `r`, defined by `|A+B| = |A| + |B| + r`. -/
def excess (A B : Finset (ZMod p)) : ℤ :=
  ((A + B).card : ℤ) - A.card - B.card

/-- `C = -(G \ (A+B))`. -/
def negCompl (A B : Finset (ZMod p)) : Finset (ZMod p) :=
  ((A + B)ᶜ).image (fun x => -x)

open Classical in
/-- The correction `δ_X` for `X`, where `Y, Z` are the other two sets. -/
noncomputable def delta (r : ℤ) (X Y Z : Finset (ZMod p)) : ℤ :=
  if (0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
     (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)
  then 1 else 0

/-- Hypotheses of Conjecture 1.2. -/
def Hyp (A B : Finset (ZMod p)) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ A + B ≠ Finset.univ ∧ B.card ≤ A.card ∧
  ((A + B).card : ℤ) ≤ A.card + 2 * B.card - 3 - delta (excess A B) B A (negCompl A B) ∧
  ((A + B).card : ℤ) ≤ p - excess A B - 3 - delta (excess A B) (negCompl A B) A B

/-- Conclusion of Conjecture 1.2. -/
def Concl (A B : Finset (ZMod p)) : Prop :=
  ∃ d : ZMod p, d ≠ 0 ∧
    CoveredBy d (A.card + excess A B + 1) A ∧
    CoveredBy d (B.card + excess A B + 1) B ∧
    CoveredBy d ((negCompl A B).card + excess A B + 1) (negCompl A B)

end LowDensity

namespace LowDensity

/-- Conjecture 1.2 of arXiv:2402.15028 at the prime `p`. -/
def Conjecture12 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B : Finset (ZMod p), Hyp A B → Concl A B

end LowDensity

namespace BridgePlan

open MeasureTheory CirclePlan

/-- **Final theorem**: Conjecture 1.2 at every sufficiently large prime. -/
def LargePrimeTheorem : Prop :=
  ∃ P0 : ℕ, ∀ (p : ℕ) (hp : p.Prime), P0 ≤ p → @LowDensity.Conjecture12 p ⟨hp⟩

/-- **The bridge with Theorems A and B.** The proof of Theorem C uses `BridgeTheoremSmall`
below, since the limiting lists may have three or four components without the strict ratio bound. -/
def BridgeTheorem : Prop :=
  CirclePlan.CircleTheorem → CirclePlan.QuarterTheorem → LargePrimeTheorem

/-- The rational-endpoint version of Theorem B′. It allows at least three
components per list, without any ratio or count-sum bound. Three lists of three components each
cannot all be translates. Rationality is required after translations summing to zero.
The weaker statement `QuarterTheorem` follows by `quarterSmall_imp`. -/
def QuarterTheoremSmall : Prop :=
  ∀ (m n l : ℕ) (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ) (cC ℓC : Fin l → ℝ),
    let A := ⋃ i, arc (4:ℝ) (cA i) (ℓA i)
    let B := ⋃ i, arc (4:ℝ) (cB i) (ℓB i)
    let C := ⋃ i, arc (4:ℝ) (cC i) (ℓC i)
    IsArcUnion (4:ℝ) A m true → IsArcUnion (4:ℝ) B n true → IsArcUnion (4:ℝ) C l true →
    (∀ i, 0 < ℓA i) → (∀ i, 0 < ℓB i) → (∀ i, 0 < ℓC i) →
    @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) A = 1 →
    @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) B = 1 →
    @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) C = 1 →
    (0 : AddCircle (4:ℝ)) ∉ openArcs (4:ℝ) cA ℓA + openArcs (4:ℝ) cB ℓB + openArcs (4:ℝ) cC ℓC →
    m ≤ n → n ≤ l →
    (∀ t : AddCircle (4:ℝ), t +ᵥ A = A → t = 0) →
    (∀ t : AddCircle (4:ℝ), t +ᵥ B = B → t = 0) →
    (∀ t : AddCircle (4:ℝ), t +ᵥ C = C → t = 0) →
    (∃ s₁ s₂ s₃ : ℝ, s₁ + s₂ + s₃ = 0 ∧
      (∀ i, (∃ q : ℚ, cA i + s₁ = q) ∧ ∃ q : ℚ, ℓA i = q) ∧
      (∀ i, (∃ q : ℚ, cB i + s₂ = q) ∧ ∃ q : ℚ, ℓB i = q) ∧
      (∀ i, (∃ q : ℚ, cC i + s₃ = q) ∧ ∃ q : ℚ, ℓC i = q)) →
    3 ≤ m →
    -- not three mutual translates when all counts are three
    (m = 3 → l = 3 → ¬ ((∃ t : AddCircle (4:ℝ), B = t +ᵥ A) ∧ ∃ t : AddCircle (4:ℝ), C = t +ᵥ A)) →
    ∃ d : ℕ, 0 < d ∧ InArc (4:ℝ) (dil d A) 2 ∧ InArc (4:ℝ) (dil d B) 2 ∧ InArc (4:ℝ) (dil d C) 2

/-- The bridge in the form the source supports. -/
def BridgeTheoremSmall : Prop :=
  CirclePlan.CircleTheorem → QuarterTheoremSmall → LargePrimeTheorem

/-- Sanity: the strengthened quarter statement implies the one in `P/Statement.lean`
(`m ≥ 5` excludes the translate clause, and the extra hypotheses are simply dropped). -/
theorem quarterSmall_imp : QuarterTheoremSmall → CirclePlan.QuarterTheorem := by
  intro h m n l cA ℓA cB ℓB cC ℓC _ _ _ hA hB hC hA' hB' hC' vA vB vC h0 hmn hnl _ pA pB pC hq h5 _
  exact h m n l cA ℓA cB ℓB cC ℓC hA hB hC hA' hB' hC' vA vB vC h0 hmn hnl pA pB pC hq
    (by omega) (fun h3 => absurd h3 (by omega))

/-- A bridge using only Theorem B would also suffice for `BridgeTheoremSmall`. -/
theorem bridge_imp_small : BridgeTheorem → BridgeTheoremSmall :=
  fun h hc hq => h hc (quarterSmall_imp hq)

/-- Quantifiers in the large-prime theorem. -/
example : LargePrimeTheorem ↔
    ∃ P0 : ℕ, ∀ (p : ℕ) (hp : p.Prime), P0 ≤ p → @LowDensity.Conjecture12 p ⟨hp⟩ := Iff.rfl

/-! ### Corollaries for finite sets -/

/-- **Corollary (A = B)**, paper `cor:AAintro`: at every sufficiently large prime, if
`|2A| ≤ 3|A| − 4` and `|A| ≤ p/4 + 1`, then `A` lies in a progression of difference `d ≠ 0` with at most
`|2A| − |A| + 1` terms and `2A` contains a progression of difference `d` with `2|A| − 1` terms. -/
def CorollaryAA : Prop :=
  ∃ P0 : ℕ, ∀ (p : ℕ) (hp : p.Prime), P0 ≤ p → letI : Fact p.Prime := ⟨hp⟩; ∀ A : Finset (ZMod p),
    ((A + A).card : ℤ) ≤ 3 * A.card - 4 → 4 * (A.card : ℤ) ≤ p + 4 →
    ∃ d : ZMod p, d ≠ 0 ∧
      LowDensity.CoveredBy d ((A + A).card - A.card + 1) A ∧
      ∃ a : ZMod p, ∀ i : ℕ, i < 2 * A.card - 1 → a + (i : ZMod p) * d ∈ A + A

/-- **Corollary (A = B, full range)**, paper l.1032–1033: Conjecture 1.2 with `B = A` at every large
prime. -/
def CorollaryAAFull : Prop :=
  ∃ P0 : ℕ, ∀ (p : ℕ) (hp : p.Prime), P0 ≤ p → letI : Fact p.Prime := ⟨hp⟩; ∀ A : Finset (ZMod p),
    LowDensity.Hyp A A → LowDensity.Concl A A

/-- **Critical pair without corrections**, the form used in the paper's proof of `cor:unequal`
(l.995–1001: "the hypotheses of Conjecture 1.2 hold whatever δ_B, δ_C are"): if `|B| ≥ r + 4` and
`|C| = p − |A + B| ≥ r + 4`, the conclusion of Conjecture 1.2 holds, at every large prime. -/
def CriticalPairStrict : Prop :=
  ∃ P0 : ℕ, ∀ (p : ℕ) (hp : p.Prime), P0 ≤ p → letI : Fact p.Prime := ⟨hp⟩; ∀ A B : Finset (ZMod p),
    A.Nonempty → B.Nonempty → A + B ≠ Finset.univ → B.card ≤ A.card →
    (B.card : ℤ) ≥ LowDensity.excess A B + 4 →
    (p : ℤ) - (A + B).card ≥ LowDensity.excess A B + 4 →
    LowDensity.Concl A B

end BridgePlan
