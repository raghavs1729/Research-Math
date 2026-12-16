/-
STATEMENT FILE (step A).  Compiles with the pinned mathlib (Lean v4.37.0-rc2). Definitions only;
nothing is proved here. Independent audit: AUDIT (no mismatch found).

Source: D. J. Grynkiewicz, "The 3k-4 Theorem modulo a Prime: ...", arXiv:2402.15028v1, Conjecture 1.2 (p. 3); journal: Mathematika 71 (2025), doi 10.1112/mtk.70030.
The TeX source of v1 was fetched and compared with this file on 2026-12-15.

The author calls the two δ corrections "still tentative" (p. 3); this file follows v1 of the
arXiv text exactly.  Reading choices (each attacked by the independent statement audits):
* G = ZMod p, p prime.  Sets are `Finset (ZMod p)`.
* r is the INTEGER |A+B| - |A| - |B| (it can be -1).
* C = -(G \ (A+B)).
* "Arithmetic progression with difference d containing X, of length ≤ L" is encoded as
  X ⊆ {a + i·d : 0 ≤ i < n} with n ≤ L.  We require the common difference d ≠ 0.
  (With d = 0 a progression is a single point; under the hypotheses every set has at
  least 2 elements when r ≥ -1, so allowing d = 0 would not change the statement.
  A one-point progression has every difference, as in the paper.)
* δ_X is 1 if (r ≥ 0 and X is a translate of Y or of Z), or if (r ≥ 2, Y and Z are
  translates of each other and |Y| = |Z| = r+4); otherwise 0.  Both tentative corrections kept.
-/
import Mathlib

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

/-- TARGET 1: the conjecture whenever `p ≥ K (r+3)`.  Proved with no hypotheses for `K = 230`
(`lowDensity_230_unconditional`, `MainZ.lean`).  The files `Final.lean` … `Final6.lean` contain
earlier, conditional versions (`K = 3000`, `1200`, `1040`, `600`, `570`, `230`). -/
def LowDensityTarget (K : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → (K : ℤ) * (excess A B + 3) ≤ p → Concl A B

/-- TARGET 2 (corollary of TARGET 1, since the hypotheses give `r + 3 ≤ |B|`). -/
def SmallSetTarget (K : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → K * B.card ≤ p → Concl A B

/-- TARGET 3: the conjecture for excess `r ≤ 3` at every prime. -/
def SmallExcessTarget : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → excess A B ≤ 3 → Concl A B

end LowDensity
