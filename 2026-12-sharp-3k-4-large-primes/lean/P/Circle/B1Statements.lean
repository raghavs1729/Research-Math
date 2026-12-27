import P.Circle.Defs
import P.Statement
import Mathlib.Topology.Connected.Clopen

/-!
# Circle/B1Statements — statements of BLUEPRINT B1.1–B1.12 (PROOF.md §1, trios.md)

The inputs are **named
hypotheses** (`Prop`s defined here and taken as arguments), never axioms:
* `CircleSumsetIneq` (MISSING M1) and `StripTheorem` (B1.5, finite/strip.md) — `lean/P/Kneser/`.

Conventions: those of `Circle/Defs.lean` (U1, U5). U4 is implemented by stating rectification for a
**prescribed** multiplier with generating labels (`rectification_prescribed`); the least-multiplier
form of trios.md l.25 is a corollary (`rectification_least`).
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Circle

/-! ### Library hypotheses (owned by `lean/P/Kneser/`) -/

/-- **M1** circle sumset inequality for finite unions of closed arcs (Raikov–Macbeath form). -/
def CircleSumsetIneq : Prop :=
  ∀ {m n : ℕ} (X : ArcList m) (Y : ArcList n), 0 < m → 0 < n →
    min 1 (ENNReal.ofReal X.mass + ENNReal.ofReal Y.mass) ≤ volume (X.toSet + Y.toSet)

/-- a finite union of positive-length closed intervals on the sheets of `ℝ × F`:
entries `(f, a, b)` stand for `[a,b] × {f}` with `a < b` -/
structure SheetIntervals (F : Type*) where
  pieces : Finset (F × ℝ × ℝ)
  pos : ∀ p ∈ pieces, p.2.1 < p.2.2

namespace SheetIntervals

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

def toSet (A : SheetIntervals F) : Set (ℝ × F) :=
  ⋃ p ∈ A.pieces, Icc p.2.1 p.2.2 ×ˢ {p.1}

/-- the mass for `Lebesgue × normalized counting` -/
def massOf (S : Set (ℝ × F)) : ENNReal :=
  (∑ f : F, volume {t : ℝ | (t, f) ∈ S}) / (Fintype.card F)

def sheets (A : SheetIntervals F) : Set F := (fun p : F × ℝ × ℝ => p.1) '' A.pieces

/-- horizontal span `max − min` of the first coordinates -/
def span (A : SheetIntervals F) : ℝ :=
  sSup (Prod.fst '' A.toSet) - sInf (Prod.fst '' A.toSet)

end SheetIntervals

/-- **B1.5 strip theorem** (finite/strip.md l.3–11), as owned by `lean/P/Kneser/`. -/
def StripTheorem : Prop :=
  ∀ (F : Type) [AddCommGroup F] [Fintype F] [DecidableEq F] (A B : SheetIntervals F),
    A.pieces.Nonempty → B.pieces.Nonempty →
    AddSubgroup.closure ({x | ∃ f ∈ A.sheets, ∃ f' ∈ A.sheets, x = f - f'} ∪
      {x | ∃ f ∈ B.sheets, ∃ f' ∈ B.sheets, x = f - f'}) = ⊤ →
    let a := (SheetIntervals.massOf A.toSet).toReal
    let b := (SheetIntervals.massOf B.toSet).toReal
    let d := (SheetIntervals.massOf (A.toSet + B.toSet)).toReal - a - b
    d < min a b →
    A.span ≤ a + d ∧ B.span ≤ b + d ∧
      ∃ c : ℝ, Icc c (c + a + b) ×ˢ (univ : Set F) ⊆ A.toSet + B.toSet

/-! ### B1.1 -/

/-! ### B1.2–B1.3 enlargement and limit -/

/-- arc lists in which singletons are allowed (U1), for the theorem's input only -/
structure WArcList (m : ℕ) where
  b : Fin m → ℝ
  e : Fin m → ℝ
  le : ∀ i, b i ≤ e i
  ordered : ∀ i j, i < j → e i < b j
  wrap : ∀ i j, e j < b i + 1

def WArcList.toSet {m : ℕ} (X : WArcList m) : Set 𝕋 := ⋃ i, ((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i)
def WArcList.mass {m : ℕ} (X : WArcList m) : ℝ := ∑ i, (X.e i - X.b i)

/-! ### B1.4 rectification (U4: prescribed multiplier) -/

/-- sheet labels of `X` for multiplier `h` relative to a window start `c` with `hX ⊆ [hc, hc+u]`:
`j ∈ ℤ/h` such that some lift `t` of a point of `X` has `h t − h c − j ∈ [0, u]`. -/
def labels (h : ℕ) (c u : ℝ) (X : Set 𝕋) : Set (ZMod h) :=
  {j | ∃ t : ℝ, ((t : 𝕋) ∈ X) ∧ ∃ k : ℤ, (k : ZMod h) = j ∧ h * t - h * c - k ∈ Icc 0 u}

/-! ### B1.6–B1.11 the matched minimum -/

/-- bad strict trio of minimal total count among bad strict trios **with three nonempty lists**
(degenerate trios with an empty list can be strict and bad, e.g. `A = ∅`, `B = [0,0.6]`,
`C = [0.1,0.6]`; minimizing over them would be wrong — sanity pass) -/
def MinimalBad {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) : Prop :=
  0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧ T.Strict ∧ ¬ T.Good ∧
    ∀ (n₁ n₂ n₃ : ℕ) (T' : Trio n₁ n₂ n₃), 0 < n₁ → 0 < n₂ → 0 < n₃ → T'.Strict → ¬ T'.Good →
      m₁ + m₂ + m₃ ≤ n₁ + n₂ + n₃

/-- `F = a + b + c + min(a,b,c)` (trios.md l.47–49) -/
def Trio.Fval {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) : ℝ :=
  T.A.mass + T.B.mass + T.C.mass + min T.A.mass (min T.B.mass T.C.mass)

/-- the record produced by §1 (B1.11) -/
structure MatchedMinimum (m₁ m₂ m₃ : ℕ) where
  T : Trio m₁ m₂ m₃
  minimal : MinimalBad T
  balanced : T.Balanced
  quarter_lt : 1 / 4 < T.A.mass
  le_third : T.A.mass ≤ 1 / 3
  counts : 2 ≤ m₁ ∧ 2 ≤ m₂ ∧ 2 ≤ m₃
  ratio : T.CountRatio
  liftAvoid : T.LiftAvoid
  rational : T.Rational
  leftRank : T.FullRank T.LeftContact
  rightRank : T.FullRank T.RightContact
  leftMatch : T.UniformMatching T.LeftContact
  rightMatch : T.UniformMatching T.RightContact

end Circle
