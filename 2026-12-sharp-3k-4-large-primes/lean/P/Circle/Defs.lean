import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import P.TripleFloor

/-!
# Circle/Defs — arc lists, windows, strict and good trios, carries (BLUEPRINT D0.1–D0.5)

## Conventions fixed here (UNCLEAR.md)

* **U1 (degenerate arcs).** `ArcList` arcs are *nondegenerate* (`b i < e i`): every object of §1–§5
  after the enlargement step has positive-length arcs. The theorem statement itself, which allows
  singletons, is `CirclePlan.CircleTheorem` in `P/Statement.lean`.
* **Lifts.** An arc list of length `m` on `𝕋 = UnitAddCircle` is given by real lifts `[b i, e i]` in
  cyclic order inside one period: `b i < e i`, `e i < b j` for `i < j`, and `e j < b i + 1` for all
  `i, j`. Lists are indexed by `Fin m` in increasing order of starts.
* **Interiors.** "Interior" always means the union of the open arcs `(b i, e i)`; for disjoint
  nondegenerate closed arcs this is the topological interior (not needed as a lemma here).
* **U5 (avoidance on lifts).** For three lists, `LiftAvoid` says no integer is a sum of points of three
  open arcs, one from each list. This is the only form of avoidance used by §2 (QUARTER.md l.29–35),
  and `carry_bounds` derives from it `K ≤ Σb < Σe ≤ K+1` with `K = ⌊Σb⌋` (leaf (a)).
* **Masses** are `Σ (e i − b i)` (real numbers); `volume` on `𝕋` is connected to them separately
  (`CirclePlan.volume_arc` in `P/Statement.lean`).
-/

open Set Pointwise

noncomputable section

namespace Circle

/-- the unit circle `ℝ/ℤ` -/
abbrev 𝕋 := UnitAddCircle

/-- An arc list of length `m` on `𝕋`, by lifts in cyclic order. -/
structure ArcList (m : ℕ) where
  b : Fin m → ℝ
  e : Fin m → ℝ
  pos : ∀ i, b i < e i
  ordered : ∀ i j, i < j → e i < b j
  wrap : ∀ i j, e j < b i + 1

namespace ArcList

variable {m : ℕ} (X : ArcList m)

/-- the closed arcs as a subset of `𝕋` -/
def toSet : Set 𝕋 := ⋃ i, ((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i)

/-- the open arcs as a subset of `𝕋` -/
def interiorSet : Set 𝕋 := ⋃ i, ((↑) : ℝ → 𝕋) '' Ioo (X.b i) (X.e i)

/-- total mass -/
def mass : ℝ := ∑ i, (X.e i - X.b i)

/-- widths -/
def width (i : Fin m) : ℝ := X.e i - X.b i

lemma width_pos (i : Fin m) : 0 < X.width i := sub_pos.2 (X.pos i)

end ArcList

/-- `X` lies in a closed arc of `𝕋` of length `ℓ` -/
def InArc (X : Set 𝕋) (ℓ : ℝ) : Prop := ∃ c : ℝ, X ⊆ ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ)

/-- dilation by a positive integer -/
def dil (h : ℕ) (X : Set 𝕋) : Set 𝕋 := (fun x => h • x) '' X

/-- Three arc lists (the lists `A, B, C` of the trio). -/
structure Trio (m₁ m₂ m₃ : ℕ) where
  A : ArcList m₁
  B : ArcList m₂
  C : ArcList m₃

namespace Trio

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- deficit `d = 1 − a − b − c` -/
def deficit : ℝ := 1 - T.A.mass - T.B.mass - T.C.mass

/-- the three set-level avoidance conditions of trios.md l.5 -/
def Avoid : Prop :=
  (0 : 𝕋) ∉ T.A.toSet + T.B.toSet + T.C.interiorSet ∧
  (0 : 𝕋) ∉ T.A.toSet + T.B.interiorSet + T.C.toSet ∧
  (0 : 𝕋) ∉ T.A.interiorSet + T.B.toSet + T.C.toSet

/-- **strict trio** (trios.md l.3–8) -/
def Strict : Prop :=
  T.Avoid ∧ T.deficit < T.A.mass ∧ T.deficit < T.B.mass ∧ T.deficit < T.C.mass

/-- **good** (trios.md l.9): one multiplier puts the lists in windows of lengths mass + deficit -/
def Good : Prop :=
  ∃ h : ℕ, 0 < h ∧ InArc (dil h T.A.toSet) (T.A.mass + T.deficit) ∧
    InArc (dil h T.B.toSet) (T.B.mass + T.deficit) ∧ InArc (dil h T.C.toSet) (T.C.mass + T.deficit)

/-- total component count -/
def count (_T : Trio m₁ m₂ m₃) : ℕ := m₁ + m₂ + m₃

/-- avoidance on lifts (U5): no integer is a sum of points of three open arcs -/
def LiftAvoid : Prop :=
  ∀ i j k, ∀ x₁ ∈ Ioo (T.A.b i) (T.A.e i), ∀ x₂ ∈ Ioo (T.B.b j) (T.B.e j),
    ∀ x₃ ∈ Ioo (T.C.b k) (T.C.e k), ∀ n : ℤ, x₁ + x₂ + x₃ ≠ n

/-- the carries `K_{ijk} = ⌊b_i + b_j + b_k⌋` (PROOF.md l.104–105) -/
def K (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : ℤ := ⌊T.A.b i + T.B.b j + T.C.b k⌋

/-- `K ≤ Σb < Σe ≤ K+1` (QUARTER.md l.29–35, PROOF.md l.105–106), from leaf (a). -/
theorem carry_bounds (h : T.LiftAvoid) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    (T.K i j k : ℝ) ≤ T.A.b i + T.B.b j + T.C.b k ∧
      T.A.b i + T.B.b j + T.C.b k < T.A.e i + T.B.e j + T.C.e k ∧
      T.A.e i + T.B.e j + T.C.e k ≤ T.K i j k + 1 :=
  triple_floor_bounds _ _ _ _ _ _ (T.A.pos i) (T.B.pos j) (T.C.pos k) (h i j k)

/-- equal masses (balanced) -/
def Balanced : Prop := T.A.mass = T.B.mass ∧ T.B.mass = T.C.mass

/-- the counts in increasing order satisfy `m₃/m₁ + m₃/m₂ < 3` (PROOF.md l.43–45) -/
def CountRatio (_T : Trio m₁ m₂ m₃) : Prop :=
  ∀ p q r : ℕ, ({p, q, r} : Multiset ℕ) = {m₁, m₂, m₃} → p ≤ q → q ≤ r →
    (r : ℝ) / p + (r : ℝ) / q < 3

/-- all endpoints rational (after the translations of B1.10 have been applied) -/
def Rational : Prop :=
  (∀ i, (∃ q : ℚ, T.A.b i = q) ∧ ∃ q : ℚ, T.A.e i = q) ∧
  (∀ j, (∃ q : ℚ, T.B.b j = q) ∧ ∃ q : ℚ, T.B.e j = q) ∧
  (∀ k, (∃ q : ℚ, T.C.b k = q) ∧ ∃ q : ℚ, T.C.e k = q)

/-- left contacts: triples of starts summing to an integer -/
def LeftContact (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : Prop :=
  T.A.b i + T.B.b j + T.C.b k = T.K i j k

/-- right contacts: triples of ends summing to `K + 1` -/
def RightContact (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : Prop :=
  T.A.e i + T.B.e j + T.C.e k = T.K i j k + 1

/-- incidence row of a triple in `ℝ^{m₁} × ℝ^{m₂} × ℝ^{m₃}` -/
def incidence (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : (Fin m₁ ⊕ Fin m₂ ⊕ Fin m₃) → ℝ :=
  Sum.elim (Pi.single i 1) (Sum.elim (Pi.single j 1) (Pi.single k 1))

/-- the left (resp. right) contact incidence rank equals `count − 2` -/
def FullRank (_T : Trio m₁ m₂ m₃) (contact : Fin m₁ → Fin m₂ → Fin m₃ → Prop) : Prop :=
  Module.finrank ℝ (Submodule.span ℝ
    {r | ∃ i j k, contact i j k ∧ r = Trio.incidence i j k}) = m₁ + m₂ + m₃ - 2

/-- uniform matching (trios.md l.15): a probability on contact triples with uniform marginals -/
def UniformMatching (_T : Trio m₁ m₂ m₃) (contact : Fin m₁ → Fin m₂ → Fin m₃ → Prop) : Prop :=
  ∃ w : Fin m₁ → Fin m₂ → Fin m₃ → ℝ, (∀ i j k, 0 ≤ w i j k) ∧
    (∀ i j k, w i j k ≠ 0 → contact i j k) ∧
    (∀ i, ∑ j, ∑ k, w i j k = 1 / m₁) ∧ (∀ j, ∑ i, ∑ k, w i j k = 1 / m₂) ∧
    (∀ k, ∑ i, ∑ j, w i j k = 1 / m₃)

end Trio

end Circle
