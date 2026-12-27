import P.Bridge.Statement
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Shared definitions of the bridge

Part 1 uses the low-density definitions (`Avoids`, `trioR`, `Admissible`, `Solved`, `TrioConjecture`, `PairCover`, `Prop211`,
`Bad`, `squares`, `Extremal`, `chi`, `ovl`, `trip`; definitions only). The equivalences with `LowDensityLib` are given in `Assemble/LowDensityProof.lean`.

Part 2 (namespace `BridgePlan`) defines runs, exits, lifts
and projection loss (§2), sequences of extremal failures and the fixed ultrafilter,
and the limit data of §3 on the ambient product of circles.
-/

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

/-- Two sets lie in progressions with difference `d` whose numbers of terms sum to at most `p+1`. -/
def PairCover (d : ZMod p) (Y Z : Finset (ZMod p)) : Prop :=
  ∃ (a b : ZMod p) (n m : ℕ), n + m ≤ p + 1 ∧
    Y ⊆ (Finset.range n).image (fun i : ℕ => a + (i : ZMod p) * d) ∧
    Z ⊆ (Finset.range m).image (fun i : ℕ => b + (i : ZMod p) * d)

/-- WORKING HYPOTHESIS (not itself the published statement).  For excess `r ≥ 0` this is
arXiv:2402.15028v1, Proposition 2.11, (3) ⇒ (1), for the pair `(B, C)` of an admissible trio
(`Admissible` then assumes at least as much as the proposition).  For `r = -1` the proposition's own
δ is larger than ours, so those instances are NOT covered by the citation; they follow from
Vosper's theorem.  `Inputs.lean` derives this hypothesis from the published form
`Prop211Published` (r ≥ 0 only) together with `KnownSmallExcess`; the final theorems assume only
those two. -/
def Prop211 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B C : Finset (ZMod p), Admissible A B C →
    (∃ d : ZMod p, d ≠ 0 ∧ PairCover d B C) → Solved (trioR A B C) A B C

/-- A failure of the trio form. -/
def Bad (A B C : Finset (ZMod p)) : Prop :=
  Admissible A B C ∧ ¬ Solved (trioR A B C) A B C

def squares (A B C : Finset (ZMod p)) : ℤ :=
  (A.card : ℤ) ^ 2 + (B.card : ℤ) ^ 2 + (C.card : ℤ) ^ 2

/-- A failure with least `r`, and among those the largest sum of squared sizes. -/
structure Extremal (A B C : Finset (ZMod p)) : Prop where
  bad : Bad A B C
  least : ∀ S U V : Finset (ZMod p), Bad S U V → trioR A B C ≤ trioR S U V
  greatest : ∀ S U V : Finset (ZMod p), Bad S U V → trioR S U V = trioR A B C →
    squares S U V ≤ squares A B C

/-- The character `x ↦ e(k x / p)` of `ZMod p`. -/
noncomputable def chi (k x : ZMod p) : ℂ := ZMod.stdAddChar (k * x)

/-- The overlap count `ρ_X(t) = |X ∩ (X + t)|` (the quantity bounded by `Extremal.overlap_le`). -/
def ovl (X : Finset (ZMod p)) (t : ZMod p) : ℕ := (X ∩ X.image (fun x => x + t)).card

/-- The Fourier coefficient `X̂(k) = ∑_{x ∈ X} e(kx/p)`. -/
noncomputable def fhat (X : Finset (ZMod p)) (k : ZMod p) : ℂ := ∑ x ∈ X, chi k x

/-- `F(t)`: the number of triples `(a, b, c) ∈ A × B × C` with `a + b + c = t`. -/
def trip (A B C : Finset (ZMod p)) (t : ZMod p) : ℕ :=
  ((A ×ˢ B ×ˢ C).filter (fun x => x.1 + x.2.1 + x.2.2 = t)).card

end LowDensity

namespace BridgePlan

open LowDensity Filter Topology MeasureTheory

/-! ## Part 2a: finite objects at a fixed prime (§1–§2, §8) -/

section Finite

variable {p : ℕ} [Fact p.Prime]

/-- Translate of a finite set. -/
def tr (X : Finset (ZMod p)) (t : ZMod p) : Finset (ZMod p) := X.image (fun x => x + t)

/-- Exits `v_X(d) = |(X + d) ∖ X|` (LARGEPRIMES l.93). -/
def exits (X : Finset (ZMod p)) (d : ZMod p) : ℕ := (tr X d \ X).card

/-- Number of runs of `X` in direction `d`: points `x ∈ X` with `x − d ∉ X` (l.147). -/
def runs (X : Finset (ZMod p)) (d : ZMod p) : ℕ := (X.filter (fun x => x - d ∉ X)).card

/-- `X` lies in a `d`-progression with at most `n + 1` terms, i.e. has `d`-diameter at most `n`. -/
def DiamLE (d : ZMod p) (X : Finset (ZMod p)) (n : ℕ) : Prop := CoveredBy d ((n : ℤ) + 1) X

/-- An integer lift of `U`: one integer per residue (l.163). -/
def IsLift (U' : Finset ℤ) (U : Finset (ZMod p)) : Prop :=
  U'.image (fun z : ℤ => (z : ZMod p)) = U ∧ U'.card = U.card

/-- Projection loss `e = |U' + V'| − |U + V|` of a pair of lifts (l.161–164). -/
def loss (U' V' : Finset ℤ) (U V : Finset (ZMod p)) : ℤ := ((U' + V').card : ℤ) - (U + V).card

/-- The three sides of a trio as a function of `Fin 3`. -/
def side (A B C : Finset (ZMod p)) : Fin 3 → Finset (ZMod p)
  | 0 => A
  | 1 => B
  | 2 => C

end Finite

/-! ## Part 2b: sequences of extremal failures and the fixed ultrafilter -/

/-- The fixed non-principal ultrafilter on the index set. -/
noncomputable abbrev Uf : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

/-- A sequence of extremal failures at strictly increasing primes, sizes sorted `a ≤ b ≤ c`. -/
structure FailSeq where
  p : ℕ → ℕ
  fact : ∀ n, Fact (p n).Prime
  mono : StrictMono p
  A : (n : ℕ) → Finset (ZMod (p n))
  B : (n : ℕ) → Finset (ZMod (p n))
  C : (n : ℕ) → Finset (ZMod (p n))
  extremal : ∀ n, @Extremal (p n) (fact n) (A n) (B n) (C n)
  sortedAB : ∀ n, (A n).card ≤ (B n).card
  sortedBC : ∀ n, (B n).card ≤ (C n).card

namespace FailSeq

variable (F : FailSeq)

/-- The excess at index `n`. -/
def r (n : ℕ) : ℤ := trioR (F.A n) (F.B n) (F.C n)

/-- Side `i` at index `n`. -/
def X (i : Fin 3) (n : ℕ) : Finset (ZMod (F.p n)) := side (F.A n) (F.B n) (F.C n) i

end FailSeq

/-- `f = o(g)` along the fixed ultrafilter. -/
def LittleO (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in Uf, |f n| ≤ ε * g n

/-! ## Part 2c: limit data on the ambient product of circles (§3) -/

/-- The ambient compact group `𝕋^ℕ`. -/
abbrev Amb := ℕ → UnitAddCircle

/-- Normalized counting measure of a finite set of grid points pushed to `Amb`, as a function on
continuous test functions: `(1/p) ∑_{x ∈ S} f (φ x)`. -/
noncomputable def gridAvg {p : ℕ} (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) (f : C(Amb, ℝ)) : ℝ :=
  (p : ℝ)⁻¹ * ∑ x ∈ S, f (φ x)

/-- The grid map of index `n` determined by frequencies `freq n j`: coordinate `j` of the image of
`x` is `freq n j · x / p_n mod 1` (LARGEPRIMES l.338–343: "map the grids by those characters"). -/
noncomputable def gridMap (F : FailSeq) (freq : (n : ℕ) → ℕ → ZMod (F.p n)) (n : ℕ) :
    ZMod (F.p n) →+ Amb :=
  letI := F.fact n
  { toFun := fun x j => ZMod.toAddCircle (freq n j * x)
    map_zero' := by funext j; simp
    map_add' := by intro x y; funext j; simp [mul_add] }

/-- The limit group with its Haar probability (LARGEPRIMES l.334–352): a closed connected subgroup
`G` of `Amb`, a translation-invariant probability `μ` carried by `G`, frequencies `freq n j` defining
the grid maps, whose normalized counting measures tend to `μ` along `Uf` and whose images tend to `G`
(Hausdorff/Vietoris convergence, stated by open sets). -/
structure LimitGroup (F : FailSeq) where
  G : AddSubgroup Amb
  closed : IsClosed (G : Set Amb)
  connected : IsConnected (G : Set Amb)
  μ : ProbabilityMeasure Amb
  carried : (μ : Measure Amb) (G : Set Amb)ᶜ = 0
  invariant : ∀ g ∈ G, (μ : Measure Amb).map (fun x => x + g) = μ
  freq : (n : ℕ) → ℕ → ZMod (F.p n)
  equidist : ∀ f : C(Amb, ℝ),
    Tendsto (fun n => letI := F.fact n; gridAvg (gridMap F freq n) Finset.univ f) Uf
      (𝓝 (∫ x, f x ∂(μ : Measure Amb)))
  hausdorff : ∀ U : Set Amb, IsOpen U → (G : Set Amb) ⊆ U →
    ∀ᶠ n in Uf, Set.range (gridMap F freq n) ⊆ U
  dense : ∀ U : Set Amb, IsOpen U → (U ∩ G).Nonempty →
    ∀ᶠ n in Uf, (U ∩ Set.range (gridMap F freq n)).Nonempty

/-- The grid maps of a limit group. -/
noncomputable abbrev LimitGroup.φ {F : FailSeq} (L : LimitGroup F) (n : ℕ) : ZMod (F.p n) →+ Amb :=
  gridMap F L.freq n

/-- Cores, densities and traces (LARGEPRIMES l.374–486). `D i` is the limit density set, `X i` the
core (support of `1_{D i} μ`), `O i` its interior, `K i` the trace (limit of the actual sides). -/
structure LimitCores (F : FailSeq) (L : LimitGroup F) where
  D : Fin 3 → Set Amb
  measD : ∀ i, MeasurableSet (D i)
  weak : ∀ i (f : C(Amb, ℝ)), Tendsto (fun n => gridAvg (L.φ n) (F.X i n) f) Uf
    (𝓝 (∫ x in D i, f x ∂(L.μ : Measure Amb)))
  K : Fin 3 → Set Amb
  traceIn : ∀ i (U : Set Amb), IsOpen U → K i ⊆ U →
    ∀ᶠ n in Uf, ((F.X i n : Set (ZMod (F.p n))).image (L.φ n)) ⊆ U
  traceDense : ∀ i (U : Set Amb), IsOpen U → (U ∩ K i).Nonempty →
    ∀ᶠ n in Uf, (U ∩ (F.X i n : Set (ZMod (F.p n))).image (L.φ n)).Nonempty
  compactK : ∀ i, IsCompact (K i)

namespace LimitCores

variable {F : FailSeq} {L : LimitGroup F} (Cr : LimitCores F L)

/-- The core `X_i = supp (1_{D_i} μ)` (l.408). -/
noncomputable def core (i : Fin 3) : Set Amb := ((L.μ : Measure Amb).restrict (Cr.D i)).support

/-- `O*_i = G ∖ supp (1_{G ∖ D_i} μ)` (l.409). -/
noncomputable def openCore (i : Fin 3) : Set Amb :=
  (L.G : Set Amb) \ ((L.μ : Measure Amb).restrict ((L.G : Set Amb) \ Cr.D i)).support

end LimitCores

/-- A set is regular closed: the closure of its interior. -/
def IsRegularClosed {α : Type*} [TopologicalSpace α] (S : Set α) : Prop := closure (interior S) = S

/-- A character of the limit group, given on the ambient product: a continuous homomorphism
`Amb → 𝕋` that is nonzero on `G`. Every continuous character of `G` arises so (4.0). -/
structure Character (G : AddSubgroup Amb) where
  χ : ContinuousAddMonoidHom Amb UnitAddCircle
  nontrivial : ∃ g ∈ G, χ g ≠ 0

/-- `S` lies in a closed window (arc) of length `ℓ` of the unit circle. -/
def InWindow (S : Set UnitAddCircle) (ℓ : ℝ) : Prop :=
  ∃ c : ℝ, S ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc c (c + ℓ)

end BridgePlan
