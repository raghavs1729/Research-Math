import P.Bridge.HalfTurnStatements
import P.Bridge.ExtremalStatements
import P.Bridge.FiniteStatements
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Block `HalfA` (first half of B3 HalfTurn): interface with the second half

Definitions and statements (as `Prop`s, proved in the accompanying modules) of the first half of §2
(items 2.4–2.7: LIMITFORMS, TIPS, ENDPOINT, SMOOTH, HIGHSPARSE, HIGHGAP, DENSEFOUR, THREERESIDUES)
that the second half (QUARTERTRANSFER, SEAM, HIGHINTERVAL, NOSHORT, QONE, TAILPRICE, CONTAINED,
HALFTURN) uses. Proofs are in the other files of `P/Bridge/HalfA/`; each proved statement is exported as
a theorem `<name>_proved : <Name>Stmt`.

**The finite setting.** A *lifted trio* at a prime `p` (`LiftCfg p`): three integer sets
`S i ⊆ [0, L i]` with both endpoints occupied, `L i < p`, and an integer lift `q` of the forbidden sum:
no `x + y + z ≡ q (mod p)`. It is a lift of sides `X : Fin 3 → Finset (ZMod p)` (`IsLiftOf`) if
`X i = d • S i + t i` for a common `d ≠ 0`, with `q d + Σ t i = 0` (then `0 ∉ X 0 + X 1 + X 2` is the
avoidance of `q`). Notation of LIMITFORMS/TIPS: `r = p − Σ|S i|`, `D i = L j + L k − p`,
`P = Σ L − p`, `E i = L i − |S i| − r`, upper deficits `L i − S i`.
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan

namespace HalfA

open LowDensity

/-- A lifted trio at `p` (LIMITFORMS l.7–9, TIPS l.7–9). -/
structure LiftCfg (p : ℕ) where
  S : Fin 3 → Finset ℤ
  L : Fin 3 → ℤ
  q : ℤ
  sub : ∀ i, ∀ x ∈ S i, 0 ≤ x ∧ x ≤ L i
  zero_mem : ∀ i, (0 : ℤ) ∈ S i
  L_mem : ∀ i, L i ∈ S i
  L_lt : ∀ i, L i < p
  avoid : ∀ x ∈ S 0, ∀ y ∈ S 1, ∀ z ∈ S 2, ¬ ((p : ℤ) ∣ x + y + z - q)

namespace LiftCfg

variable {p : ℕ} (c : LiftCfg p)

/-- Size of side `i`. -/
def sz (i : Fin 3) : ℤ := (c.S i).card

/-- `r = p − Σ |S i|`. -/
def r : ℤ := p - c.sz 0 - c.sz 1 - c.sz 2

/-- `P = Σ L − p`. -/
def P : ℤ := c.L 0 + c.L 1 + c.L 2 - p

/-- `D i = L j + L k − p` (the `D` of the side *not* involved; `D_X` of LIMITFORMS). -/
def D (i : Fin 3) : ℤ := c.P - c.L i

/-- `E i = L i − |S i| − r`. -/
def E (i : Fin 3) : ℤ := c.L i - c.sz i - c.r

/-- `max_i E i`. -/
def maxE : ℤ := max (c.E 0) (max (c.E 1) (c.E 2))

/-- `W = 1 + |q| + max_i |E i|` (LIMITFORMS l.23). -/
def W : ℤ := 1 + |c.q| + max |c.E 0| (max |c.E 1| |c.E 2|)

/-- Upper deficits of side `i` in `[a, b]`: `(L i − S i) ∩ [a, b]`. -/
def defic (i : Fin 3) (a b : ℤ) : Finset ℤ :=
  ((c.S i).image (fun x => c.L i - x)).filter (fun v => a ≤ v ∧ v ≤ b)

/-- `X` is a lift of the sides `X` in a common direction. -/
def IsLiftOf [Fact p.Prime] (X : Fin 3 → Finset (ZMod p)) : Prop :=
  ∃ d : ZMod p, d ≠ 0 ∧ ∃ t : Fin 3 → ZMod p,
    (∀ i, X i = (c.S i).image (fun z : ℤ => d * (z : ZMod p) + t i)) ∧
    (c.q : ZMod p) * d + t 0 + t 1 + t 2 = 0

end LiftCfg

/-- Circular distance of an integer to `0` modulo `p`. -/
def cdist (p : ℕ) (u : ℤ) : ℤ := min (u % (p : ℤ)) ((p : ℤ) - u % (p : ℤ))

/-! ### Finite statements (explicit constants) -/

/-- **ENDPOINT** (ENDPOINT l.7–9; LARGEPRIMES l.217–218): in a lifted extremal failure
the forbidden lift is within `2^(10^12) · max E` of one of the two endpoints of `[0, P]`.
Here `10 ≤ r`. -/
def EndpointStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p), Extremal A B C →
    c.IsLiftOf (side A B C) → 10 ≤ trioR A B C →
      min (cdist p c.q) (cdist p (c.q - c.P)) ≤ 2 ^ (10 ^ 12) * c.maxE

/-- **Pair bound** (LIMITFORMS l.19–21, "the initial two reflections"; Lemma T): for a lifted trio
with `0 ≤ q < p` and all `D i ≥ 0`, if every `|2 L i − p| ≤ δ` then `2(|S 1| + |S 2|) ≤ p + 8δ + 4`.
Purely finite; no extremality. -/
def PairSizeStmt : Prop :=
  ∀ (p : ℕ) (c : LiftCfg p) (δ : ℤ), 0 ≤ c.q → c.q < p → (∀ i, 0 ≤ c.D i) →
    (∀ i, |2 * c.L i - p| ≤ δ) → 2 * (c.sz 1 + c.sz 2) ≤ p + 8 * δ + 4

/-- **Sizes** (LIMITFORMS l.21, LARGEPRIMES l.215–217): in a lifted extremal failure whose three
diameters satisfy `|2 L i − p| ≤ δ`, every `|4 |S i| − p| ≤ 32 δ + 7`. -/
def SizesStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p) (δ : ℤ), Extremal A B C →
    c.IsLiftOf (side A B C) → (∀ i, |2 * c.L i - p| ≤ δ) → ∀ i, |4 * c.sz i - p| ≤ 32 * δ + 7

/-! ### Sequence statements (along the fixed ultrafilter `Uf`) -/

/-- The common setting of §2.5–2.12 (LIMITFORMS l.7, HIGHGAP l.9, HIGHSPARSE l.7): a lift of the sides
of `F` with diameters `p/2 + o(p)`, sizes `p/4 + o(p)` and forbidden lift `q = o(p)`. -/
structure HalfSetting (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) : Prop where
  lift : ∀ᶠ n in Uf, letI := F.fact n; (c n).IsLiftOf (fun i => F.X i n)
  diam : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i, |((c n).L i : ℝ) - F.p n / 2| ≤ ε * F.p n
  size : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i, |((c n).sz i : ℝ) - F.p n / 4| ≤ ε * F.p n
  qsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, |((c n).q : ℝ)| ≤ ε * F.p n

/-- Every side converges in measure to `[0, 1/4]` on scale `p` (LIMITFORMS l.43, the hand-off to
QUARTERTRANSFER): `|S i △ [0, ⌊p/4⌋]| = o(p)`. -/
def QuarterLimit (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i,
    ((((c n).S i \ Icc 0 ((F.p n : ℤ) / 4)).card + (Icc 0 ((F.p n : ℤ) / 4) \ (c n).S i).card : ℕ) : ℝ)
      ≤ ε * F.p n

/-- **LIMITFORMS + THREERESIDUES** (items 2.4–2.7; LARGEPRIMES l.208–242): a sequence of extremal
failures with three half-turn diameters has, along `Uf`, a lift in the common setting with
`0 < |q| ≤ 2^(10^12) · max E` (ENDPOINT) in which every side converges in measure to the quarter
interval. This is the input of QUARTERTRANSFER (2.8). -/
def LimitFormsStmt : Prop :=
  ∀ F : FailSeq, HalfTurn F → ∃ c : (n : ℕ) → LiftCfg (F.p n), HalfSetting F c ∧
    (∀ᶠ n in Uf, (c n).q ≠ 0 ∧ |(c n).q| ≤ 2 ^ (10 ^ 12) * (c n).maxE) ∧ QuarterLimit F c

/-- **HIGHGAP** (HIGHGAP l.9–11): in the common setting, sides cannot each have a fixed
essentially empty interval followed by a fixed essentially full interval inside `(0, 1/2)`. -/
def HighGapStmt : Prop :=
  ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), HalfSetting F c →
    ∀ α β γ δ : Fin 3 → ℝ, (∀ i, 0 < α i ∧ α i < β i ∧ β i ≤ γ i ∧ γ i < δ i ∧ δ i < 1 / 2) →
    (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i,
      ((((c n).S i).filter (fun x : ℤ => α i * F.p n < (x : ℝ) ∧ (x : ℝ) < β i * F.p n)).card : ℝ) ≤ ε * F.p n) →
    (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i,
      (((Icc ⌈γ i * F.p n⌉ ⌊δ i * F.p n⌋) \ (c n).S i).card : ℝ) ≤ ε * F.p n) →
    False

/-- **HIGHSPARSE** (HIGHSPARSE l.7–11, weak form; the exact cut is the case of no deficit
above `N/2`): in the common setting with `q ≤ C · max E`, there is no cut `N = o(p)` with `N / W → ∞`
through which all upper deficits are multiples of a common `d ≥ 2` and only `o(W)` of them (over the
three sides) lie in `(N/2, N]`. -/
def HighSparseStmt : Prop :=
  ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), HalfSetting F c →
    (∃ C : ℝ, ∀ᶠ n in Uf, ((c n).q : ℝ) ≤ C * (c n).maxE) →
    ∀ (N d : ℕ → ℕ),
    (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (N n : ℝ) ≤ ε * F.p n) →
    (∀ M : ℝ, ∀ᶠ n in Uf, M * (c n).W ≤ N n) →
    (∀ᶠ n in Uf, 2 ≤ d n) →
    (∀ᶠ n in Uf, ∀ i, ∀ v ∈ (c n).defic i 0 (N n), (d n : ℤ) ∣ v) →
    (∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
      ((∑ i, ((c n).defic i (N n / 2 + 1) (N n)).card : ℕ) : ℝ) ≤ ε * (c n).W) →
    False

end HalfA

end BridgePlan
