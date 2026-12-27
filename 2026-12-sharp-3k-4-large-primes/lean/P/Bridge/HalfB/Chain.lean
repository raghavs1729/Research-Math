import P.Bridge.HalfTurnStatements
import P.Bridge.HalfB.Defs

/-!
# Block `HalfB`: `no_halfTurn` reduced to the lemma statements (LARGEPRIMES l.206–298)

The chain of LARGEPRIMES §2 after the first half:

1. first half (LIMITFORMS, TIPS, ENDPOINT, SMOOTH, HIGHSPARSE, HIGHGAP, DENSEFOUR, THREERESIDUES): a half turn gives normalized configurations with occupied endpoints, `L = p/2 + o(p)`,
   sizes `p/4 + o(p)`, `0 < |q| = O(max E) = o(p)`, sides converging in measure to `[0, 1/4]`
   (`QInput`; LIMITFORMS l.7–8, 43, 47, 58; QUARTERTRANSFER l.7): exactly the first half's
   `HalfA.LimitFormsStmt` (copied in `HalfAI.lean`).
2. QUARTERTRANSFER (l.243–250): clean profile with an exact cut, all endpoint errors `o(N)`, and the
   low-end inequality (`QTOut`). Statement `QuarterTransferStmt`.
3. SEAM (l.251–252): `q < 0` excluded. Statement `SeamStmt`.
4. `q = 0` excluded by the occupied origins (l.252). **Proved** below.
5. QONE (l.267–273), using NOSHORT, HIGHINTERVAL/HIGHSPARSE: `q = 1` excluded. Statement `QoneStmt`.
6. TAILPRICE, CONTAINED, HALFTURN (l.274–294), using NOSHORT: `q ≥ 2` excluded. Statement `QgeTwoStmt`.

Steps 2, 3, 5, 6 are the lemma files of this half; their finite cores are stated in the other files of
this folder. All "o(·)" are along `Uf`. In `CleanCut` every `o(N)` error is replaced
by `N / k` for a free constant `k`: the source's single cut `N = o(p)` with all errors `o(N)` gives
`CleanCut k` eventually for every fixed `k`, and each finite lemma names the `k` it needs.
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

variable {F : FailSeq}

open HalfAI in
/-- Output of the first half = hypotheses of QUARTERTRANSFER (l.7 there) = the conclusion of the first
half's `LimitFormsStmt` (`HalfAI.lean`): lift with diameters `p/2 + o(p)`, sizes `p/4 + o(p)`,
`q = o(p)`; `0 < |q| ≤ 2^(10^12) max E`; convergence in measure to `[0, 1/4]`. -/
def QInput (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) : Prop :=
  HalfSetting F c ∧ (∀ᶠ n in Uf, (c n).q ≠ 0 ∧ |(c n).q| ≤ 2 ^ (10 ^ 12) * (c n).maxE) ∧
    QuarterLimit F c

/-- A clean exact cut of width `N` with every error at most `N / k` (QUARTERTRANSFER l.37, 77;
LIMITFORMS l.47–49): `N` small against `p`, `W = 1 + |q| + max |E|` small against `N`; diameters within
`N/k` of `p/2`; every point is a core point at most `p/4 + N/(4k)` or a high tip within `N/k` of its
endpoint; the middle `[N/k, p/4 − N/(4k)]` is full. -/
def CleanCut {p : ℕ} (k : ℕ) (K : Config p) (N : ℤ) : Prop :=
  0 < N ∧ (k : ℤ) * N ≤ p ∧ (k : ℤ) * K.W ≤ N ∧
  (∀ i, (k : ℤ) * |2 * K.L i - p| ≤ N) ∧
  (∀ i, ∀ s ∈ K.S i, 4 * (k : ℤ) * s ≤ k * p + N ∨ (k : ℤ) * (K.L i - s) ≤ N) ∧
  (∀ i, ∀ s : ℤ, N ≤ k * s → 4 * (k : ℤ) * s + N ≤ k * p → s ∈ K.S i)

open HalfAI in
/-- Output of QUARTERTRANSFER: clean exact cuts for every error constant, and the low-end inequality
(QUARTERTRANSFER l.104–110: not all three sides short, i.e. some `D_i ≥ q`). -/
def QTOut (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) : Prop :=
  ∃ N : ℕ → ℤ, (∀ k : ℕ, ∀ᶠ n in Uf, CleanCut k (c n).toConfig (N n)) ∧
    (∀ᶠ n in Uf, ∃ i, (c n).q ≤ (c n).D i)

open HalfAI in
/-- **QUARTERTRANSFER** (this half). -/
def QuarterTransferStmt : Prop :=
  ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), QInput F c → QTOut F c

open HalfAI in
/-- **SEAM** (this half): no negative forbidden lift. -/
def SeamStmt : Prop := ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), QInput F c → QTOut F c →
  ¬ ∀ᶠ n in Uf, (c n).q < 0

open HalfAI in
/-- **QONE** (this half, with NOSHORT, HIGHINTERVAL): no forbidden lift `1`. -/
def QoneStmt : Prop := ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), QInput F c → QTOut F c →
  ¬ ∀ᶠ n in Uf, (c n).q = 1

open HalfAI in
/-- **TAILPRICE + CONTAINED + HALFTURN** (this half, with NOSHORT): no forbidden lift `≥ 2`. -/
def QgeTwoStmt : Prop := ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), QInput F c → QTOut F c →
  ¬ ∀ᶠ n in Uf, 2 ≤ (c n).q

/-- Step 4 (l.252, "The occupied origins exclude zero"): `0 + 0 + 0 = 0` is not the forbidden lift. -/
theorem Config.q_ne_zero {p : ℕ} (K : Config p) : K.q ≠ 0 := by
  intro h
  apply K.avoid 0 (K.zero_mem 0) 0 (K.zero_mem 1) 0 (K.zero_mem 2)
  simp [h]

/-- **2.0** reduced to the first half's `LimitFormsStmt` and the four statements of this half. -/
theorem no_halfTurn' (hA : HalfAI.LimitFormsStmt) (hQT : QuarterTransferStmt) (hS : SeamStmt)
    (hQ1 : QoneStmt) (hQ2 : QgeTwoStmt) (F : FailSeq) : ¬ HalfTurn F := by
  intro hF
  obtain ⟨c, hset, hq, hql⟩ := hA F hF
  have hQI : QInput F c := ⟨hset, hq, hql⟩
  have hQO := hQT F c hQI
  have hall : ∀ᶠ n in Uf, (c n).q < 0 ∨ ((c n).q = 1 ∨ 2 ≤ (c n).q) :=
    Eventually.of_forall fun n => by
      have := (c n).toConfig.q_ne_zero
      simp only [HalfAI.LiftCfg.toConfig] at this
      omega
  rcases Ultrafilter.eventually_or.1 hall with h | h
  · exact hS F c hQI hQO h
  rcases Ultrafilter.eventually_or.1 h with h | h
  · exact hQ1 F c hQI hQO h
  · exact hQ2 F c hQI hQO h

end BridgePlan.HalfB
