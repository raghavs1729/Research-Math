# The sharp 3k−4 conjecture modulo a prime for all sufficiently large primes (December 2026)

**Status: machine-checked.** Conjecture 1.2 of D. J. Grynkiewicz, *The 3k − 4 Theorem modulo a
prime: high density for A + B*, [arXiv:2402.15028v1](https://arxiv.org/abs/2402.15028v1) (2024;
Mathematika 71 (2025)), with both corrections, holds for every prime p ≥ p₀, where p₀ is an
absolute constant. There is no restriction on the sets beyond the hypotheses of the conjecture. The
proof is by contradiction and gives no value of p₀. The whole proof is in Lean 4 with mathlib: two
theorems on sumsets on the circle and the passage from the circle to primes. There is no `sorry`
and no `native_decide`, and `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`.
Paper (351 pages): [`paper/main.pdf`](paper/main.pdf),
[doi:10.5281/zenodo.25836349](https://doi.org/10.5281/zenodo.25836349), also at
[alphaXiv](https://www.alphaxiv.org/abs/2612.sharp-3k-4-mod-p-all-large-primes).

## What is claimed

Let p be prime, A, B ⊆ ℤ/pℤ nonempty with A + B ≠ ℤ/pℤ, |A| ≥ |B|, C = −((ℤ/pℤ) ∖ (A + B)) and
|A + B| = |A| + |B| + r ≤ min{ |A| + 2|B| − 3 − δ_B , p − r − 3 − δ_C }, where δ_B, δ_C ∈ {0, 1} are
the two correction terms of the conjecture. The conjecture asserts arithmetic progressions
P_A, P_B, P_C with a common difference such that X ⊆ P_X and |P_X| ≤ |X| + r + 1 for X = A, B, C.

**Theorem (large primes).** There is p₀ such that this holds for every prime p ≥ p₀.

The proof rests on two theorems on the circle ℝ/Nℤ, both in Lean.

* **Circle, N > 4.** If A and B are finite unions of m and n pairwise disjoint closed arcs of total
  length one each, and A + B has measure three and ℓ components with ℓ/m + ℓ/n < 3, then one
  positive integer multiplier maps A and B into closed arcs of length at most two.
* **Circle, N = 4.** The corresponding statement for three sets, under hypotheses that exact
  examples show cannot be dropped. In Lean it is proved for endpoints that are rational after
  translation, which is the case the passage to primes uses.

**Corollaries, also in Lean.**

* *Equal summands.* For p ≥ p₀: if |2A| ≤ 3|A| − 4 and 4|A| ≤ p + 4, then A lies in an arithmetic
  progression with at most |2A| − |A| + 1 terms, and 2A contains a progression with the same
  difference and 2|A| − 1 terms.
* *Equal masses on a circle.* On a circle of any circumference N > 0, if A and B are compact with
  μ(A) = μ(B) and μ(A + B) < min(3μ(A), 3N/4), then one positive integer multiplier maps A and B
  into closed arcs of lengths μ(A + B) − μ(A) and μ(A + B) − μ(B).
* *Density up to one quarter.* On the circle of circumference one, if A is compact with
  μ(A) ≤ 1/4 and μ(A + A) < 3μ(A), then a positive integer multiplier maps A into a closed arc of
  length μ(A + A) − μ(A). This is the statement expected by Jing and Meng (arXiv:2609.27322, §1.2),
  including density exactly one quarter.

**In the paper only, not formalized.** The theorem at N = 4 for arbitrary real endpoints; the
inverse theorem for unequal masses on the circle and what it gives for a conjecture recorded by
Candela and de Roton and for the case of measures at most one quarter of a conjecture of Bilu.
The paper states exactly what is and is not covered.

**What remains open.** The conjecture for primes below p₀ outside the ranges of the companion
projects (which prove it at every prime when 4p ≥ 63(r + 3), and for r ≤ 3).

## Lean statements

[`lean/P/Main.lean`](lean/P/Main.lean) states the results in 80 lines, using only mathlib
notions, and proves by `Iff.rfl` that they are the statements the project proves.

```lean
-- P/Main.lean
/-- Conjecture 1.2 at a prime p. All size inequalities use signed integers. -/
def atPrime (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B : Finset (ZMod p),
    let C := ((A + B)ᶜ).image (fun x => -x)
    let r := ((A + B).card : ℤ) - A.card - B.card
    (A.Nonempty ∧ B.Nonempty ∧ A + B ≠ Finset.univ ∧ B.card ≤ A.card ∧
      ((A + B).card : ℤ) ≤ A.card + 2 * B.card - 3 - correction r B A C ∧
      ((A + B).card : ℤ) ≤ p - r - 3 - correction r C A B) →
    ∃ d : ZMod p, d ≠ 0 ∧ progression d (A.card + r + 1) A ∧
      progression d (B.card + r + 1) B ∧ progression d (C.card + r + 1) C

def largePrimes : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime), p₀ ≤ p → @atPrime p ⟨hp⟩

theorem largePrimes_proof : largePrimes := BridgePlan.Assemble.largePrimeTheorem_final
```

| Result | Lean declaration |
|---|---|
| Circle, N > 4 | `CirclePlan.Assemble.circle_final` |
| Circle, N = 4 | `CirclePlan.Assemble.quarter_final` |
| From the circle to primes | `BridgePlan.Assemble.theoremC_final` |
| Large primes | `BridgePlan.Assemble.largePrimeTheorem_final` |
| Equal summands | `BridgePlan.Assemble.corollaryAA_final` |
| Equal masses on a circle | `CirclePlan.equalMass` |
| Density up to one quarter | `CirclePlan.jingMeng` |

Inside the project the conjecture is `LowDensity.Conjecture12` in `P/Bridge/Statement.lean`, with
the definitions of the companion projects' `LowDensity/Statement.lean`; the line-by-line comparison
of those definitions with the source paper is recorded in
[`../2026-12-sharp-3k-4-low-density/`](../2026-12-sharp-3k-4-low-density/).

## Verify it yourself

With [elan](https://github.com/leanprover/elan) and Python 3, from [`lean/`](lean/):

```bash
sha256sum -c --quiet SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=2 python3 build.py -j 3 P.Main
lake env lean Check.lean
```

`Check.lean` prints the axioms of the eleven named results (the four theorems, the three
corollaries and the four restatements of `P/Main.lean`), fails unless each list is exactly
`[propext, Classical.choice, Quot.sound]`, and then scans every declaration of the project for any
other axiom. [`lean/AUDIT.md`](lean/AUDIT.md) says what to read and in which order.

Expect several hours: the project has 2,736 modules, among them 307 files of finite certificates
that need substantial kernel computation.

## What was checked

* **Build.** All 2,736 modules compile. On 27 December 2026, 2,431 of them were compiled in one
  run of 4 h 05 min on a machine with four cores, with 0 failures; the other 305, whose sources
  and imports were unchanged, had been compiled the day before on the same machine with the same
  toolchain. A single run from an empty output folder has not been recorded.
* **Axioms.** `Check.lean` passed: the eleven named results depend on exactly the three standard
  axioms, and the scan of 113,954 declarations in 2,736 modules found no other axiom.
* **Record.** [`lean/BUILD.md`](lean/BUILD.md) has the commands, the machine and the times;
  [`lean/logs/`](lean/logs/) has the logs, one line per module.

**What is trusted.** The Lean kernel and toolchain, mathlib, and the statements in
`P/Main.lean`. The paper is not needed for the correctness of the formalized results; it explains
the proof and contains the results that are not formalized. No human expert has refereed this work.

## Folder → contents

| Folder | Contents |
|---|---|
| [`lean/`](lean/) | The Lean project: `P/` (the proof), `LowDensity/` (statement and companion results), `Check.lean`, `build.py`, `AUDIT.md`, `BUILD.md`, `logs/`, `checks/`, `SHA256SUMS` |
| [`paper/`](paper/) | The paper: `main.pdf`, LaTeX sources, and the programs for the computations used in the written proofs |

## Companion projects

The same conjecture, in ranges that hold at every prime:
[`../2026-12-sharp-3k-4-low-density/`](../2026-12-sharp-3k-4-low-density/) (p ≥ 230(r + 3)),
[`../2026-12-sharp-3k-4-small-excess/`](../2026-12-sharp-3k-4-small-excess/) (r ≤ 3) and
[`../2026-12-sharp-3k-4-every-prime/`](../2026-12-sharp-3k-4-every-prime/) (4p ≥ 63(r + 3)).

## The paper, authorship, licence

This work was carried out with heavy use of AI systems; Raghav Sharma is the sole author.
Corrections are welcome: raghavsharma1729@gmail.com.

Code is MIT-licensed unless a file says otherwise; `lean/LowDensity/Int/Kneser.lean` is Apache 2.0
(see [`lean/THIRD-PARTY.md`](lean/THIRD-PARTY.md)). Text (README, AUDIT, paper) is CC BY 4.0.
