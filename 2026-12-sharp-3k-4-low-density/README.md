# The sharp 3k−4 conjecture modulo a prime, at low density (December 2026)

**Status: machine-checked in Lean 4, conditional on two published results. First public version 15 December 2026.**

This folder contains a Lean 4 / mathlib proof of a case of the sharp "3k − 4" inverse sumset
conjecture in ℤ/pℤ, stated as Conjecture 1.2 in

> D. J. Grynkiewicz, *The 3k − 4 Theorem modulo a prime: high density for A + B*,
> [arXiv:2402.15028v1](https://arxiv.org/abs/2402.15028v1) (2024).

## What is claimed

**Conjecture 1.2 (Grynkiewicz).** Let p be prime, A, B ⊆ ℤ/pℤ nonempty with A + B ≠ ℤ/pℤ,
C = −((ℤ/pℤ) ∖ (A + B)), |A| ≥ |B| and

    |A + B| = |A| + |B| + r ≤ min{ |A| + 2|B| − 3 − δ_B ,  p − r − 3 − δ_C },

where δ_B, δ_C ∈ {0, 1} are the two correction terms defined in the paper (p. 3). Then there
are arithmetic progressions P_A, P_B, P_C with a common difference such that X ⊆ P_X and
|P_X| ≤ |X| + r + 1 for X = A, B, C.

**Theorem (this folder).** Conjecture 1.2 holds whenever

    p ≥ 3000 (r + 3).

In particular it holds for every pair with **|B| ≤ p / 3000**, with the full sharp bound
|A + B| ≤ |A| + 2|B| − 3 − δ_B (doubling constant 3, no loss).

In Lean: `LowDensity.lowDensity_3000 : LowDensityTarget 3000`,
`LowDensity.smallSet_3000 : SmallSetTarget 3000`, and the single-prime form
`LowDensity.lowDensity_3000_at` (file [`lean/LowDensity/Final.lean`](lean/LowDensity/Final.lean);
the statement of the conjecture is in [`lean/LowDensity/Statement.lean`](lean/LowDensity/Statement.lean),
about 90 lines, written to be read against the paper).

**Context.** For general A + B with the sharp doubling hypothesis, the source paper (p. 6,
"Low Density") records that the conjecture was known under r ≤ cp − 1.2 with
c = 1.4 · 10^(−63951), or under logarithmic bounds on the sizes; for A = B under |A| < cp with
c = (1/96)^108. The theorem here replaces these by r + 3 ≤ p/3000. Results with larger density
in the literature (including Theorems 1.3 and 1.4 of the source paper) assume a smaller
doubling constant. To our knowledge the statement above is new; our literature search was
not exhaustive.

## What it depends on (read this before citing)

Two published results are **assumed as explicit hypotheses** of the Lean theorems. They are not
in mathlib and are not formalised here.

| Lean name | Published statement | Where |
|---|---|---|
| `Prop211Published p` | Proposition 2.11, implication (3) ⇒ (1), of arXiv:2402.15028v1, for trios of excess r ≥ 0: if two of the three sets lie in progressions of a common difference with lengths summing to at most p + 1, the conclusion of the conjecture holds | `lean/LowDensity/Inputs.lean` |
| `KnownSmallExcess p` | Conjecture 1.2 for r ≤ 0, as asserted on p. 6 of arXiv:2402.15028v1 ("Small r": r = −1 by Vosper's theorem; r = 0 "without restriction", by a short derivation there from Hamidoune–Rødseth and the characterisation of \|A + B\| = \|A\| + \|B\|) | `lean/LowDensity/Density.lean` |

Everything else is proved in Lean. `#print axioms` on the three final theorems gives only
`propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, no `native_decide`, and no
added axiom. The numeric certificate (404 boxes, exact rational arithmetic) is evaluated in
the Lean kernel by a checker whose soundness is proved in Lean
(`lean/LowDensity/Certificate.lean`).

The source paper calls its correction terms δ "still tentative" (p. 3). The Lean statement
follows the paper exactly as printed, with both corrections.

## Verify it yourself

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd 2026-12-sharp-3k-4-low-density/lean
lake exe cache get && lake build
```

The build ends with `Build completed successfully` and prints, among others,

    'LowDensity.lowDensity_3000' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LowDensity.smallSet_3000' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LowDensity.lowDensity_3000_at' depends on axioms: [propext, Classical.choice, Quot.sound]

Toolchain: Lean v4.37.0-rc2, mathlib pinned in `lake-manifest.json`. The certificate file
takes about a minute.

## How it was produced and checked

- The underlying argument was found on paper by an AI system (an OpenAI model) working on the
  conjecture, in a stronger form (constant 1200, see "In progress"). A second AI system
  (Anthropic's Claude) simplified the argument so that it runs entirely inside ℤ/pℤ,
  formalised it in Lean 4, and audited it. Raghav Sharma directed the work and is the sole
  author.
- Independent checks are listed in [`AUDIT.md`](AUDIT.md): a line-by-line comparison of the
  Lean statement with the paper, a check that the theorem is not vacuous, a scan for
  unproved steps, and a rebuild from a clean export in a separate container.
- **No human expert has refereed this.** The guarantee offered is the Lean check plus the
  two published inputs named above.

A proof outline for human readers is in [`PROOF-OUTLINE.md`](PROOF-OUTLINE.md). A paper is
in preparation.

## In progress (not claimed as verified)

- **Constant 1200, then 1040.** The paper argument gives p ≥ 1200(r + 3); an exact-arithmetic
  recomputation indicates the same method reaches 1040 and stops near 1030. The two extra
  analytic inputs are being formalised. Until the Lean build covers them, only the constant
  3000 is claimed.
- **Excess r ≤ 3 at every prime.** A computer-assisted paper argument exists; it is not
  formalised and is not claimed here.

## Known limits

- Conditional on the two published inputs above; we did not formalise them, and for r = 0 the
  source paper gives a derivation sketch rather than a single cited theorem.
- The constant 3000 is not optimal.
- The novelty claim rests on the survey in the source paper and our own search.

## Versions

| Date (UTC) | Change |
|---|---|
| 2026-12-15 | First public version: constant 3000, 16 Lean files, about 3,800 lines |

Corrections are welcome (address in the top-level README).
