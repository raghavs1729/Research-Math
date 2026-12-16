# The sharp 3k−4 conjecture modulo a prime, at low density (December 2026)

**Status: machine-checked in Lean 4, conditional on two published results. First public version 15 December 2026 (constant 3000); current version: constant 230 (see Versions).**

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

    p ≥ 230 (r + 3).

In particular it holds for every pair with **|B| ≤ p / 230**, with the full sharp bound
|A + B| ≤ |A| + 2|B| − 3 − δ_B (doubling constant 3, no loss).

In Lean: `LowDensity.lowDensity_230 : LowDensityTarget 230`,
`LowDensity.smallSet_230 : SmallSetTarget 230`, and the single-prime form
`LowDensity.lowDensity_230_at` (file [`lean/LowDensity/Final4.lean`](lean/LowDensity/Final4.lean);
the statement of the conjecture is in [`lean/LowDensity/Statement.lean`](lean/LowDensity/Statement.lean),
about 90 lines, written to be read against the paper).

Four proofs of increasing strength are kept, each with its own final file, so that the
shorter ones can be read and checked on their own:

| Constant K (theorem for p ≥ K(r + 3)) | Final file | Lean names | What is used beyond the previous row | Certificate boxes |
|---|---|---|---|---|
| 3000 | `Final.lean` | `lowDensity_3000`, `smallSet_3000`, `lowDensity_3000_at` | basic spectral bound | 404 |
| 1200, 1040 | `Final2.lean` | `lowDensity_1200`, `lowDensity_1040`, `smallSet_1040`, `lowDensity_1040_at` | the 17/16 spectral bound and a bound depending on \|B\|/\|A\| | 840, 2,319 |
| 600, 570 | `Final3.lean` | `lowDensity_600`, `lowDensity_570`, `smallSet_570`, `lowDensity_570_at` | a "seed-translate" lemma improving the filter (`Filter3.lean`) | 2,453, 3,711 |
| 230 | `Final4.lean` | `lowDensity_230`, `smallSet_230`, `lowDensity_230_at` | a second, degree-3 filter (`Filter4.lean`); the certificate may use either filter at each point | 9,052 |

**Context.** For general A + B with the sharp doubling hypothesis, the source paper (p. 6,
"Low Density") records that the conjecture was known under r ≤ cp − 1.2 with
c = 1.4 · 10^(−63951), or under logarithmic bounds on the sizes; for A = B under |A| < cp with
c = (1/96)^108. The theorem here replaces these by r + 3 ≤ p/230. Results with larger density
in the literature (including Theorems 1.3 and 1.4 of the source paper) assume a smaller
doubling constant. To our knowledge the statement above is new; our literature search was
not exhaustive.

## What it depends on (read this before citing)

Two published results are **assumed as explicit hypotheses** of the Lean theorems. They are not
in mathlib and are not formalised here.

| Lean name | Published statement | Where |
|---|---|---|
| `Prop211Published p` | Proposition 2.11, implication (3) ⇒ (1), of arXiv:2402.15028v1, for trios of excess r ≥ 0: if two of the three sets lie in progressions of a common difference with lengths summing to at most p + 1, the conclusion of the conjecture holds | `lean/LowDensity/Inputs.lean` |
| `KnownExcessZero p` | Conjecture 1.2 for r = 0, as asserted on p. 6 of arXiv:2402.15028v1 ("true without restriction for r = 0", by a short derivation there from Hamidoune–Rødseth and the characterisation of \|A + B\| = \|A\| + \|B\|) | `lean/LowDensity/Vosper.lean` |

The case r = −1 of the conjecture, which earlier versions of this folder also assumed, is now
proved here: `lean/LowDensity/Vosper.lean` contains a Lean proof of Vosper's theorem in ℤ/pℤ
(`LowDensity.vosper`) and the derivation `knownSmallExcess_of_excessZero`. The theorems with
the reduced assumptions are `lowDensity_230_vosper` and `smallSet_230_vosper`
(`lean/LowDensity/Final5.lean`). The theorems in `Final.lean` to `Final4.lean` are stated
with the older, larger assumption `KnownSmallExcess p` (the conjecture for r ≤ 0), which
follows from `KnownExcessZero p`.

Everything else is proved in Lean. `#print axioms` on all sixteen final theorems gives only
`propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, no `native_decide`, and no
added axiom. The numeric certificates (exact rational interval arithmetic; box counts in the
table above) are evaluated in the Lean kernel by a checker whose soundness is proved in Lean
(`lean/LowDensity/Certificate.lean`, `Certificate2.lean`, `Certificate3.lean`,
`Certificate4.lean`).

The source paper calls its correction terms δ "still tentative" (p. 3). The Lean statement
follows the paper exactly as printed, with both corrections.

## Verify it yourself

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd 2026-12-sharp-3k-4-low-density/lean
lake exe cache get && lake build
```

The build ends with `Build completed successfully` and prints, among others,

    'LowDensity.lowDensity_230' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LowDensity.smallSet_230' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LowDensity.lowDensity_230_at' depends on axioms: [propext, Classical.choice, Quot.sound]

and the same line for the 3000, 1200, 1040, 600 and 570 theorems and for
`lowDensity_230_vosper`, `smallSet_230_vosper`.

Toolchain: Lean v4.37.0-rc2, mathlib pinned in `lake-manifest.json`. The four certificate
files take about 1.5, 5, 10 and 18 minutes and the largest needs about 7 GB of memory; the
whole build takes about 35 minutes after the mathlib cache is downloaded. To check only the
constant 3000 (about two minutes), run `lake build LowDensity.Final`.

## How it was produced and checked

- The underlying argument was found on paper by an AI system (an OpenAI model) working on the
  conjecture, with constant 1200. A second AI system (Anthropic's Claude) simplified the
  argument so that it runs entirely inside ℤ/pℤ, formalised it in Lean 4, found the
  improvements from 1200 to 1040, 570 and 230 during the formalisation, and audited it.
  Raghav Sharma directed the work and is the sole author.
- Independent checks are listed in [`AUDIT.md`](AUDIT.md): a line-by-line comparison of the
  Lean statement with the paper, a check that the theorem is not vacuous, a scan for
  unproved steps, and a rebuild from a clean export in a separate container.
- **No human expert has refereed this.** The guarantee offered is the Lean check plus the
  two published inputs named above.

A proof outline for human readers is in [`PROOF-OUTLINE.md`](PROOF-OUTLINE.md). A paper is
in preparation.

## In progress (not claimed as verified)

- **Smaller constants.** Exact-rational computations outside Lean indicate that the present
  certificate closes at 225 and stops near 219, and that a variant with one more parameter
  reaches about 195. Neither is formalised; only the constants in the table above are
  claimed.
- **Excess r ≤ 3 at every prime.** A computer-assisted paper argument exists; it is not
  formalised and is not claimed here.
- **The two remaining published inputs** (Proposition 2.11 (3) ⇒ (1) and the case r = 0) are
  not formalised.

## Known limits

- Conditional on the two published inputs above; we did not formalise them, and for r = 0 the
  source paper gives a derivation sketch rather than a single cited theorem. This is the
  weakest link of the chain.
- The constant 230 is not optimal for the method (see "In progress"), and the method itself
  is far from the conjectured range.
- The novelty claim rests on the survey in the source paper and our own search.

## Versions

| Date (UTC) | Change |
|---|---|
| 2026-12-15 | First public version: constant 3000, 16 Lean files, about 3,800 lines |
| 2026-12-15 | Constants 1200, 1040, 600 and 570 added (27 Lean files, about 9,000 lines); the constant-3000 proof is unchanged apart from comments |
| 2026-12-15 | Constant 230 added (degree-3 filter; 32 Lean files, about 12,400 lines); earlier proofs unchanged apart from one doc-comment |
| 2026-12-16 | Vosper's theorem proved in Lean (`Vosper.lean`); the case r = −1 is no longer assumed (`Final5.lean`); 34 Lean files, about 12,900 lines; fourth audit (230 chain) recorded |

Corrections are welcome (address in the top-level README).
