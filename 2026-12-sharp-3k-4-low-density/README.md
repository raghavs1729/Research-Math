# The sharp 3k−4 conjecture modulo a prime, at low density (December 2026)

**Status: machine-checked in Lean 4, with no unproved hypotheses (unconditional since 16 December 2026). First public version 15 December 2026 (constant 3000, conditional on two published results); current version: constant 230, unconditional (see Versions).**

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

In Lean: `LowDensity.lowDensity_230_unconditional : LowDensityTarget 230`,
`LowDensity.smallSet_230_unconditional : SmallSetTarget 230`, and the symmetric (trio) form
`LowDensity.trio_lowDensity_unconditional` (file [`lean/LowDensity/MainZ.lean`](lean/LowDensity/MainZ.lean);
the statement of the conjecture is in [`lean/LowDensity/Statement.lean`](lean/LowDensity/Statement.lean),
about 90 lines, written to be read against the paper). `LowDensityTarget 230` unfolds to: for
every prime p and all A, B ⊆ ℤ/pℤ satisfying the hypotheses of Conjecture 1.2, if
230 (r + 3) ≤ p then the conclusion of Conjecture 1.2 holds.

Four proofs of increasing strength, written before the two published inputs were
formalised and therefore stated with those inputs as hypotheses, are kept, each with its own
final file, so that the shorter ones can be read and checked on their own:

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

## What it depends on

**Nothing beyond Lean and mathlib.** Since 16 December 2026 the theorem is unconditional: the
final statements `lowDensity_230_unconditional`, `smallSet_230_unconditional` and
`trio_lowDensity_unconditional` have no hypotheses, and `#print axioms` gives only `propext`,
`Classical.choice`, `Quot.sound` for them (and for every other theorem the build reports).
There is no `sorry`, no `native_decide`, and no added axiom.

Earlier versions of this folder assumed two published results as explicit hypotheses. Both
are now proved here:

| Earlier hypothesis | Published statement | How it is discharged |
|---|---|---|
| `Prop211Published p` | Proposition 2.11, implication (3) ⇒ (1), of arXiv:2402.15028v1, for trios of excess r ≥ 0: if two of the three sets lie in progressions of a common difference with lengths summing to at most p + 1, the conclusion of the conjecture holds | `LowDensity.prop211Published` (`Final6.lean`). The integer 3k − 4 theorem for two distinct summands, with the refinement for translates and the long progression inside the sumset (a form of Theorem 1.1 of the source paper, with "some common difference g > 0" in place of the gcd; Freiman, Lev–Smeliansky, Stanchescu, Bardaji–Grynkiewicz), is proved in Lean as `LowDensity.intThreeKFour` (`Int/Main.lean` and the files under `lean/LowDensity/Int/`), using Kneser's theorem; the proposition follows by a Freiman isomorphism (`IntThreeKFour.lean`) |
| `KnownExcessZero p` (earlier: `KnownSmallExcess p`) | Conjecture 1.2 for r = 0 (and r = −1), as asserted on p. 6 of arXiv:2402.15028v1 | r = −1: Vosper's theorem, proved in Lean (`Vosper.lean`, `VosperNeg.lean`). r = 0: no longer needed as an input. The main argument is run from r = 0 on: a minimal failure of excess 0 with p ≥ 690 is refuted by the same method, with the basic spectral bound and a separate certificate on the line r = 0 (`CertStatementZ.lean`, `CertificateZ.lean`, `MainZ.lean`) |

So the theorem of this folder does not rely on the passage of the source paper about r = 0
(for p < 690 the hypothesis p ≥ 230(r + 3) excludes r ≥ 0, and for r = −1 it is Vosper's
theorem).

The theorems of the earlier versions (`Final.lean` to `Final6.lean`) are stated with the old
hypotheses and are kept; they are useful mainly as shorter proofs to read.

The numeric certificates (exact rational interval arithmetic; box counts in the table above)
are evaluated in the Lean kernel by a checker whose soundness is proved in Lean
(`lean/LowDensity/Certificate.lean`, `Certificate2.lean`, `Certificate3.lean`,
`Certificate4.lean`, `CertificateZ.lean`).

**Related formalisations.** Some of the classical ingredients have been formalised before in
another proof assistant, Isabelle/HOL (Archive of Formal Proofs): Kneser's theorem (Bakšys and
Koutsoukou-Argyraki, 2022), Vosper's theorem (Ramos, Hulak and de Queiroz, June 2026) and
Freiman's 3k − 4 theorem for one set of integers, \|A + A\| ≤ 3\|A\| − 4 (same authors, June
2026). We found no earlier Lean formalisation of Vosper's theorem or of the two-summand
integer theorem used here; the search was not exhaustive. No claim of priority is made for
these classical formalisations: the claim of this folder is the theorem for p ≥ 230(r + 3).

**Third-party code.** One file, `lean/LowDensity/Int/Kneser.lean` (Kneser's addition theorem,
955 lines), is a copy of two files of the public repository
[MiscYD](https://github.com/YaelDillies/MiscYD) by Mantas Bakšys and Yaël Dillies, under the
Apache License 2.0. Only header and import lines were changed. See
[`lean/THIRD-PARTY.md`](lean/THIRD-PARTY.md) and
[`lean/LICENSE-APACHE-2.0.txt`](lean/LICENSE-APACHE-2.0.txt). Everything else under
`lean/LowDensity/` was written for this project.

The source paper calls its correction terms δ "still tentative" (p. 3). The Lean statement
follows the paper exactly as printed, with both corrections.

## Verify it yourself

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd 2026-12-sharp-3k-4-low-density/lean
lake exe cache get && lake build
```

The build ends with `Build completed successfully` and prints, among others,

    'LowDensity.lowDensity_230_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LowDensity.smallSet_230_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LowDensity.trio_lowDensity_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LowDensity.intThreeKFour' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LowDensity.vosper' depends on axioms: [propext, Classical.choice, Quot.sound]

and the same line for the earlier, conditional theorems (3000, 1200, 1040, 600, 570, 230).

Toolchain: Lean v4.37.0-rc2, mathlib pinned in `lake-manifest.json`. The four large certificate
files take about 1.5, 5, 10 and 18 minutes and the largest needs about 7 GB of memory; the
whole build takes about 35 minutes after the mathlib cache is downloaded. To check only the
constant 3000 (about two minutes), run `lake build LowDensity.Final`.

## How it was produced and checked

- This work was carried out with heavy use of AI systems. Raghav Sharma is the sole author.
- Independent checks are listed in [`AUDIT.md`](AUDIT.md): a line-by-line comparison of the
  Lean statement with the paper, a check that the theorem is not vacuous, a scan for
  unproved steps, and a rebuild from a clean export in a separate container.
- **No human expert has refereed this.** The guarantee offered is the Lean check of the
  statement in `Statement.lean`.

A paper with a human-readable account of the formalised proof (50 pages) is deposited on Zenodo,
[doi:10.5281/zenodo.25270429](https://doi.org/10.5281/zenodo.25270429) (16 December 2026), together
with a copy of this folder. The same files are in [`paper/main.pdf`](paper/main.pdf) and
[`paper/main.tex`](paper/main.tex).
A shorter proof outline is in [`PROOF-OUTLINE.md`](PROOF-OUTLINE.md).

## In progress (not claimed as verified)

- **Smaller constants.** Exact-rational computations outside Lean indicate that the present
  certificate closes at 225 and stops near 219, and that a variant with one more parameter
  reaches about 195. Neither is formalised; only the constants in the table above are
  claimed.
- **Excess r ≤ 3 at every prime.** Now published separately (16 December 2026) as a
  computer-assisted result whose reduction is machine-checked:
  [`../2026-12-sharp-3k-4-small-excess/`](../2026-12-sharp-3k-4-small-excess/), paper
  [doi:10.5281/zenodo.25300490](https://doi.org/10.5281/zenodo.25300490).
- **Density 4/63 at every prime.** Published separately (17 December 2026), with the whole
  proof in Lean: the conjecture whenever 4p ≥ 63(r + 3), with no lower bound on p:
  [`../2026-12-sharp-3k-4-every-prime/`](../2026-12-sharp-3k-4-every-prime/), paper
  [doi:10.5281/zenodo.25316633](https://doi.org/10.5281/zenodo.25316633).

## Known limits

- What is machine-checked is the Lean statement. That it says the same as Conjecture 1.2 of
  the paper rests on the comparison recorded in `AUDIT.md` (done by AI systems, and short
  enough for a reader to repeat).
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
| 2026-12-16 | **Unconditional.** The integer 3k − 4 theorem (`Int/`, using a third-party proof of Kneser's theorem) gives Proposition 2.11 (3) ⇒ (1); the case r = 0 is handled by the main argument with its own certificate (`MainZ.lean`, `CertificateZ.lean`). Final theorems `lowDensity_230_unconditional`, `smallSet_230_unconditional`; 54 Lean files, about 16,800 lines (955 of them third-party) |
| 2026-12-16 | Outdated wording corrected in three Lean comments (no declaration changed; rebuilt); sixth audit recorded; earlier Isabelle/HOL formalisations of classical ingredients cited |
| 2026-12-16 | Paper added (`paper/`), describing the Lean sources at commit `aeade8b7101ca6769dc33139a60e9ed902ed6edf` |
| 2026-12-16 | Paper and this folder deposited on Zenodo: [doi:10.5281/zenodo.25270429](https://doi.org/10.5281/zenodo.25270429). The deposit links commit `72efe008371f62c3b3dfb74949a83e552019a113`, which adds the paper; its Lean files are identical to those of `aeade8b7…` cited in the paper |

Corrections are welcome (address in the top-level README).
