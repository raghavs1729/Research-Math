# Checks performed

All checks below were done in December 2026. No human expert has refereed the work. A check is
called independent when it was written from the Lean statements and the paper, not from the code
under review, and imports no code of the certificate generator.

## 1. The statement

- The final theorem `conjecture12_EP63` (`lean/LowDensity/EP63/Final.lean`) is stated with `Hyp`,
  `Concl` and `excess` of `lean/LowDensity/Statement.lean`. A recursive comparison of `lean/` with
  `lean/` of the second companion project (`../2026-12-sharp-3k-4-small-excess/`, which itself is
  the first companion project plus one folder) shows that every common file is byte-identical, and
  that the only differences are the added `LowDensity/LargePrime/`, `LowDensity/LargePrime.lean` and
  `LowDensity/EP63/`, and the absence of that project's check file `scripts/CheckSmallExcess.lean`.
  In particular `Statement.lean`, `Trio.lean`, the root file, the lakefile, the toolchain and the
  mathlib pin are identical to the published ones. The line-by-line comparison of `Statement.lean`
  with Conjecture 1.2 of arXiv:2402.15028v1 is the one recorded in the first companion project.
- The statement of `conjecture12_EP63` was compared by hand with Theorem 1.2 of the paper:
  `63 * (excess A B + 3) ≤ 4 * (p : ℤ)` is 4p ≥ 63(r + 3) with r = |A + B| − |A| − |B|, and there is no
  other hypothesis on p.

## 2. Lean

### 2.1 Builds

- **Independent rebuild from scratch.** On a fresh machine (15 GB of memory), the Lean tree was
  assembled with `git archive` from the two working trees in which the files were written, and built
  target by target in the order given in `README.md`, at most three files at a time:
  `lake exe cache get`; the base modules; the 43 cell files (all exit status 0); `T63Eff` (0);
  `EP63.Small` (0); the 185 band files (all 0); `EveryPrime` (0, "Build completed successfully
  (19014 jobs)"); and `EP63/Final.lean` checked with `lake env lean` against the compiled modules
  (exit status 0; `lake build` of that target was killed for lack of memory, see `README.md`).
  `#print axioms` gave `[propext, Classical.choice, Quot.sound]` for `conjecture12_EP63`,
  `conjecture12_EP63_of_small`, `trio_EP63_of_small`, `Extremal.bands_false`,
  `Extremal.ep63_small_false`, `trio_ep63_small`, `conjecture12_ep63_small`,
  `Extremal.theoremE`, `trio_T63_eff` and `conjecture12_T63_eff`. The build ended on
  17 December 2026 at 05:33 UTC.
- The two working trees had each been built in full by their authors, with the same axioms reported
  for every main theorem.
- `leanchecker` (which replays compiled modules through the Lean kernel) gave exit status 0 for every
  module of `LowDensity/EP63/` (`Fixed`, the 236 data files, `Small`):
  `smallexcess-ep63/results/leanchecker_ep63*.txt`.

### 2.2 The published files

The files in `lean/` differ from the files that were compiled in comments only: folder names of the
working layout (and, in the base files, the wording of comments, as in the companion projects) were
edited. A script that removes all comments (`--` line comments and nested `/- … -/` blocks,
including doc comments, ignoring comment markers inside string literals) and compares the remaining
token streams reports, over all 560 Lean files: 310 byte-identical, 250 differing in comments only,
0 differing in code, and no file missing on either side. Comments do not enter the kernel check.

### 2.3 Text search

Over the 485 Lean files not present in the companion projects, comments excluded, there is no
`sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `reduceBool`, `implemented_by`,
`extern`, `unsafe`, `opaque`, `partial`, `csimp`, `instance`, `notation`, `macro`, `syntax`, `elab`,
`initialize`, `run_cmd`, `#eval`, `unseal`, `attribute [` or `open Classical`. The only `set_option`
lines are:
- `maxRecDepth 100000` (the 236 data files of `EP63/Data/`);
- `linter.*` options, `Elab.async false` and `maxHeartbeats 1000000` (the 43 cell and 185 band files;
  `linter.unusedVariables false` also in `Adaptive.lean`, `Removal.lean` and `Summation.lean`,
  `Elab.async false` also in `BernZ.lean`);
- `maxHeartbeats 4000000` (`T63Eff.lean`), `2000000` (`Theorem1.lean`) and `40000000` (21 times, on
  the case splits of `EveryPrime.lean`).

All finite computations (Bernstein subdivisions, the physical and objective checks of the
fixed-size certificates) are proved with `decide +kernel`: kernel reduction, no compiled code.

## 3. The certificates, outside Lean

These checks are not needed for correctness, since the Lean kernel checks every certificate the
proof uses; they are a second, independent verification. Commands are in `README.md`.

- **Generator's exact checks, re-run on the final data:** fixed sizes, first set: 13 values of R,
  2280 pairs, 213 certificates, all pass (`recheck/rerun_check_small.log`); banded cells: all
  records pass, 21 R-intervals, no uncovered interval (`recheck/rerun_check_bands.log`). Theorem E:
  `final_check.py` reports 0 uncovered rectangles and all 43 certificates passing, with 2474
  Bernstein boxes (as recorded by the author of the cells).
- **Checker (I), Theorem E** (`largeprime/scripts/cover/independent/`): a four-dimensional Bernstein
  check of the Fourier condition on the true domain, a global quadratic program for the physical
  condition, the objective with N as a variable, and coverage. All 43 cells pass; planted defects
  are detected.
- **Checker (II), fixed sizes and bands** (`largeprime/scripts/small/referee/`): brute force over
  7,938,487 triples for the physical condition, the objective at 5,662,708 integer values of p,
  Bernstein checks of the Fourier condition (68,971 and 105,831 boxes), end-to-end tests, a deep
  test for R ≤ 32 (290,344,746 triples, 0 violations) and coverage for every R in [16, 2999]. Re-run
  on the final data: all pass (`recheck/rerun_referee.log`).
- **Checker (III), integer points** (`recheck/indep.py`, `recheck/cover.py`), written only from the
  Lean statement of `Extremal.adaptive_bound`: all 2280 fixed-size pairs, 0 bad; 1601 (pair, record)
  checks of the banded records at 133 values of R, 0 bad; coverage of the bands for every R in
  [16, 2999]. Its Fourier part is a floating-point screen only.
- **Checker (IV), second fixed-size set** (`smallexcess-ep63/indep/`, Go), written from the Lean
  file and the certificate format: 2280/2280, as for the generator's exact checker
  (`smallexcess-ep63/exact/`).
- **A defect found by the independent checks.** Checker (II) found that the coverage test of the
  band generator did not use λ = 3 as a breakpoint. The data were not affected (the cell [2.5, 3]²
  is certified for the whole band); the test was fixed and passes on the final data.

## 4. The paper

- The paper was read in full against the sources: every proof step, and every number against the
  certificate data and the checker logs.
- A blind review of the paper (the reviewer saw the paper and the Lean statements, not the earlier
  conclusions, and was asked to assume errors) found no mathematical error: 0 fatal points, 2 gaps
  and 13 minor points. The gaps were that the data were not yet available to readers (closed by this
  folder) and that a band form of one lemma was used without being stated (now Lemma "P for bands",
  proved in the paper and in Lean as `CellCert.physCondB_of_checks`). All minor points were fixed.

## Not checked

- The text of the paper, including the claim that it describes the formal proof correctly, is not
  machine-checked.
- The paper's proof of the fixed-size case uses the first certificate set (213 certificates); the
  Lean proof uses the second (236 group certificates). The first set is checked by the programs only.
- The final theorem was not compared against an independently written challenge statement with an
  external comparison tool, and the whole proof was not replayed by a second kernel implementation.
- Nothing is claimed below the constant 63/4; the numerical value about 15.57 for the method is not
  exactly verified.
