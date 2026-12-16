# Checks performed

All checks below were done in December 2026. No human expert has refereed the work. A review is
called independent when the reviewer worked from the Lean definitions and the paper, not from the
code under review. Test code of the reviews is not part of this folder.

## 1. The statement

- The theorems of this folder are stated with the definitions `Hyp`, `Concl`, `excess` and
  `SmallExcessTarget` of `lean/LowDensity/Statement.lean`. A recursive comparison of `lean/` with
  the published low-density project shows that the only differences are the added folder
  `LowDensity/SmallExcess/` (21 files, none imported by the root file `LowDensity.lean`) and the
  check file `scripts/CheckSmallExcess.lean`. In
  particular `Statement.lean`, `Trio.lean`, the lakefile, the toolchain and the mathlib pin are
  identical to the published ones. The line-by-line comparison of `Statement.lean` with
  Conjecture 1.2 of arXiv:2402.15028v1 is the one recorded in the companion project.
- In the new files, each of the four main statements was re-checked as an `example` against
  `Hyp`, `Concl` and `excess` of `Statement.lean`.

## 2. Lean checks of the new modules

- `leanchecker` (which replays the compiled modules through the Lean kernel) gave exit status 0 for
  all 21 new modules.
- `#print axioms` for `smallExcessTarget_of_FP`, `smallExcess_ge_622`, `excess_le_four_ge`,
  `excess_le_five_ge` (and for every main theorem of each module): `propext`, `Classical.choice`,
  `Quot.sound` only.
- A text search over the new files, comments excluded, found no `sorry`, `admit`, `axiom`,
  `native_decide`, `ofReduceBool`, `reduceBool`, `implemented_by`, `extern`, `unsafe`, `opaque`,
  `partial`, `csimp`, `set_option`, `instance`, `notation`, `macro`, `syntax`, `elab`, `initialize`,
  `run_cmd`, `#eval`, `unseal`, `attribute [` or `open Classical` (searched for the 16 first
  modules, and for the five later ones `LargeR3`, `FourierR4`, `FourierR5`, `FourierSizes45`,
  `LargeR45`).
- The numeric certificates (48 rows, 1031 boxes for r ≤ 3; 62 further rows for r = 4, 5) are
  evaluated with `decide +kernel`: kernel reduction, no compiled code.

## 3. Checks of the programs

### 3.1 FP_r: fast search (`search/fp.c`) against a naive checker

`search/naive_q.c` was written from the Lean definition of `Q` in `FP.lean`, not from `fp.c`. It
enumerates every normalised A (no symmetry reduction) and every B ∋ 0 with two monotone prunes,
and checks every field of `Q` literally. Outputs were reduced to canonical forms and compared as
sets (`search/VALIDATION.md`). Classes found, naive = fast, no difference: r = 0, p = 31, 37: 0 = 0;
r = 1, p = 31, 37: 2 = 2; r = 2, p = 31, a = 5: 4 = 4, a = 6: 0 = 0; r = 3, p = 31, a = 6: 38 = 38
(390,701 pairs tested, 1,236 satisfy Q).

- A third, independent implementation of `Q`, written during the blind review of the paper
  (Section 4), gave exactly the naive counts at p = 31 and p = 37.
- Positive control: with progressions required to have at most |X| + r terms (one fewer than the
  conjecture allows), every pair satisfying Q at p = 31 becomes unsolved (r = 1: 16 of 16; r = 2:
  20 of 20; r = 3: 252 of 252). So the solvedness test is not vacuous, and the pairs are solved
  with no room to spare.
- Hostile review of `fp.c` and its driver (about 3.5 hours of tests): no bug found. It tested every
  helper against brute force; switched off each pruning and branching rule in turn (identical class
  sets: r = 1, p = 31; r = 2, p = 31, 37, 41; r = 3, p = 31, 37); switched off all prunes and the
  symmetry reduction (identical for r = 0 at primes 31 to 113, r = 1 at 9 primes from 31 to 71,
  r = 3 at p = 31); used a relaxed predicate with three conditions dropped, so that thousands of
  pairs qualify and the two rarely used branching rules are exercised (r = 3, p = 17: 4,771
  classes), all variants agreeing; and made further naive comparisons (r = 1 at p = 41, 43, 47,
  101; r = 2 at p = 31, a = 7, 8, and p = 37, a = 5 to 8; r = 3 at p = 31, a = 7), all equal. The
  production binary is byte-identical to a rebuild of the source with `gcc -O2 -march=native`.
- Production run: 708 jobs (r, a, p), 34, 112, 215, 347 for r = 0, 1, 2, 3; finished 708, missing 0,
  unsolved 0; about 17 hours (17.11 h in `SUMMARY.txt`, sum of wall-clock times, nice 10, shared
  4-core machine).

### 3.2 FP_r: agreement of the two programs

`search/fp.c` (C) and `rsearch/` (Rust) were written independently from `FP.lean`
(`search/results/compare/README.md`).

- Same 708 jobs; both report 0 unsolved. The Rust program re-checked every pair it found
  (136,416) with a slow literal checker of the Lean definitions: 0 disagreements.
- Pairs satisfying Q occur only at |A| = r + 3, at every prime of the range, and in no job for
  r = 0. `fp.c` counts 16, 20, 252 pairs (its canonical choice of A) for r = 1, 2, 3, and the Rust
  program 2, 4, 38 classes (32, 80, 1,236 normalised pairs).
- Class lists, reduced by `search/canon.py`: identical at every prime for r = 1 and r = 2 (414
  classes); for r = 3, identical at the 17 primes where `fp.c` was rerun to list its pairs
  (31, 37, 41, 43, 47, 101, 151, 199, 251, 307, 353, 401, 449, 503, 557, 601, 619).
- Totals: `fp.c` 28,584 pairs (0, 816, 1560, 26208 for r = 0, 1, 2, 3); Rust 136,416 normalised
  pairs. Rust time: 8.6 CPU hours for r = 3, under 6 minutes for r ≤ 2.

### 3.3 FPsmall: `bf/bf.c` (C) and `bf2/` (Go)

Written independently, from the Lean definitions. Both enumerate one representative A of each
affine orbit and all B ∋ 0.

- No failure at any prime p ≤ 29, r ≤ 3. The invariant counts N(p, r), r = −1..3, agree in all 50
  values (for example p = 29: 988, 10068, 63542, 247738, 610452).
- Positive controls: the weakened statements without δ_B, without δ_C and without the second
  clause of δ fail first at p = 13, 17 and 19 respectively, in both programs.
- The Go program has a naive mode over all pairs: agreement with the fast mode at every p ≤ 13 (94
  comparisons) and at p = 17 (all pairs), with further cross-checks (54 comparisons) at p = 17, 19,
  23 and with alternative orbit representatives and case boundaries up to p = 29.
- Excess 4 and 5 (not needed for the theorem): both programs find no failure at p = 29, where
  N(29, 4) = 832,753 and N(29, 5) = 272,944; no hypothesis pair with r = 4, 5 exists for p ≤ 23.
  A literal re-check of all 1,013,668 solution lines at p = 29 agrees.

## 4. Blind review of the paper

An independent referee, given the paper, the Lean development, the companion paper, the
Serra–Zémor text and the arXiv source of the conjecture, checked among other things: the statement
against `Statement.lean`; the finite proposition `Q` item by item against `FP.lean`; the main
reduction theorem and its axioms; the four slips recorded in the paper's remark on the published
proof of Serra–Zémor (all real); the arithmetic of the size corollary; the table of bounds against
the Lean tables; the small-prime table for p ≤ 19. It reported 17 findings, among them two
overclaims about the status of the computations (at the time one program was still running and the
other did not exist yet) and several misquotations and pointers; all were corrected. The status
text of the paper was changed only after both programs for FP_r had finished and agreed.

## 5. Re-runs from the files of this folder

Done on 16 December 2026 on a copy of this folder exactly as published (with the mathlib cache):

- Lean, from an empty build folder (only the mathlib cache was reused): `lake build
  LowDensity.SmallExcess.Main LowDensity.SmallExcess.LargeR3 LowDensity.SmallExcess.LargeR45`
  compiled every module, including all 21 new ones (about 38 minutes). On that machine (memory
  limit about 15 GB) the `lake` process itself was then killed for lack of memory while writing its
  build records for the last two modules, as it was in a second run; the compiled files were
  complete. The three top files were therefore also compiled directly with `lake env lean`
  (`Main.lean`, `LargeR3.lean`, `LargeR45.lean`): exit status 0, no errors, and
  `[propext, Classical.choice, Quot.sound]` for `smallExcessTarget_of_FP`, `smallExcess_ge_622`,
  `excess_le_four_ge` and `excess_le_five_ge`. `lean/scripts/CheckSmallExcess.lean` printed the
  same axioms, and `#print SmallExcessTarget` shows the statement of `Statement.lean` with
  `excess A B ≤ 3`.
- An earlier rebuild of the same Lean files, in the original working layout (identical new files;
  the base files differ from the published ones in comments only), ended with `Build completed
  successfully (18566 jobs)` and the same axioms.
- `python3 search/compare_rs_fp.py` reproduces `search/results/compare/compare_rs_fp.txt` exactly.
- `bf/bf.c` at p = 23 reproduces its recorded line (no failure); the Go program `bf2/` (fast mode,
  all p ≤ 29, about 13 s) reproduces `bf2/results/fast_all.txt` apart from timings.
- `rsearch selftest`: the threshold table of the Rust program equals `thrTable` of `FP.lean`
  (48 entries).
- The full searches for FP_r (about 17 hours and 9 CPU hours) were not rerun.

## Not checked

- The programs are not verified inside Lean. The finite propositions rest on the two programs for
  each, on the validation above, and on the match between program and Lean definition.
- A bug common to both programs of a pair would not be detected; the independence is that of
  separate implementations written from the same Lean definitions.
- Excess r ≥ 4 is not claimed except for r = 4 at p ≥ 776 and r = 5 at p ≥ 929 (Lean), r = 4, 5 at
  p ≤ 29 (both programs, Section 3.3), and all r at p ≥ 230 (r + 3) (companion project).
- The correction terms δ, which the source paper calls tentative, are used as printed there.
- No human expert review; the literature search was not exhaustive.
