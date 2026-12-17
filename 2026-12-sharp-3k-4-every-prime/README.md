# The sharp 3k−4 conjecture modulo a prime at density 4/63, at every prime (December 2026)

**Status: machine-checked.** Conjecture 1.2 of D. J. Grynkiewicz, *The 3k − 4 Theorem modulo a
prime: high density for A + B*, [arXiv:2402.15028v1](https://arxiv.org/abs/2402.15028v1) (2024;
Mathematika 71 (2025)), with both corrections, holds for every prime p whenever 4p ≥ 63(r + 3). The
whole proof is in Lean 4 with mathlib: the kernel checks every certificate the proof uses. There is
no `sorry` and no `native_decide`, and `#print axioms` gives only `propext`, `Classical.choice`,
`Quot.sound`. The certificates were also checked in exact rational arithmetic outside Lean, by
several programs written independently of the certificate generator. Paper: [doi:10.5281/zenodo.25316633](https://doi.org/10.5281/zenodo.25316633).

## What is claimed

Let p be prime, A, B ⊆ ℤ/pℤ nonempty with A + B ≠ ℤ/pℤ, |A| ≥ |B|, C = −((ℤ/pℤ) ∖ (A + B)) and
|A + B| = |A| + |B| + r ≤ min{ |A| + 2|B| − 3 − δ_B , p − r − 3 − δ_C }, where δ_B, δ_C ∈ {0, 1} are
the two correction terms of the conjecture (defined in the paper and in `Statement.lean`). The
conjecture asserts arithmetic progressions P_A, P_B, P_C with a common difference such that
X ⊆ P_X and |P_X| ≤ |X| + r + 1 for X = A, B, C.

**Theorem.** This holds for every prime p with 4p ≥ 63(r + 3). In particular it holds whenever
|B| ≤ 4p/63. There is no lower bound on p.

**Corollary (A = B).** If |2A| ≤ 3|A| − 4 and |A| ≤ 4p/63 + 1, then A lies in an arithmetic
progression with at most |2A| − |A| + 1 terms.

## Lean statements

The statement uses the definitions `Hyp`, `Concl` and `excess` of
[`lean/LowDensity/Statement.lean`](lean/LowDensity/Statement.lean), unchanged from the two companion
projects. All names are in the namespace `LowDensity`.

```lean
-- LowDensity/EP63/Final.lean
theorem conjecture12_EP63 :
    ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), Hyp A B →
      63 * (excess A B + 3) ≤ 4 * (p : ℤ) → Concl A B
```

It is assembled from:

```lean
-- LowDensity/LargePrime/EveryPrime.lean: the theorem, given the case r ≤ 12
theorem conjecture12_EP63_of_small
    (hsmall : ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C →
      A.card ≤ B.card → B.card ≤ C.card → trioR A B C ≤ 12 →
      63 * (trioR A B C + 3) ≤ 4 * (p : ℤ) → False) :
    ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), Hyp A B →
      63 * (excess A B + 3) ≤ 4 * (p : ℤ) → Concl A B
-- LowDensity/EP63/Small.lean: the case r ≤ 12
theorem Extremal.ep63_small_false {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hr12 : trioR A B C ≤ 12)
    (h63 : 63 * (trioR A B C + 3) ≤ 4 * (p : ℤ)) : False
```

The proof reduces a counterexample to a sorted extremal failure (`Extremal` and `trioR` are the
notions of the low-density project) and closes four cases:

| Case (R = r + 3) | Lean | Method |
|---|---|---|
| p ≥ 230 R | `trio_lowDensity_unconditional` (low-density project) | Fourier analysis, no computation |
| p < 230 R, R ≥ 3000 | `Extremal.theoremE` (`LargePrime/T63Eff.lean`) | parametric certificates on 43 cells (`LargePrime/Cells/`) |
| p < 230 R, 16 ≤ R ≤ 2999 | `Extremal.bands_false` (`LargePrime/EveryPrime.lean`) | the cells cut into 185 bands of R (`LargePrime/Bands/`) |
| p < 230 R, 3 ≤ R ≤ 15 | `Extremal.ep63_small_false` (`EP63/Small.lean`) | 236 group certificates for the 2280 sizes (`EP63/Data/`) |

All three cases with p < 230 R use one Fourier inequality in certificate form,
`Extremal.adaptive_bound` (`LargePrime/Adaptive.lean`): for an extremal failure and any 17 real
coefficients satisfying two families of polynomial inequalities, it gives an explicit polynomial
inequality between |A|, |B|, r and p. Each certificate is a vector of exact rationals; the
inequalities it must satisfy are proved by `ring` identities with nonnegative coefficients and by a
Bernstein positivity checker (`LargePrime/BernZ.lean`, `EP63/Fixed.lean`) evaluated by the kernel
with `decide +kernel`.

## What is new compared with the earlier projects

The companion projects are
[`../2026-12-sharp-3k-4-low-density/`](../2026-12-sharp-3k-4-low-density/)
([doi:10.5281/zenodo.25270429](https://doi.org/10.5281/zenodo.25270429)): the conjecture for all r
when p ≥ 230 (r + 3); and
[`../2026-12-sharp-3k-4-small-excess/`](../2026-12-sharp-3k-4-small-excess/)
([doi:10.5281/zenodo.25300490](https://doi.org/10.5281/zenodo.25300490)): the conjecture for r ≤ 3
at every prime. Their Lean files are reused here unchanged. New in this folder:

- The density condition improves from p ≥ 230 (r + 3) to 4p ≥ 63 (r + 3), at every prime. The
  theorem is new in the range (63/4)(r + 3) ≤ p < 230 (r + 3) for r ≥ 4, apart from the primes
  p ≥ 776 when r = 4 and p ≥ 929 when r = 5 (covered by the second companion project).
- For A = B (Freiman's 3k − 4 problem modulo a prime) the result covers the whole range
  |2A| ≤ 3|A| − 4 when |A| ≤ 4p/63 + 1. Among the earlier results at an explicit density that we
  know of, the largest density was 1/230 from the first companion project.
- The Fourier inequality in certificate form, and three families of certificates verified by the
  Lean kernel.

The constant 63/4 is not optimal for the method: numerical linear programming suggests about 15.57
at leading order, but nothing below 63/4 is claimed. For p < (63/4)(r + 3) the conjecture remains
open apart from the earlier results surveyed in the paper. The literature search (arXiv listings,
the citation lists of the source papers, general web search) was carried out up to 17 December
2026 and was not exhaustive; we would be grateful to learn of omissions.

## Verify it yourself

### (a) Lean

With [elan](https://github.com/leanprover/elan) installed, in `lean/` (toolchain
`leanprover/lean4:v4.37.0-rc2`, mathlib pinned in `lake-manifest.json`):

```bash
lake exe cache get
for i in $(seq 0 42); do lake build LowDensity.LargePrime.Cells.C$i; done
lake build LowDensity.LargePrime.T63Eff
lake build LowDensity.EP63.Small
for i in $(seq 0 184); do lake build LowDensity.LargePrime.Bands.B$i; done
lake build LowDensity.LargePrime.EveryPrime
lake env lean LowDensity/EP63/Final.lean
```

The last command checks `EP63/Final.lean` in the kernel against the compiled modules. The file
ends with `#print axioms LowDensity.conjecture12_EP63`; expect
`[propext, Classical.choice, Quot.sound]`. `EveryPrime.lean`, `Small.lean` and `T63Eff.lean` print
the axioms of their main theorems in the same way. The new modules are not imported by the root file
`LowDensity.lean`, hence the explicit targets.

Practical notes:
- Each cell file takes 2–6 minutes and up to about 6 GB of memory; each band file 3–7 minutes and up
  to about 7 GB; `EveryPrime` about 11 minutes and about 10 GB (`lean` about 8 GB, `lake` about
  2 GB). On a 4-core machine with 15 GB of memory, building at most three files at a time, the
  whole build took about 7 hours of wall-clock time (about 18 CPU hours).
- `lake` repeats a harmless warning ("imports `Mathlib` … designed for use with the module system")
  a very large number of times; append `2>&1 | grep -v "designed for use with the module system"`.
  Do not write the unfiltered output of the last builds to a file: it runs to gigabytes.
- `lake build LowDensity.EP63.Final` was killed for lack of memory on our 15 GB machine: `lake`
  replays the stored messages of every imported module, including that warning. This is why the
  last step calls `lean` directly through `lake env`; it needs `EveryPrime` and `EP63.Small` built
  first, and took 16 seconds.

### (b) The programs

The certificates are produced by linear programs in floating point and then rounded to rationals;
everything after the rounding is exact. The checks below do not involve Lean.

| Check | Program | Run | Expected result |
|---|---|---|---|
| Theorem E: 43 cells and the coverage of Ω | `largeprime/scripts/cover/exact/final_check.py` (generator's exact checker, pure `fractions`) | in `largeprime/scripts/cover/exact/`: `python3 final_check.py ../../../cover/cells.json` | 0 uncovered rectangles; all 43 certificates pass every check; 2474 Bernstein boxes; about 5 min on one core |
| Theorem E, independent checker (I) | `largeprime/scripts/cover/independent/` | `python3 run_fourier_all.py`, `run_phys_all.py`, `run_obj_all.py`, `coverage.py`, `e2e.py`, `lemma_s.py` | all 43 cells pass; recorded results `*_results*.json`, `fourier_all.log` |
| Fixed sizes, first set (213 certificates) | `largeprime/scripts/small/check_small.py` | `python3 check_small.py 3 4 5 6 7 8 9 10 11 12 13 14 15` | 2280 pairs, 213 certificates, all PASS (about 2.5 min); see `recheck/rerun_check_small.log` |
| Banded cells (185 records) | `largeprime/scripts/small/check_bands.py` | `python3 check_bands.py bands/*.jsonl` | all records re-checked, 21 R-intervals, no uncovered interval (about 15 min); see `recheck/rerun_check_bands.log` |
| Fixed sizes and bands, independent checker (II) | `largeprime/scripts/small/referee/` | `bash run_all.sh` | Lemma S, S1 for every R, 278 band records, deep test (290,344,746 triples, 0 violations), coverage: all pass; see `recheck/rerun_referee.log` and `referee/REPORT.md` |
| Integer points, independent checker (III) | `recheck/indep.py`, `recheck/cover.py` | `python3 indep.py S1 ../largeprime/scripts/small`, `python3 indep.py S2 ../largeprime/scripts/small`, `python3 cover.py ../largeprime/scripts/small` | 2280 pairs, 0 bad; 1601 (pair, record) checks, 0 bad; coverage PASS; see the `.log` files |
| Second fixed-size set (236 group certificates, used in Lean) | `smallexcess-ep63/exact/check_all.py` | `cd smallexcess-ep63/exact && python3 check_all.py ../results/certs_grouped_all12.jsonl` | 2280/2280 |
| Same, independent checker (IV) | `smallexcess-ep63/indep/` (Go) | `cd smallexcess-ep63/indep && go run . ../results/certs_grouped_all12.jsonl`; negative controls `go run . -neg 10 …`, `go test .` | 2280/2280 |

The Python programs need Python 3; the exact checks use `fractions` (some use `gmpy2`), the linear
programs and floating-point screens use `numpy` and `scipy`, and a few symbolic checks use `sympy`.
Each script resolves its paths relative to its own folder.

Comments in the programs, the data files and the Lean files refer to working notes of the project
that are not part of this folder (`ADAPTIVE.md`, `EFFECTIVE.md`, `SMALL.md`, `T63-*.md`); their
content is in the paper: Theorem S1 of `SMALL.md` is the fixed-size case, Theorem S2 the banded
cells, `EFFECTIVE.md` Theorem E, and `ADAPTIVE.md` the Fourier inequality. Comments and recorded
logs also refer to the original working layout, in which the folder `lean/` was called
`lowdensity/`. The only source changes made for this copy are: the paths in the Python programs,
now computed relative to the folder `largeprime/`; folder names in comments and logs; and, in the Lean
files, comments only (see `AUDIT.md`).

## Folder → contents

| Folder | Contents |
|---|---|
| `lean/` | Lean 4 project: the published projects (unchanged) plus `LowDensity/LargePrime/` (Fourier inequality, cells, bands, assembly) and `LowDensity/EP63/` (fixed sizes and the final theorem) |
| `largeprime/` | `cover/cells.json` (the 43 cells of Theorem E); `scripts/cover/` (linear programs, exact checker, quadratic-program certificates, Lean generators, independent checker (I)); `scripts/small/` (first fixed-size set in `results/`, banded records in `bands/`, their exact checkers, Lean generators for the bands in `leanband/`, independent checker (II) in `referee/`); `scripts/blindlp/`, `scripts/lp/`, `scripts/poly/`, `scripts/exact/` (development programs of the linear programs and certificates); `data/constant/` (numerical experiments on the constant) |
| `smallexcess-ep63/` | The second fixed-size set: linear programs (`lp/`), exact checker (`exact/`), independent checker (IV) in Go (`indep/`), Lean generators (`lean/`), certificates and logs (`results/`) |
| `recheck/` | Independent checker (III) at integer points and its coverage test, with logs; logs of the re-runs of the generator checks and of checker (II) |
| `paper/` | `main.tex`, `main.pdf`: the paper |
| `AUDIT.md` | Checks performed and what was not checked |

## What is trusted

The Lean kernel checks the whole proof of `conjecture12_EP63`: the reduction to sorted extremal
failures, the low-density theorem, the Fourier inequality, and every certificate (cells, bands and
fixed sizes), including everything used from the companion projects (the integer 3k − 4 theorem,
Kneser's theorem). What is trusted is the Lean kernel and toolchain,
mathlib, and the statement `Statement.lean`, whose line-by-line comparison with Conjecture 1.2 of
the source paper is recorded in the first companion project. The programs and the paper are not
needed for correctness; they explain the proof and check the certificates a second time. No human
expert has refereed this work.

## The paper, authorship, licence

The paper is [`paper/main.pdf`](paper/main.pdf) (source [`paper/main.tex`](paper/main.tex)). It
can be read without Lean: it gives the mathematical proof, the certificates and their exact
verification, and a table relating each statement to its Lean declaration. It is deposited on
Zenodo, [doi:10.5281/zenodo.25316633](https://doi.org/10.5281/zenodo.25316633) (17 December 2026), together with a copy of
this folder; the deposit links commit `a9a560fe3b671a32d707b4d6d65f4ba7a13b1999`, which adds the
compiled paper to commit `77dc907425d700381d9cda8608fb9bba9cbb598b` cited in the paper.

This work was carried out with heavy use of AI systems; Raghav Sharma is the sole author.

Code is MIT-licensed unless a file says otherwise; `lean/LowDensity/Int/Kneser.lean` is Apache 2.0
(see [`lean/THIRD-PARTY.md`](lean/THIRD-PARTY.md)). Text (README, AUDIT, paper) is CC BY 4.0.
