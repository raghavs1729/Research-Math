# search/: the fast search for FP_r (C) and its tools

**What it checks.** `fp.c` checks the finite proposition `FP r` (r = 0, 1, 2, 3) defined in
`lean/LowDensity/SmallExcess/FP.lean`: for each prime 29 < p < T(r, a, b) it enumerates all pairs
(A, B) of subsets of ℤ/pℤ that satisfy the predicate `Q r` and tests that the trio (A, B, C) is
solved (progressions of at most |X| + r + 1 terms with a common difference). Expected output: no
unsolved pair. The thresholds T(r, a, b) are in `thr_lean.txt` (48 rows, copied from `FP.lean`).

**Build and run.**

```bash
cd search
gcc -O2 -march=native -o fp_prod fp.c
./fp_prod 1 31 thr_lean.txt 4          # one job: r = 1, p = 31, |A| = 4
python3 run_fp.py 4                    # all 708 jobs, 4 workers; one file per job in results/fp/
python3 summarize_fp.py > results/fp/SUMMARY.txt
```

`FP_DUMP=1` makes `fp_prod` print every pair satisfying `Q` (used for comparisons). `FP_SLACK=1`
asks for progressions with one term fewer than the conjecture allows (positive control: every pair
then becomes unsolved).

**Results.** `results/fp/`: one file per job (`r<r>_a<a>_p<p>.txt`), `SUMMARY.txt`
("jobs planned 708, finished 708, missing 0", `unsolved=0` in every row; about 17.11 hours in total,
the sum of wall-clock times on a shared four-core machine), `VERSION.txt` (hashes of `fp.c`,
`fp_prod` and `thr_lean.txt`).

**Comparison with the second program.** `rsearch/` (Rust) was written independently from the same
Lean definition. `python3 compare_rs_fp.py` compares the two result sets job by job; the output is in
`results/compare/compare_rs_fp.txt`, and `results/compare/README.md` describes the comparison: same
708 jobs, no unsolved pair in either program, matching counts, identical class lists after reduction
by `canon.py`. `naive_q.c` is a deliberately simple checker written from the Lean definition
(`gcc -O2 -o naive_q naive_q.c`; `./naive_q r p thr_lean.txt [a [b]]`); the validation of `fp.c`
against it is in `VALIDATION.md`.

**Other files.** `fourier_cert/` and `fourier_cert45/`: Python scripts that produced the interval
covers behind the Lean certificates for r ≤ 3 and r = 4, 5, with an exact-rational mirror of the Lean
checker (`leancheck.py`); `gen.py` generates and `emit.py` writes the Lean files. They are not needed
to check the theorems.
