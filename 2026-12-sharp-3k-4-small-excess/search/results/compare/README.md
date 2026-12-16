# Comparison of the two programs for FP_r (16 Dec 2026)

Programs: `search/fp.c` (C) and `rsearch/` (Rust), written independently from `FP.lean`.

* Both ran all 708 jobs (r, a, p), 0 ≤ r ≤ 3, every prime 29 < p < T(r, a, b). Both report **no
  unsolved pair**. The Rust program re-checked every pair it found (136,416) with a slow, literal
  checker of the Lean definitions: 0 disagreements.
* Per job (`compare_rs_fp.txt`): pairs satisfying Q occur only at a = r + 3; fp.c counts 16, 20, 252
  (with its canonical choice of A) and the Rust program 2, 4, 38 classes (32, 80, 1,236 normalised
  pairs) for r = 1, 2, 3, at every prime of the range; 0 elsewhere, and 0 for r = 0.
* Class lists (canonical forms by `search/canon.py`): identical at every prime for r = 1 and r = 2
  (414 classes; `fp_canon_r12_allprimes.txt` vs `rsearch/results/classes_r1.txt`, `classes_r2.txt`),
  and identical for r = 3 at the 17 primes 31, 37, 41, 43, 47, 101, 151, 199, 251, 307, 353, 401, 449,
  503, 557, 601, 619 where fp.c was rerun with `FP_DUMP=1` (`fp_canon_r3_sample.txt` vs
  `rsearch/results/classes_r3.txt`).
* Run times: fp.c about 17 h (sum of per-job wall-clock times on a shared machine); Rust 8.6 CPU
  hours for r = 3 and under 6 minutes for r ≤ 2.
