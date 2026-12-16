# rsearch/: the second search for FP_r (Rust)

**What it checks.** The same finite proposition `FP r` (r = 0, 1, 2, 3) as `search/fp.c`, defined in
`lean/LowDensity/SmallExcess/FP.lean`. The program was written independently from the Lean
definition, in a different language and with a different search order: it enumerates A by its runs
and grows B by include/exclude branching with a closure rule. Every pair it finds is re-checked by
a slow literal checker of the Lean definitions (`src/naive.rs`). Expected output: no unsolved pair.

**Build and run** (no dependencies; Rust with `cargo`).

```bash
cd rsearch
cargo build --release
./target/release/rsearch job 1 4 31              # one job: r = 1, |A| = 4, p = 31
./target/release/rsearch full --threads 2 --out results   # all 708 jobs; resumable
```

The header of `src/main.rs` lists the other commands (`dump`, `naive`, `sample`) and flags that
switch single pruning rules off.

**Results.** `results/r0.tsv` to `results/r3.tsv`: one line per finished job (r, a, p, pairs,
classes, unsolved, node counts, `naive_checked`, `naive_bad`, CPU seconds). `results/classes_r*.txt`:
the canonical classes found (102, 312 and 3,952 lines for r = 1, 2, 3). `results/full.log`: the log
of the production run. In all 708 jobs `unsolved` and `naive_bad` are 0. Pairs satisfying `Q` occur
only at |A| = r + 3: 2, 4, 38 classes (32, 80, 1,236 normalised pairs) for r = 1, 2, 3 at every
prime of the range, and none for r = 0; 136,416 normalised pairs in all. CPU time: 8.6 hours for
r = 3, under 6 minutes for r ≤ 2.

**Comparison with `search/fp.c`.** `search/compare_rs_fp.py` compares the per-job results. The class
lists, reduced to canonical forms by `search/canon.py`, are identical at every prime for r = 1 and
r = 2 (414 classes) and for r = 3 at the 17 primes where `fp.c` was rerun to list its pairs;
`compare/` holds canonical lists of `fp.c` at several primes (31, 37, 101 and others). See `search/results/compare/README.md`.
