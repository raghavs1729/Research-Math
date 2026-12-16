# bf/: brute force for FPsmall (C)

`bf.c` checks Conjecture 1.2 of arXiv:2402.15028v1 (both corrections) directly, for every prime
p ≤ 29 and every pair (A, B) with r ≤ 3: this is the finite proposition `FPsmall` of
`lean/LowDensity/SmallExcess/FP.lean`. It takes one representative A of each affine orbit, all
B ∋ 0, evaluates the hypotheses of the conjecture and then its conclusion, and reports every
failure. It was written from `lean/LowDensity/Statement.lean`.

```bash
gcc -O2 -o bf bf.c
./bf 23                                  # prime p <= 31
./bf 29 -part 0 3; ./bf 29 -part 1 3; ./bf 29 -part 2 3   # p = 29 in three parts; add the counts
```

Options `-nodB`, `-nodC`, `-nosec` drop one correction term (positive controls); `-v r` prints details of the
pairs of excess r (see `bf.c`).

Results are in `results/bf_p<p>.txt`: the number of orbits of nonempty sets A (one fewer than the
column "orbits of A" in the paper's table of small primes, which also counts the empty set), the count `hyp[r=...]` of pairs
satisfying the hypotheses for each excess, and `failures=0` for every prime. The counts agree with
those of the independent Go program in `../bf2/` (all 50 values N(p, r), p ≤ 29, r = −1..3). Run
time at p = 23: about 3 seconds in the recorded run.
