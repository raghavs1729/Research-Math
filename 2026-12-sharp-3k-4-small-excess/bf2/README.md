# Second program for FPsmall (Go)

Independent exhaustive verifier of Conjecture 1.2 (both corrections, `lowdensity/LowDensity/Statement.lean`)
for all pairs with excess ≤ 3 at every prime p ≤ 29, written in Go from the Lean definitions without
access to `bf/bf.c`. Build: `go build -o bin/fast ./fast && go build -o bin/naive ./naive`; run
`./bin/fast` (all primes 2..29, about 13 s). Design notes in the header of `fast/main.go`.

Result (`results/fast_all.txt`): no failure; the invariant counts N(p, r) (sum over affine orbits of
A of the number of B ∋ 0 with Hyp and excess r) agree with `bf/bf.c` (`bf/results/`) in all 50
values (p ≤ 29, r = −1..3). Positive controls (dropping δ_B, δ_C, or the r ≥ 2 clause) fail first at
p = 13, 17, 19, as with `bf/bf.c`. Validation: `results/validation.txt` (naive all-pairs enumeration
at every p ≤ 13, 94 comparisons), `results/crosscheck.txt` (p = 17 all pairs; p = 17, 19, 23 one A per
orbit and every B; alternative representatives and case boundaries up to p = 29; 54 comparisons).
The two large class lists in `results/xcheck/` are not committed; their hashes are in
`results/LARGE_FILES_SHA256.txt`.

## Excess 4 and 5 (added later)
Option `-rmax 5` (default 3 keeps the original path, which reproduces `results/fast_all.txt`). Result
`results/fast_r45.txt`: no failure; N(p, 4) = N(p, 5) = 0 for p ≤ 23 (Hyp forces p ≥ 4r + 9), and at
p = 29: N(29, 4) = 832,753 and N(29, 5) = 272,944, equal to the counts of `bf/bf.c`. Validation in
`results/validation_r45.txt` (naive all pairs at p ≤ 13, B-only search at p ≤ 23 and for r ≥ 4 at
p = 29, literal re-check of all 1,013,668 solution lines at p = 29).
