# Validation of the fast search `fp.c` against the naive checker `naive_q.c`

`naive_q.c` is written from the Lean definition of `Q` (`lowdensity/LowDensity/SmallExcess/FP.lean`),
not from `fp.c`. It enumerates every normalised A (no symmetry reduction) and every B ∋ 0 with only
two obviously monotone prunes (|A + B'| ≤ a + b + r and i_{B'}(t) ≤ r + 3), and checks every field
of `Q` literally at each complete pair. `fp.c` (with `FP_DUMP=1`) prints every pair it finds that
satisfies all of `Q`. Both outputs are reduced to canonical forms by `canon.py` (least form over
x ↦ ±x, A translated by a run start, B translated by an element) and compared as sets.

| r | p | a | naive: pairs tested / Q-pairs | fp: admissible leaves | classes (naive = fp) | diff |
|---|---|---|---|---|---|---|
| 0 | 31 | all | 513 / 0 | 0 | 0 = 0 | none |
| 0 | 37 | all | 549 / 0 | 0 | 0 = 0 | none |
| 1 | 31 | all | 4,791 / 32 | 16 | 2 = 2 | none |
| 1 | 37 | all | 4,863 / 32 | 16 | 2 = 2 | none |
| 2 | 31 | 5 | 30,208 / 80 | 20 | 4 = 4 | none |
| 2 | 31 | 6 | 33,040 / 0 | 0 | 0 = 0 | none |
| 3 | 31 | 6 | 390,701 / 1,236 | 252 | 38 = 38 | none |

(The naive program finds each class several times because it does not reduce by symmetry.)
No pair satisfying `Q` was unsolved in any run.

## Positive control for the solvedness test
With `FP_SLACK=1` the program requires progressions of length at most |X| + r (one less than the
conjecture allows). At p = 31 every pair satisfying Q is then reported unsolved (r = 1: 16 of 16,
r = 2: 20 of 20, r = 3: 252 of 252), so the test is not vacuous: every pair found is solved, and
only just.

## Third implementation of Q (paper referee)
The blind referee of the paper wrote its own checker of Q from `FP.lean`
(`qcheck.c`, not included here) and obtained, at p = 31, exactly the counts of
`naive_q.c` (pairs tested / pairs satisfying Q: r = 0: 513/0; r = 1: 4,791/32; r = 2, a = 5:
30,208/80; r = 2, a = 6: 33,040/0; r = 3, a = 6: 390,701/1,236), and at p = 37: r = 0: 549/0,
r = 1: 4,863/32.

## Hostile review
Unit tests of every helper against brute force; ablation of every pruning/branching rule (identical
classes); "everything off" runs identical for r = 0 (p = 31..113), r = 1 (p = 31..71), r = 3
(p = 31); relaxed predicate (items 2, 3, b ≤ c dropped) exercising the special mode and singleton
completion on thousands of pairs (e.g. r = 3, p = 17: 4,771 classes), all variants agreeing; further
naive comparisons r = 1 at p = 41, 43, 47, 101; r = 2 at p = 31 (a = 7, 8), p = 37 (a = 5..8); r = 3 at
p = 31 (a = 7): all equal. No bug found.

Numbering: fp.c's comments use Q1–Q12; FP.lean's items 1–11 correspond as follows: Q1+Q6 → item 1
(sizes), Q2 → 2, Q3 → 3, Q4 → 4, Q5 → 5, Q7 → 6, Q8 → 7, Q9 → 8, Q10 → 9, Q11 → 10, Q12 → 11.
