# The large-prime theorem

For all sufficiently large primes, Conjecture 1.2 of Grynkiewicz
(arXiv:2402.15028v1) holds. The bound on the prime is existential.

Start with [the independent statements](P/Main.lean) and the [audit guide](AUDIT.md).
The proof in [LargePrimesFinal](P/LargePrimesFinal.lean) applies the bridge to two
circle theorems. One treats circumferences greater than four. The other treats
circumference four with rational endpoints after translation and the small-count
hypotheses in `CirclePlan.QuarterTheoremSmall`.

| Result | Lean declaration |
|---|---|
| Circle above four | `CirclePlan.Assemble.circle_final` |
| Circle at four | `CirclePlan.Assemble.quarter_final` |
| Bridge | `BridgePlan.Assemble.theoremC_final` |
| Large primes | `BridgePlan.Assemble.largePrimeTheorem_final` |
| Equal summands in the prime cyclic group | `BridgePlan.Assemble.corollaryAA_final` |
| Compact sets of equal mass on a circle | `CirclePlan.equalMass` |
| Compact sets on the unit circle up to density one quarter | `CirclePlan.jingMeng` |

[Equal.lean](P/Corollaries/Equal.lean) recovers a progression inside the doubled
set from the covering of its negative complement. [Circle.lean](P/Corollaries/Circle.lean)
samples compact sets on prime grids and passes to a bounded multiplier. Thus both
circle inputs enter the new compact-set results through the large-prime theorem.

## Reproduce

Run from this directory with Python 3 and Lean 4.37.0-rc2. Keep the pinned
Mathlib revision. The build includes the local libraries `P` and `LowDensity`.

```sh
sha256sum -c --quiet SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=2 python3 build.py -j 3 P.Main
lake env lean Check.lean
```

If the dependency cache is unavailable, run `lake build Mathlib` in its place.
The finite certificates in `P/Bridge/Finite2/Data` require substantial kernel
computation. Reduce the job count on memory-constrained machines. See
[BUILD.md](BUILD.md) for the build record, including the completed release build
of 27 December 2026, and [STATE.md](STATE.md) for the state of each item.
