# Reading and checking the result

Read [P/Main.lean](P/Main.lean) first. No project predicate occurs in the new
definitions. Each comparison uses `Iff.rfl`, so the kernel must reduce the two
sides to the same proposition.

* Lines 18–28 define translates, a progression with an upper bound on its
  length, and the two exceptional cases where the correction is one.
* Lines 32–43 give Conjecture 1.2 and the order of the quantifiers. Compare
  with Grynkiewicz, arXiv:2402.15028v1, p. 3. Check the minus sign on the
  complement, integer subtraction for the excess, the order of the arguments
  to the two corrections, and the single nonzero step for all three covers.
* Lines 45–51 give both progressions when the summands coincide. The bound
  on the size of the set is written without division.
* Lines 55–68 give the compact-set statements. The metric circle has total
  measure equal to its circumference. The arc is closed, and its origin can
  depend on the set. The last result includes density exactly one quarter.
* Lines 70–79 link each statement to its proof. For the composition itself
  read [P/LargePrimesFinal.lean](P/LargePrimesFinal.lean), lines 15–16.
  The prime threshold is not computed.

## Independent check

From a fresh copy of this directory with the pinned compiler, run the following.
Use `lake build Mathlib` instead of the cache command if necessary.

```sh
sha256sum -c --quiet SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=2 python3 build.py -j 3 P.Main
lake env lean Check.lean
```

Inspect [Check.lean](Check.lean). It prints the axiom dependencies and requires
exactly `[propext, Classical.choice, Quot.sound]` for the four original results,
three corollaries and four restatements. It also walks the declaration tables
of every imported project module, including private names, and rejects any
axiom outside that list. The reported module count should equal
`find LowDensity P -name '*.lean' | wc -l`. A clean build checks the proofs
using the pinned Lean kernel. Checksums only establish which files were used.
