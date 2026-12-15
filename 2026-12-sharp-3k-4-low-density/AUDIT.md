# Checks performed

All checks below were done by AI systems on 15 December 2026. No human expert has refereed
the work.

## 1. Statement against the paper

An auditor that had not taken part in the formalisation compared `lean/LowDensity/Statement.lean`
with Conjecture 1.2 of arXiv:2402.15028v1 (p. 3), line by line. Result: no mismatch.

- \|B\| ≤ \|A\| and C = −(G ∖ (A + B)) as in the paper.
- Both bounds have the paper's direction and constants: \|A\| + 2\|B\| − 3 − δ_B and
  p − r − 3 − δ_C.
- Both rules for δ are transcribed, including the second one (r ≥ 2, the other two sets
  translates of each other of size r + 4).
- All arithmetic is in ℤ; there is no truncated natural-number subtraction.
- The conclusion asks for one common nonzero difference and covers all three sets by
  progressions of at most \|X\| + r + 1 terms. Under the hypotheses \|X\| + r + 1 < p, so the
  conclusion is not trivially satisfiable.

## 2. The theorem is not vacuous

p = 12007 (prime), A = {0, 1, 2, 3, 5, 6}, B = {0, 1, 2, 4}: \|A + B\| = 11, r = 1,
δ_B = δ_C = 0, 11 ≤ 6 + 8 − 3 and 11 ≤ p − 4, and 3000 (r + 3) = 12000 ≤ p. The hypotheses
hold with r = 1, a case not covered by the assumed inputs. The same sets at any prime
p ≥ 2281 (for example p = 2281) give an instance for the constant 570, and at any prime
p ≥ 920 (for example p = 929) an instance for the constant 230.

## 3. The two assumed inputs

- **Proposition 2.11.** The first Lean version assumed the implication (3) ⇒ (1) for every
  admissible trio, including excess r = −1. The paper's proposition uses its own δ (equal to 1
  for any translate, whatever r), so at r = −1 the first version asked slightly less of the
  sets than the paper does. The audit caught this. Fix: the assumed statement
  (`Prop211Published`) is now restricted to r ≥ 0, where the Lean premise is at least as
  strong as the paper's, and the r = −1 instances are derived in Lean from `KnownSmallExcess`
  (`lean/LowDensity/Inputs.lean`).
- **Excess r ≤ 0.** The source paper asserts this on p. 6. For r = −1 it is Vosper's theorem.
  For r = 0, Hamidoune–Rødseth alone needs 7 ≤ \|A\| + \|B\| and \|A + B\| ≤ p − 4; the paper
  covers the remaining instances by a short derivation from the characterisation of
  \|A + B\| = \|A\| + \|B\| and Vosper duality. We rely on that passage and did not re-derive it.
- The formalisation's own audit reports brute-force searches for counterexamples to the two
  inputs at small primes (p ≤ 19 and p ≤ 17 respectively) with none found. This is a sanity
  check of the transcription, not a proof.

## 4. Trust scan

No `sorry`, `admit`, `axiom` declaration, `native_decide`, `Lean.ofReduceBool`,
`implemented_by`, `extern`, `unsafe` or `opaque` assumption in any file. The certificate is
evaluated with `decide +kernel`; the checker's soundness (`checkBox_sound`, `split_cover`,
`cover_sound`) is proved over ℝ with closed boxes, and the root box covers the whole
parameter domain. The certificates for 1200, 1040, 600 and 570 use the same checker with a
sharper spectral ratio and, for 600 and 570, the improved filter bound; each is cut into
pieces of at most 50 (respectively 24) terminal boxes, every piece is its own
`decide +kernel` theorem, and the pieces are glued by a proved step lemma.

## 4a. The constants below 3000

The formalisation's own three hostile audits (one per final file) found no defect. For the
570 chain the audit rebuilt all 27 modules from nothing, ran `leanchecker` on the new
modules, re-derived the seed-translate lemma by hand, and re-implemented the certificate
numerically: the hardest point is t = 1, w = 0, u → 0, z = 7 with pointwise threshold about
563.6, so 570 is close to the limit of this certificate shape.

## 4b. The constant 230

Checked so far: the statement of the degree-3 filter and its inner-mass bound were re-derived
by hand by the checker that rebuilt the files (support, mass one, the Parseval bound with
\|T₃\| ≤ 1 on [0, 1], and the three events with conditional independence given z₁′), and the
files were rebuilt as described below. A separate hostile audit of this last chain, like the
ones for 3000, 1040 and 570, had not been completed when this version was published.

## 5. Independent rebuild

The Lean sources were built from nothing from a clean export in a separate container
(Lean v4.37.0-rc2, mathlib from the pinned manifest and its prebuilt cache, `lake build`):
build completed successfully (18,497 jobs, 39 minutes); `#print axioms` for all fourteen
final theorems (`lowDensity_3000`, `smallSet_3000`, `lowDensity_3000_at`, `lowDensity_1040`,
`smallSet_1040`, `lowDensity_1200`, `lowDensity_1040_at`, `lowDensity_570`, `smallSet_570`,
`lowDensity_570_at`, `lowDensity_600`, `lowDensity_230`, `smallSet_230`,
`lowDensity_230_at`) gave `propext`, `Classical.choice`, `Quot.sound`. Internal references
were then removed from comments in 16 files (no certificate file other than
`Certificate.lean` was edited), those files were recompiled, and the full build was run again
on the published bytes. Earlier public versions (3000; then 570) were built the same way.

## Not checked

- The two published inputs themselves.
- That the conjecture's correction terms δ, which the source paper calls tentative, are the
  final ones.
- Exhaustive priority search.
