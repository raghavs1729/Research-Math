# Checks performed

All checks below were done by AI systems on 15 and 16 December 2026. No human expert has refereed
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
hold with r = 1, a case not covered by the inputs that the first versions assumed. The same sets at any prime
p ≥ 2281 (for example p = 2281) give an instance for the constant 570, and at any prime
p ≥ 920 (for example p = 929) an instance for the constant 230.

## 3. The two inputs assumed by earlier versions (both now proved in Lean, see 4d)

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

The statement of the degree-3 filter and its inner-mass bound were re-derived by hand by the
checker that rebuilt the files (support, mass one, the Parseval bound with \|T₃\| ≤ 1 on
[0, 1], and the three events with conditional independence given z₁′). The formalisation's
fourth hostile audit (230 chain) reports no defect: from-scratch rebuild of all modules,
`leanchecker` on the new modules including the certificate, exact rational tests of the
degree-3 filter on 13,604 instances in ℤ/N, and an independent numerical re-implementation
of the certificate claim (minimum margin 0.049 at 230; the claim fails at 210, so 230 is
close to the limit of this certificate shape).

## 4c. Vosper's theorem and the case r = −1

`Vosper.lean` states Vosper's theorem as: if \|A\|, \|B\| ≥ 2 and
\|A + B\| = \|A\| + \|B\| − 1 ≤ p − 2, then A and B are arithmetic progressions with a common
nonzero difference. `KnownExcessZero p` is the statement of Conjecture 1.2 restricted to
excess exactly 0 (`Hyp A B → excess A B = 0 → Concl A B`), and
`knownSmallExcess_of_excessZero` derives the old hypothesis from it. These statements were
read against `Statement.lean` by the checker that rebuilt the files. The formalisation's fifth
hostile audit (of `Vosper.lean` and `Final5.lean`), completed after that version was
published, reports no defect.

## 4d. The unconditional theorem (16 December 2026)

- **What the final claim rests on.** `lowDensity_230_unconditional` has type
  `LowDensityTarget 230` and no hypotheses. `Statement.lean` (and `Trio.lean`, the build
  configuration, the mathlib pin and the toolchain) are byte-identical in the formalisation's
  repository to the versions behind the previous public release, so the statement audit of
  section 1 and the non-vacuity witnesses of section 2 apply to the unconditional theorem
  unchanged. There is exactly one definition of each of `Hyp`, `Concl`, `LowDensityTarget`,
  `SmallSetTarget` on ZMod p in the project.
- **Integer 3k − 4 theorem.** The statement `IntThreeKFour` was read by the checker that
  rebuilt the files: sets of integers, \|A\| ≥ \|B\|, excess r with
  r ≤ \|B\| − 3 − δ, δ = 1 exactly when A is a translate of B; conclusion with one common
  positive difference, at most \|A\| + r + 1 and \|B\| + r + 1 terms, and a progression of
  at least \|A\| + \|B\| − 1 terms inside A + B. It is a theorem here, so a transcription
  error could only make the Lean development fail to compile, not make the final claim wrong.
  The formalisation reports a brute-force test of the statement (all pairs of subsets of
  {0, …, 14} and 2·10⁷ random instances) with no counterexample.
- **Third-party file.** `lean/LowDensity/Int/Kneser.lean` was compared by the checker with
  the two upstream files at the commit named in `lean/THIRD-PARTY.md`, fetched from the
  public repository: the only differences are the header comment and the import /
  `module` / `public section` lines; no declaration differs. The licence text is identical
  to the upstream `LICENSE`. The file is compiled and kernel-checked like every other file.
- **Trust scan repeated on all 54 files:** no `sorry`, `admit`, `axiom` declaration,
  `native_decide`, `Lean.ofReduceBool`, `implemented_by`, `extern`, `unsafe`, `opaque`.
- **Sixth hostile audit (of the unconditional claim), by the formalisation.** Result: no
  defect. It rebuilt a fresh copy of all modules (18,539 jobs), confirmed the types and axioms
  of the final theorems, checked that the statement files had not drifted, re-read the new
  files (integer theorem, the reduction, the r = 0 certificate and its domain, the final
  assembly), and reports 18.2 million concrete instances of the hypotheses (primes up to
  2069, r ≤ 5) with no violation of the conclusion; this last test is a consistency check, not
  evidence about large r. It noted outdated wording in three comments, since corrected, and
  that `IntThreeKFour` asks for some common difference g > 0 (not the gcd) and uses the
  corrected length bound \|B\| + r + 1 for B.
- **Comment-only update.** The three corrected comments (`Statement.lean` docstring of
  `LowDensityTarget`, header of `Final6.lean`, header of `IntThreeKFour.lean`) were compared
  by diff with the previous public version: no declaration changed. Because a docstring is
  stored with its declaration, every module was recompiled; the build completed successfully
  with the same axiom reports.

## 5. Independent rebuild

The Lean sources were built from a clean export in a separate container (Lean v4.37.0-rc2,
mathlib from the pinned manifest and its prebuilt cache, `lake build`, every project module
compiled): build completed successfully (18,539 jobs, 35 minutes on 4 cores); the build
prints 110 `#print axioms` reports (106 distinct theorems), among them `lowDensity_230_unconditional`,
`smallSet_230_unconditional`, `trio_lowDensity_unconditional`, `intThreeKFour`,
`prop211Published`, `vosper`, the two certificates `certFor4_230` and `certZero_230`, and all
earlier final theorems; every one of them gave only `propext`, `Classical.choice`,
`Quot.sound`. Internal references were then removed from comments, as for earlier releases
(a few comment lines in 22 files; no certificate file other than `Certificate.lean`, and not
the third-party file), the affected modules and everything depending on them were
recompiled, and the full build was run again on the published bytes. Earlier public versions (3000; 570; 230; Vosper) were built the same way.

## Not checked

- Whether the earlier, conditional theorems' hypotheses match the published statements word
  for word matters no longer for the final claim; it was audited in section 3.
- That the conjecture's correction terms δ, which the source paper calls tentative, are the
  final ones.
- Exhaustive priority search.
