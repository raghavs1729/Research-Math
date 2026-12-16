# Proof outline

This is a guide to the Lean files, not a substitute for them. Labels in capitals in the Lean
comments (DENSITY, EXCHANGE, GROWTH, COVARIANCE, SHELL) are the names of the working notes in
which the paper argument was first written; step numbers S0–S19 are the ones below. Steps
S6–S8 of the original paper argument (a rigidity statement and an auxiliary "collision
group") are not needed for the theorem proved here and were removed: everything runs inside
ℤ/pℤ. Steps S13–S15 and the last three rows of the table are only needed for the constants
below 3000.

Notation: R = r + 3; a ≤ b ≤ c are the sizes of the three sets of a trio; S = A + B.

| Step | Statement | File |
|---|---|---|
| S0 | Excess r ≤ 0. The excess is at least −1 by Cauchy–Davenport, and the case r = −1 is Vosper's theorem, proved in Lean by induction with the Dyson transform. The case r = 0 was a published input in earlier versions (`KnownSmallExcess`, `KnownExcessZero`); in the unconditional theorem it is treated like r ≥ 1 (last rows of this table) | `Density.lean`, `Vosper.lean`, `VosperNeg.lean`, `Final5.lean` |
| S1 | Trio form. The conjecture for pairs (A, B) follows from its symmetric form for triples (A, B, C) with 0 ∉ A + B + C, r = p − \|A\| − \|B\| − \|C\| and \|X\| ≥ r + 3 + δ_X (display (8) of the source paper) | `Trio.lean` |
| S2 | Extremal failure. If the trio form fails at p, choose a failure with r minimal and then the sum of squared sizes maximal. Such a failure is saturated, and no two of its sets lie in progressions of a common difference with lengths summing to at most p + 1 (`Prop211Published`, Proposition 2.11 (3) ⇒ (1); a hypothesis in earlier versions, now a theorem, see the last rows) | `Extremal.lean`, `Inputs.lean` |
| S3, S4 | In an extremal failure: r ≥ 1; every nonzero translate of a side overlaps it in at most R points; b ≤ 2a; b < 3R | `Density.lean` |
| S5 | Exchange lemma: bounds on how many sums are lost when points are deleted from a side, from the minimality of r | `Extremal.lean` |
| S9, S10 | Each of A, B is connected under steps from the difference set of the other (by Cauchy–Davenport); loss slopes for subsets, from S5 | `Loss.lean` |
| S11 | Signed-sum growth: a Plünnecke-type inequality for sums and differences of S with a connected set, valid in any abelian group, and its iteration | `Growth.lean` |
| S12 | Angular separation: under a nontrivial character of ℤ/pℤ, the images of two sides cannot lie in two arcs of total length less than 2π (from S2) | `Arcs.lean` |
| — | Basic spectral bound: every nontrivial character sum of S has modulus at most \|S\| − a; a lower bound for the number of pairs of S with difference in a given set | `Spectral.lean` |
| S16, S18 | Degree-4 Chebyshev filter: from a spectral bound q for S, a function of mass 1 supported on D + 2(S − S), with most of its mass on 2(S − S) and small ℓ² norm (Parseval) | `Filter.lean` |
| S17 | Nested-support inequality: a mass-1 function concentrated on a small set inside its support has large ℓ² norm | `Nested.lean` |
| S19 | Numeric certificate. S11, S16–S18 and the size bounds give an inequality in four real parameters (1/a, b/a, 1 − R/a, a doubling ratio) which, if p ≥ 3000 R, is impossible. Proved by a verified interval-arithmetic checker over ℚ on 404 boxes, evaluated in the Lean kernel | `CertStatement.lean`, `Certificate.lean` |
| — | Assembly | `Main.lean`, `Final.lean` |
| S13 | Pollard-type count: a lower bound for the number of representations in a sumset, without truncation (used for the constants below 3000) | `Pollard.lean` |
| S14, S15 | Improved spectral bounds. Every nontrivial character sum of S has modulus less than \|S\| − (17/16) a (from S12, S13 and r ≥ 1), and at most \|S\| − a (1 + (t − 1)² / (t² + 2(t − 1))) with t = b/a. Certificates for 1200 (840 boxes) and 1040 (2,319 boxes) | `Covariance.lean`, `Spectral2.lean`, `CertStatement2.lean`, `Certificate2.lean`, `Main2.lean`, `Final2.lean` |
| — | Seed-translate lemma. Write S = Y + V and D = Y − Y. For z = y₀ + v₀ in S, every d in Y − y₀ and every z′ in S satisfy d + z − z′ = (y + v₀) − z′ ∈ S − S. So a sample d + (z₁ − z₁′) + (z₂ − z₂′) of the leading term of the filter lies in 2(S − S) whenever d ∈ Y − y₀, an event of probability \|Y\|/\|D\| independent of the two pairs; the mass of the filter outside 2(S − S) gains the factor 1 − \|Y\|/\|D\| | `Filter3.lean` |
| — | Certificates for 600 (2,453 boxes) and 570 (3,711 boxes) with the improved filter, and assembly | `CertStatement3.lean`, `Certificate3.lean`, `Main3.lean`, `Final3.lean` |
| — | Degree-3 Chebyshev filter: the same construction with T₃ in place of T₄, supported on D + (S − S) + S, with most of its mass on (S − S) + S. A leading sample d + (z₁ − z₁′) + z₂ lies in (S − S) + S if z₁ − z₁′ ∈ V − V, or z₂ − z₁′ ∈ V − V, or d ∈ Y − y₀; given z₁′ the first two events are independent, so the failure probability is at most (1 − \|Y\|/\|D\|)(1 − c)(1 − \|V\|/\|S\|), where c is the probability that z₁ − z₁′ ∈ V − V | `Filter4.lean` |
| — | Certificate for 230 (9,052 boxes): at each point of the parameter domain either the degree-4 or the degree-3 inequality is refuted; assembly | `CertStatement4.lean`, `Certificate4.lean`, `Main4.lean`, `Final4.lean` |
| — | Integer 3k − 4 theorem for two distinct summands: if \|A\| ≥ \|B\| and \|A + B\| = \|A\| + \|B\| + r ≤ \|A\| + 2\|B\| − 3 − δ (δ = 1 if A is a translate of B), then A, B lie in progressions with a common difference of at most \|A\| + r + 1 and \|B\| + r + 1 terms, and A + B contains a progression with that difference of at least \|A\| + \|B\| − 1 terms. Proof: normalise (minimum 0, gcd 1); bound the sumset by reducing modulo the largest element and applying Kneser's theorem; count holes for the shorter set and for the long progression | `IntThreeKFour.lean` (statement), `Int/Defs.lean` to `Int/Main.lean`; `Int/Kneser.lean` is third-party |
| — | Proposition 2.11 (3) ⇒ (1) from the integer theorem: two sets inside progressions of a common difference with lengths summing to at most p + 1 are Freiman-isomorphic to sets of integers; the cover of the third set comes from the long progression inside the sumset | `IntThreeKFour.lean`, `Final6.lean` |
| — | The case r = 0 without a published input. For an extremal failure of excess 0 one has R = 3 and 3 ≤ a ≤ b ≤ 8; the argument S2–S19 goes through with the basic spectral bound (the lemmas that used r ≥ 1 are stated with an explicit lower bound on r), and a certificate on the line 1 − R/a = 1 − 3/a refutes it for p ≥ 690 | `CertStatementZ.lean`, `CertificateZ.lean`, `MainZ.lean` |
| — | Unconditional assembly: an extremal failure has r ≥ 0 (Vosper); r = 0 and r ≥ 1 are refuted by the two certificates | `MainZ.lean` |

In one sentence: a minimal counterexample is so rigid (S2–S5) that its sumset has a spectral
gap (S12 and the basic spectral bound); a Chebyshev polynomial in the convolution operator of
S then produces a function that is both spread out (small ℓ² norm, because p is large compared
with R) and concentrated on a small iterated sumset (because of the growth bounds S11), which
the nested-support inequality forbids.
