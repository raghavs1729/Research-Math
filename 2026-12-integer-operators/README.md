# Counterexamples to Thom's conjectures on integer operators (December 2026)

**Preprint:** R. Sharma, *An integral self-adjoint group-ring element with eigenvalue 1/2: counterexamples to Thom's conjectures on integer operators*, 15 December 2026.
[doi:10.5281/zenodo.25227757](https://doi.org/10.5281/zenodo.25227757) · PDF and LaTeX source in [`paper/`](paper/).

## What is claimed

A. Thom (*Integer operators in finite von Neumann algebras*, arXiv:0711.2190, Conjectures 2.5 and 2.7) conjectured that every normal element of an integral group ring ZΓ, and of an integral crossed product, is an "integer operator". The spectral measure of an integer operator has no atom at 1/2.

- **Theorem A.** For every ε > 0 there is a finitely presented group Γ and a self-adjoint T in ZΓ with T ≥ 1/2 whose spectral measure has an atom at 1/2 of mass greater than 1 − ε, and an analogous element for an essentially free ergodic action. So both conjectures are false.
- **Theorem B.** Refinements in which the group is virtually torsion-free with a finite-index subgroup of type F, and the acting group is torsion-free of type F.

## What this depends on (read this before citing)

The groups are **not constructed here**. The results are conditional on existence theorems from 2026 preprints in the public repository `github.com/openai/math`:

| Result | External input | Status of that input |
|---|---|---|
| Theorem A | a finitely presented group whose group algebra over a finite field of characteristic two is not directly finite (preprint of 23 September 2026, Theorem 1.1) | formalized in Lean (statement and proof) according to its repository; we did not compile it; not refereed by a journal |
| Theorem B | a torsion-free group with a finite classifying space and the same property over F_2 (preprint of 4 October 2026, Theorem 1.1) | neither formalized nor refereed |

Conjecture 2.7 fails automatically once Conjecture 2.5 does (trivial actions); what the paper adds for 2.7 is that the action can be essentially free and ergodic.

What is new here: the integral rank argument (an integral matrix congruent to the identity modulo two with small von Neumann rank, built from a Higman-group matrix), the amplification to mass arbitrarily close to one, the passage to a single group-ring element, and the action version.

## How it was produced and checked

- The argument was found by an AI system (an OpenAI model) working from the cited preprints, then rewritten as a paper, re-derived and checked by a second AI system (Anthropic's Claude). Raghav Sharma directed the work and is the sole author.
- Two independent AI referee passes, each without access to the other's reasoning: one on the working argument, one on the finished paper. Neither found a mathematical error. The second asked for twelve fixes (mostly wording and notation); all were applied. See [`REFEREE-REPORTS.md`](REFEREE-REPORTS.md).
- Small finite identities used in the proofs were tested by the referees' own scripts in [`checks/`](checks/) (standard-library Python).
- **No human expert has refereed this.** Nothing here is formalized except the external input of Theorem A, by its own authors.

## Known limits

- [`known-gaps.txt`](known-gaps.txt): two classifying-space arguments are sketched with citations, not written in full; they affect only the type-F claims of Theorem B.
- [`unverified-citations.txt`](unverified-citations.txt): section numbers in some book citations were not checked against the books.
- The search for earlier statements of this consequence was not exhaustive; the paper says "to our knowledge".

Corrections are welcome (address in the top-level README).
