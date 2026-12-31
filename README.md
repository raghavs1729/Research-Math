# Research-Math

Mathematics research by Raghav Sharma (sole author), carried out with heavy use of AI systems.
Every project states on its first page how it was checked.
Corrections are welcome: raghavsharma1729@gmail.com.

| Project | What it contains |
|---|---|
| [`2026-11-number-theory-q-series/`](2026-11-number-theory-q-series/) | Proofs of published conjectures in q-series and number theory (Kanade–Russell–Tsuchioka–Warnaar; Nahm sums for E6/E7/E8; the Ramanujan Machine's unidentified ζ(5) constants; Zudilin's relations; Ramanujan's τ), results on Chebyshev's bias under GRH alone, with Lean 4 formalizations and every referee report |
| [`2026-12-integer-operators/`](2026-12-integer-operators/) | Counterexamples to A. Thom's conjectures on integer operators in group von Neumann algebras, conditional on the 2026 non-directly-finite group algebras: preprint [doi:10.5281/zenodo.25227757](https://doi.org/10.5281/zenodo.25227757), LaTeX source, both AI referee reports, check scripts |
| [`2026-12-sharp-3k-4-low-density/`](2026-12-sharp-3k-4-low-density/) | The sharp 3k − 4 inverse sumset conjecture modulo a prime (Grynkiewicz, arXiv:2402.15028, Conjecture 1.2) for p ≥ 230(r + 3), in particular for every \|B\| ≤ p/230: Lean 4 proof with no unproved hypotheses (unconditional since 16 Dec 2026); statement audit, proof outline; paper (50 pages): [doi:10.5281/zenodo.25270429](https://doi.org/10.5281/zenodo.25270429) |
| [`2026-12-sharp-3k-4-small-excess/`](2026-12-sharp-3k-4-small-excess/) | The same conjecture for excess r ≤ 3 at every prime p: computer-assisted, with a Lean 4 reduction (no unproved hypotheses) to two finite propositions, each checked by two independent programs (C and Go; C and Rust); Lean-only results for r ≤ 3, 4, 5 at p ≥ 622, 776, 929; formal proof of a theorem of Serra and Zémor; audit, programs, results; paper (15 pages): [doi:10.5281/zenodo.25300490](https://doi.org/10.5281/zenodo.25300490) |
| [`2026-12-sharp-3k-4-every-prime/`](2026-12-sharp-3k-4-every-prime/) | The same conjecture for every prime p with 4p ≥ 63(r + 3), in particular for every \|B\| ≤ 4p/63, with no lower bound on p: computer-assisted (Fourier certificates found by linear programming and checked in exact arithmetic), and the whole proof, including every certificate check, is a Lean 4 proof with no unproved hypotheses; audit, programs, results; paper (33 pages): [doi:10.5281/zenodo.25316633](https://doi.org/10.5281/zenodo.25316633) |
| [`2026-12-sharp-3k-4-large-primes/`](2026-12-sharp-3k-4-large-primes/) | The same conjecture, with no restriction on the sets, for every prime p ≥ p₀ (p₀ an absolute constant, not computed): Lean 4 proof with no unproved hypotheses (2,736 modules; complete 27 Dec 2026), through two theorems on sumsets on the circle, which are also formalized; Lean corollaries for equal summands and for compact sets on the circle up to density one quarter; paper (351 pages) [doi:10.5281/zenodo.25836349](https://doi.org/10.5281/zenodo.25836349), also on [alphaXiv](https://www.alphaxiv.org/abs/2612.sharp-3k-4-mod-p-all-large-primes) |
| [weighted-prime-races](https://github.com/raghavs1729/weighted-prime-races) (separate repository) | Weighted Chebyshev prime races: preprint [doi:10.5281/zenodo.21947101](https://doi.org/10.5281/zenodo.21947101), code and data |

## Verify it yourself

The Lean proofs are in `2026-11-number-theory-q-series/lean/`. With
[elan](https://github.com/leanprover/elan) installed:

```bash
cd 2026-11-number-theory-q-series/lean/lean-krtw
lake exe cache get && lake build && lake env lean scripts/PrintAxioms.lean
```

Details in [`2026-11-number-theory-q-series/VERIFY.md`](2026-11-number-theory-q-series/VERIFY.md).
The four sumset projects have their own Lean folders and build instructions in their READMEs.

## License

Code: MIT. Text, proofs and data: CC BY 4.0.
