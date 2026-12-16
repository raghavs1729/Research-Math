# AI-assisted results in number theory and q-series (November 2026)

**This work was carried out with heavy use of AI systems. Raghav Sharma is the sole author.**
Every result listed as proved below was read by at least one independent AI referee told to
find errors, working with its own code. **No human expert has refereed any of it yet.** Novelty searches were
careful but not exhaustive. Corrections are very welcome: raghavsharma1729@gmail.com.

Companion to the earlier project on weighted prime races:
paper [doi:10.5281/zenodo.21947101](https://doi.org/10.5281/zenodo.21947101), code
[github.com/raghavs1729/weighted-prime-races](https://github.com/raghavs1729/weighted-prime-races).

## Results

| # | Result | Status | Where |
|---|---|---|---|
| 1 | **Kanade–Russell–Tsuchioka–Warnaar identity (i), for every k.** The first Andrews–Gordon-type identity stated after Conjecture 4.9 of arXiv:2404.03851 (conjectural there for k ≥ 3): Σ ∏ q^{(rᵢ+sᵢ)²+sᵢ²+sᵢ}/((q;q)_{rᵢ−rᵢ₊₁}(q²;q²)_{sᵢ−sᵢ₋₁}) = (q,q^{k+1},q^{k+2};q^{k+2})_∞/((q;q²)_∞(q;q)_∞). | Proved; **fully machine-checked in Lean 4** (`KRTW.krtw_identity`, standard axioms only); two independent referee reports | `01-krtw-identities/`, Lean: `lean/lean-krtw/` |
| 2 | **Identities (ii), (iii) and (iv) of the same paper, for every k.** Via the factorisation (F_k) K_k(x) = B_{k+1}(x)J_k(x), proved by a spectral analysis of a transfer operator; for (iv) the inserted weight telescopes. With Griffin–Ono–Warnaar this gives KRTW's Hall–Littlewood conjecture at z = 1 and z = q for every k. (The earlier k = 3 proofs by exact move chains are kept in `01-krtw-identities/KRTW-F-moves.md`.) | Proved; two independent referee reports for each proof (`all-k/REFEREE-F-all-k.md`, `REFEREE-iv-all-k.md`, `REFEREE-3-all-k.md`); series checks to q^400. **Not formalized in Lean** | `01-krtw-identities/all-k/` (proofs in `all-k/proofs/`) |
| 3 | **Nahm sums of the exceptional root systems.** For C the Cartan matrix of E8: Σ_{n∈ℕ⁸} q^{nᵀC⁻¹n/2}/∏(q)_{nᵢ} = 1/(q,q²,q³,q⁴,q⁷,q⁸,q⁹,q¹⁰;q¹¹)_∞, with four companions; the E6 analogue with five companions; a new formula for E7, Σ_{n∈ℕ⁷} q^{nᵀC(E7)⁻¹n/2}/∏(q)_{nᵢ} = (1/(2(q)_∞)) Σ_{k∈ℤ}(q^{3k²/4}+q^{7k²/4}); an infinite family. (Sun–Wang arXiv:2604.00847 state E6/E8 as numerical observations and list E7 with "?"; Cherednik–Feigin 2013 leave this "flat case" open.) | Proved; independent referees: complete. **E8 (with all four companions) and E7 fully machine-checked in Lean 4** (`Nahm.e8_vacuum_field`, `Nahm.e7_identity_bilateral_field`; Cartan matrices taken verbatim from Mathlib). E6 is not formalized and relies on Cao–Rosengren–Wang (JCTA 2024) Thm 1.4 | `02-exceptional-nahm-sums/proofs/`, Lean: `lean/lean-nahm/` |
| 3b | The classical **Andrews–Gordon identities**, every modulus 2k+1 and every i, in Andrews' product form (needed for E8) | Machine-checked in Lean 4 (`Nahm.andrews_gordon'`) | `lean/lean-nahm/Nahm/AG.lean` |
| 4 | **The three "unidentified" ζ(5)-level continued fractions** of Table 1 of arXiv:2308.11829 (Ramanujan Machine group, PNAS 2024): PCF[8(n⁵+(n+1)⁵) − 15(n³+(n+1)³) + 9(2n+1), −64n¹⁰] = 96/(372ζ(5) − π⁵); the other two are identified in terms of ζ(5), π and L-values of the weight-4 newform η(2τ)⁴η(4τ)⁴ (plus one further hypergeometric constant for the third). | Proved; independent referees: complete for all three | `03-ramanujan-machine-zeta5/U1`, `U2`, `U3` |
| 5 | Zudilin's relations (SIGMA 14 (2018) 086, eq. (6)) for (r,t) = (1/2,1/4) and (1/2,1/3) | Proved; independent referee: complete (ratios to 52 digits) | `03-ramanujan-machine-zeta5/Z/THEOREM-2.md` |
| 6 | **Chebyshev's bias under GRH alone (no linear independence).** Lower logarithmic density of {π(x;4,3) > π(x;4,1)} > 0.9109 (q = 4) and of {π(x;3,2) > π(x;3,1)} > 0.9347 (q = 3), certified in ball arithmetic; the density of the weighted race exists for all but countably many weights; several new sufficient conditions for existence; a reduction to finite models; barrier results. **The existence of the density at weight 0 under GRH alone is NOT proved.** | Main parts refereed (see each file's status); newest parts marked unrefereed | `04-chebyshev-bias-grh-only/` |
| 7 | Chebyshev's 1853 assertion at every x > 0: Σ_p χ₋₄(p) e^{−p/x} < 0 for all x > 0, with GRH for χ₋₄ as the only hypothesis | Machine-checked in Lean 4 | `lean/lean-cheb-allx/` |
| 8 | Monotonicity of the weighted Chebyshev bias for q = 3, 4 (computer-assisted, certified); certified non-monotonicity for conductors 163 and 232; explicit all-x theorems under GRH alone | Referee reports included | `05-weighted-races-grh/` |
| 9 | Ramanujan's τ over primes: Σ_{p≤x} τ(p)p^{−11/2}(1 − p/x) > 0 for every x > 5.5180546…, under GRH for L(s,Δ) alone, and equivalent to it | Referee: complete modulo listed citation gaps (repaired) | `06-ramanujan-tau/tau-race/` |
| 10 | τ(n) ≠ ±461, ±599, ±601 (cases left open in Goto, arXiv:2405.16723v1) | Proved; independent referees: complete. **The Diophantine core (x²² − 3x¹¹y² + y⁴ ≠ 461, −599 for all integers x, y) is machine-checked in Lean 4** (`Tau.no_solution_461`, `Tau.no_solution_neg599`); the reduction to prime powers (Balakrishnan–Craig–Ono–Tsai) and the 601 case are not formalized. ±463 rests on an uncertified PARI computation | `06-ramanujan-tau/tau-p4`, `tau-p2`, Lean: `lean/lean-tau/` |
| 11 | Smaller items: closing conjectures of recent partition-congruence papers, a corrected 3-sumfree-sequence conjecture, errata in several papers | Session-refereed only | `07-other/` |

**Known not to be new** (found by our own checks and recorded in the files): two of the
series identities in `07-other/ramanujan-series` (Chu 2018, 2020); five of the signed Nahm sums
in `02-.../proofs/GKPS-signed.md` (Zagier 2007, Wang 2024); the k = 2 cases of the families in
items 1–3; several sweep items (see `07-other/conj-sweep/RESULTS.md`).

**Hypotheses.** Results "under GRH" assume the Generalized Riemann Hypothesis for the stated
characters. A Lean proof of GRH for Dirichlet L-functions was announced on 2026-11-20; it is not
used anywhere here and is not yet refereed.

## What is machine-checked in Lean

Everything under `lean/` builds with `lake build` and uses only Lean's three standard axioms (propext, Classical.choice, Quot.sound): no `sorry`, no `native_decide`. Each project has a Mathlib-only statement file, a script that prints the axioms, and a script comparing the statement file with the proved file. Lean guarantees the proofs; what a reader should check is that each statement file says what the printed conjecture says.

| Lean project | Theorem |
|---|---|
| `lean/lean-krtw` | Kanade–Russell–Tsuchioka–Warnaar identity (i), every k |
| `lean/lean-nahm` | Andrews–Gordon identities; E8 Nahm-sum identity and companions; E7 identity |
| `lean/lean-tau` | x²² − 3x¹¹y² + y⁴ ∉ {461, −599} over the integers |
| `lean/lean-cheb-allx` | Σ_p χ₋₄(p)e^{−p/x} < 0 for every x > 0, from GRH(χ₋₄) |
| `lean/lean-allx`, `lean/lean-chebyshev`, `lean/lean-race`, `lean/lean-pi-series`, `lean/lean-ramanujan` | supporting and earlier results (see each README) |

## Papers

In `papers/`: PDFs and LaTeX sources (single author, AI disclosure on page one).

| Paper | DOI | Folder |
|---|---|---|
| The four Andrews–Gordon-type identities of Kanade, Russell, Tsuchioka and Warnaar: proofs for every level, with the first formalized in Lean (v2; v1 in `papers/krtw-identity/v1/`) | [10.5281/zenodo.24580916](https://doi.org/10.5281/zenodo.24580916) (v1; v2 to be added as a new version) | `papers/krtw-identity/` |
| Modular Nahm sums for the inverse Cartan matrices of E6, E7 and E8 | [10.5281/zenodo.24581514](https://doi.org/10.5281/zenodo.24581514) | `papers/nahm-sums-e6-e7-e8/` |
| Closed forms for the unidentified ζ(5)-level continued fractions of the Ramanujan Machine | [10.5281/zenodo.24581558](https://doi.org/10.5281/zenodo.24581558) | `papers/zeta5-continued-fractions/` |
| Factorial reduction for the Euler family of polynomial continued fractions | [10.5281/zenodo.24581584](https://doi.org/10.5281/zenodo.24581584) | `papers/factorial-reduction/` |
| Ramanujan's tau function: a sign theorem at every x and excluded values | [10.5281/zenodo.24581588](https://doi.org/10.5281/zenodo.24581588) | `papers/ramanujan-tau/` |
| Chebyshev's bias without linear independence: certified bounds, the possible atom at zero, and barriers | [10.5281/zenodo.24581611](https://doi.org/10.5281/zenodo.24581611) | `papers/chebyshev-bias-without-li/` |

File paths inside the documents refer to the working layout; see [`PATHS.md`](PATHS.md).

## How to verify

See [`VERIFY.md`](VERIFY.md). Each directory has its own README or RESULTS file with exact
statements, and every referee report is included next to the result it checks.

## License

Code: MIT. Text, proofs and data: CC BY 4.0.
