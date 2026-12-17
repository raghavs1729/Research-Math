# Referee report: SMALL.md, Theorems S1 and S2 (the conjecture at every prime with 4p ≥ 63(r+3))

Blind, hostile referee. Scope: SMALL.md §§0–3, the Lean statements it relies on, the authors' scripts
(`ptcert.py`, `check_small.py`, `band.py`, `cover_band.py`, `check_bands.py`, `fastF.py`, `vpc2.py`), and the
FINAL data:
- `results/G{3..15}.json`;
- the union of the ok records in `bands/{easy,medium,medium_a,medium_b,medium_c,medium_d,corner1,corner2,corner3}.jsonl`:
  278 ok lines, which are 185 distinct (cell, band) records, each with exactly one certificate.

The final run read files that did not change during it (sha256 prefixes in `out/input_hashes_before.txt` and
`out/input_hashes_after.txt`, identical). Logs: `logs/run_all_final.out` and `logs/*_final.log`.

All computations below were redone with code written for this report (`scripts/small/referee/`). It uses
only `gmpy2.mpq` and Python integers. It imports none of `ptcert`, `band`, `vpc2`, `fastF`, `mpoly`, `polyqp`,
`pcell2` or `cc`. It does not use Lemmas F or P, the union set, or the closed form in σ. Convexity is used in only
two places, and in both the leading coefficient z0 ≥ 0 is checked exactly: convexity in p, in the end-only
objective checks at integer points with R > 60 (§5.3); and convexity in N, in the band objective check (§5.4).

## 0. Verdict

| item | verdict |
|---|---|
| S1 (i) union set U ⊇ every pair's hP set | PASS |
| S1 (ii) closed-form maximisation in σ | PASS |
| S1 (iii) p_lo, p_hi, convexity in p | PASS |
| S1 (iv) Lemma F′ (degenerate cell, ρ = 1 − 3/R < 1, w ≤ 0) | PASS |
| S1 (v) scaled ↔ unscaled certificates | PASS |
| S1 computation, R = 3, …, 15 (213 certificates, 2280 pairs) | PASS, independently re-verified |
| `fastF.check_F_fast` (coordinator's request) | PASS |
| S2 (i) relaxation ⊇ every hP triple | PASS |
| S2 (ii) corner enumeration in `check_P_b` | PASS |
| S2 (iii) Fourier domain with ρ = 1 − 3/R2 | PASS |
| S2 (iv) objective on δ ∈ [1/R2, 1/R1], N ∈ {63/4, 230} | PASS |
| S2 (v) coverage logic of `check_bands.py` | **FAIL (bug)**: it can report PASS for an incomplete cover. It does not affect the final data (§4 (v)). |
| S2 computation (278 ok records = 185 distinct certificates) | PASS, independently re-verified |
| S2 coverage, every R in [16, 2999] | PASS, independently: polygon proof and exhaustive integer test |
| Assembly (§0 of SMALL.md) | PASS |

Conclusion: I found no gap in the mathematics. The computational claims for 3 ≤ R ≤ 2999 hold for the final files.
One checker bug in `check_bands.covers` must be fixed. Together with the Lean theorems `trio_lowDensity_unconditional`
and `Extremal.theoremE`, this establishes the every-prime statement as a computer-assisted proof. It is not a Lean
proof: S1 and S2 are not formalised.

## 1. What the Lean interface requires

`Extremal.adaptive_bound` (Adaptive.lean): for a sorted extremal failure with a = |A|, b = |B|, r = trioR,
R = r + 3, and any θ with z0, zA, zB, zD ≥ 0 and
- (hF) `fourier θ s x z w ≥ 0` for real s, x, z ≥ 0, x ≤ a, z ≤ b, |w| ≤ sxz, (s + x ≤ b + r ∨ s + z ≤ a + r);
- (hP) `phys θ σ α β ≤ physBound θ σ α β [σ>0] [α>0] [β>0]` for naturals with α, β ≤ R, σ ≤ |A+B|,
  α > 0 → b − 3 + 2α ≤ σ, β > 0 → a − 3 + 2β ≤ σ, σ = 0 → α = β = 0,

one has `objective θ a b r p ≥ 0`. Note that α is tied to b and β to a. Also |A+B| = a + b + r (`Extremal.card_add`),
so the σ-range is exactly [0, a + b + r]. A certificate with objective < 0 is a contradiction.

Region facts, all Lean: R ≥ 3 (`Bad.zero_le_trioR`); R ≤ a (`Admissible`: |A| ≥ r + 3 + δ, δ ≥ 0);
b ≤ 2a (`card_le_two_mul`); b < 3R (`card_lt_three_mul`); p = a + b + c + r (definition of `trioR`).

## 2. Theorem S1 (3 ≤ R ≤ 15): soundness review

**(i) PASS.** Let (σ, α, β) be in the hP set of a pair (a, b) of a group G. If σ = 0, then α = β = 0, and (0,0,0) ∈ U.
If σ ≥ 1, then σ ≤ a + b + r ≤ a_max + b_max + r. Also α > 0 ⇒ σ ≥ b − 3 + 2α ≥ b_min − 3 + 2α, and likewise
for β. θ_L depends only on R, so one inequality serves the whole group. `phys_points_g`/`phys_exact_g` implement
exactly this U (lo = max(1, b_min − 3 + 2α, a_min − 3 + 2β)).

**(ii) PASS.** For fixed (α, β), (Φ − Bd)/R² = −σ²/R² + c1·σ/R + c0 (this uses s4 = −1, which holds for every
stored certificate). This is concave. Its maximum over the integers of [lo, Smax] is at clamp(⌊v⌋) or clamp(⌈v⌉),
v = c1R/2, and the code evaluates {lo, Smax, clamp⌊v⌋, clamp⌈v⌉}. `math.floor` and `math.ceil` of a `Fraction`
are exact. On U \ {(0,0,0)} we have σ ≥ 1, so iS = 1; iA, iB and max(iA, iB) are as in `physBound`. At (0,0,0)
the value is Φ − bound = 0 − z0. In any case, my check (§5.2) does not use this.

**(iii) PASS.** p = a + b + c + r with c ≥ b (sorted), so p ≥ a + 2b + r. The extremal failure has R″ ≤ R
(`exists_extremal`), so 63R″ ≤ 4p and p ≥ ⌈63R″/4⌉. p ≥ 230R″ would make the admissible extremal trio solved
(`trio_lowDensity_unconditional`), so p ≤ 230R″ − 1. In `objective` the only term quadratic in p is
p·z0(p − 1), so the p²-coefficient is z0_L = R²z0 ≥ 0, and the objective is convex in p. p_lo ≤ a + 2b + r ≤
10R − 6 < p_hi always. My check (§5.2) evaluates every integer p in [p_lo, p_hi] and does not need convexity.

**(iv) PASS.** Lemma F (EFFECTIVE.md §3) with m1 = m2 = μ and ρ = 1 − 3/R:
- *Affine step and F2.* The set of μ′ ∈ [m1, m2] with z ≤ μ′ is {μ}, so the affine-in-μ step is trivial. F2
  (μ′ = z ∈ (m1, m2]) and F4 at μ = z are vacuous. `check_F` and `check_F_fast` skip exactly `inner_z` and
  `bdryA_z` when m2 == m1. A degenerate box [m, m] is fine in `certify_box` (a zero-width axis is never split, and
  `bern1` with interval width 0 gives the constant).
- *Where ρ enters.* Only the outer end e = μ + ρ − x or L + ρ − z enters, and `bdryB`/`bdryA` use `C.rho`
  (`PtCert.rho` = (R−3)/R). The inner region, AM–GM and concavity do not involve ρ. At R = 3 (ρ = 0), `bdryA` with
  z > L + ρ evaluates G at negative s. This can only cause false failures.
- *Sign of w.* With w ≤ 0 (true for all 213 certificates), wsign = −1 and `Gpoly_mu` adds +w·sxz = −|w|sxz.
  This is min over |w′| ≤ sxz of θ.w·w′, the worst case in hF.
- *Other conditions.* Ps > 0 is enforced (`inner_qp` fails otherwise). AM–GM holds for every κ ∈ (0,1).
- *One check per group.* The coefficients are constant, so G does not depend on μ, and D(λ, μ, ρ) is monotone in
  λ and μ. Hence the check on (a_max/R, b_max/R) covers every pair of the group.

**(v) PASS.** `unscale`: Ps, Px, Pz, z0, zA, zB, zD ×R²; ya, yb, yc, w ×R; quartic part unchanged. Lemma S(1)–(3)
was verified symbolically with my own polynomial code for each of the 17 basis directions of θ, including every
indicator pattern of `physBound` (`lemma_s_check.py`: PASS). My S1 check verifies the Lean hypotheses for θ_L itself.

## 3. `fastF.check_F_fast` (requested by the coordinator): PASS

A mechanical diff against `vpc2.check_F` shows that the only change is the choice of κ in `best(box)`: a float
golden-section search (`physqp.qpmin`), then κ = `Fraction(mid).limit_denominator(10^4)` forced into (0, 1). The
piece is then certified by `val, arg = H(κ, box)`, an exact rational QP (`qp_min_polytope` by face enumeration), and
accepted only if val ≥ 0. AM–GM is valid for every κ ∈ (0, 1), so a bad float κ can only cause a false failure.
- The module-level `qp_min_polytope` and `certify_box` wrappers resolve `vpc2.*` at call time.
- The memoised QP (`_qpm`) caches a deterministic exact function. Its keys compare numerically (`Fraction(0) == 0`),
  and no caller mutates the cached argmin list.
- The Bernstein caps (depth 18, 4000 boxes) make `certify_box` return False. They can only cause false failures.
- `check_bands.py` restores the uncapped `certify_box`. `check_small.py` does not (it still imports `ptcert`'s
  capped wrapper). This is harmless for soundness.
- The docstrings of `check_small.py` and `check_bands.py` still name `vpc2.check_F`.

**`band.py` options W_ZERO and AMGM_C (added during the runs): PASS.** They wrap only `PC.solve`, with an extra
bound w = 0 or extra LP rows, and the exchange loop in `lp_loop_b`. I re-read `check_P_b`, the exact checks in
`run_band` (`fastF.check_F_fast`, `check_P_b(C, 1/R1, 1/R2)`, `vpc2.check_O(C, 1/R1, 1/R2)` with
C.rho = 1 − 3/R2) and `check_bands.recheck` after the change. They are unchanged. In any case my verdicts on the
stored certificates do not depend on any of this code.

## 4. Theorem S2 (16 ≤ R ≤ 2999): soundness review

**(i) PASS.** Let R ∈ [R1, R2], δ = 1/R ∈ [δa, δb] = [1/R2, 1/R1], and (a/R, b/R) in the cell. Every hP triple
satisfies:
- α̃ = α/R ≤ 1;
- σ̃ ≤ λ + μ + 1 − 3δ ≤ l2 + m2 + 1 − 3δa (= `Smax`, with `C.rho` = 1 − 3/R2 set before `check_P_b`);
- α > 0 ⇒ σ̃ ≥ μ − 3δ + 2α̃ ≥ μ − 3δb + 2α̃ (`e = 3*d0`, d0 = 1/R1);
- α > 0 ⇒ α ≥ 1 ⇒ α̃ ≥ 1/R ≥ δa;
- α-cut: σ ≥ b − 3 + 2α = (b − α) + 3(α − 1) ≥ b − α;
- the same for β, with λ in place of μ;
- α > 0 forces σ̃ ≥ 1 − 3/16 > 0, so iS = 1 in the α/β pieces;
- σ = 0 ⇒ α = β = 0 gives D = z0, and z0 ≥ 0 on the cell is checked (P0);
- α = β = 0 < σ is (PS).

**(ii) PASS.** Fix (σ, α, β) and the sign pattern. Then D = Bd − Φ is affine in (λ, μ). The point satisfies the
relaxed constraints at every (λ′, μ′) in [l1, λ⁺] × [m1, μ⁺], where
μ⁺ = min(m2, σ̃ + e − 2α̃, σ̃ + α̃) when α > 0, and λ⁺ = min(l2, σ̃ + e − 2β̃, σ̃ + β̃) when β > 0. This rectangle
contains (λ, μ), so D(λ, μ) ≥ D at one of its four corners. Each corner type is one QP in `check_P_b`, and I
checked that its feasible set contains the point:
- μ′ = m1: σ̃ ≥ m1 − e + 2α̃ and σ̃ ≥ m1 − α̃ follow from μ ≥ m1.
- μ′ = m2 when m2 is the minimum: both constraints hold by minimality.
- `var` (μ′ = e + σ̃ − 2α̃): m1 ≤ μ′ because μ′ = μ⁺ ≥ μ; μ′ ≤ m2 by minimality; the α-cut σ̃ + α̃ ≥ μ′ holds
  by minimality.
- `var2` (μ′ = σ̃ + α̃): symmetric.

For each pattern all combinations of the λ-types {l1, l2, var, var2} (β > 0) and the μ-types {m1, m2, var, var2}
(α > 0) are enumerated. I checked the constraint rows of `check_P_b` line by line. Every QP feasible set is bounded,
and `qp_min_polytope` (all active sets of size ≤ n, exact KKT solve) finds the global minimum of a quadratic over a
bounded polytope: a minimiser can be moved, along a null direction of the reduced Hessian, to a face where the KKT
system is nonsingular. `None` therefore means an empty set. Independently, my global QP over (λ, μ, σ, α, β), which
does not use the corner argument, passes for every record (§5.4).

**(iii) PASS.** We have x ≤ a/R ≤ l2, z ≤ b/R = μ, s + x ≤ μ + 1 − 3/R ≤ μ + 1 − 3/R2, and
s + z ≤ λ + 1 − 3/R ≤ l2 + 1 − 3/R2. Lemma F is applied with these μ-dependent coefficients and domain. Its proof
does not use ρ = 1 (see S1 (iv)).

**(iv) PASS.** `check_O(C, 1/R1, 1/R2)` uses the box δ ∈ [1/R2, 1/R1], the true ρ = 1 − 3δ inside the objective,
and N1 = 63/4. This constant is not modified anywhere in the small pipeline; band.py's `N1=15.75` only feeds the LP
samples. Boxes are dropped only when they are provably disjoint from Ω. The N² coefficient is z0(λ, μ) ≥ 0 (P0),
which gives convexity in N.

**(v) FAIL (bug in the checker, latent for the final data).** In `check_bands.covers` the range test is
`xs[-1] < Fr(3, 2)`, where it should be `< 3`, and the breakpoint grid does not include λ = 3. When the active
cells stop at λ_max < 3, the part of Ω with λ > λ_max is never examined.
- Counterexample, run with the authors' function: `check_bands.covers([[1, 3/2, 1, 3]])` and
  `covers([[1, 2, 1, 3]])` both return `(True, None)`, although (5/2, 5/2) ∈ Ω is not covered.
- Fix: add Fr(1) and Fr(3) to xs and ys, as `final_check.py` does, or require xs[-1] ≥ 3.
- For the final data the bug is masked, because the cell [5/2, 3]² is certified with band [16, 2999]. So
  xs[-1] = 3 in every R-interval. My independent coverage confirms the result (§5.5).
- The rest of the logic is right: cuts at R1 and R2 + 1, "active" means the band contains the whole interval,
  failed rechecks are excluded and force FAIL, and covering Ω suffices because (a/R, b/R) ∈ Ω.

**Assembly (SMALL.md §0): PASS.** This is `trio_T63_eff` without the hypothesis 690000 ≤ p:
- *Getting a sorted extremal failure.* An unsolved admissible trio with 63(r+3) ≤ 4p gives, by
  `exists_extremal` and `exists_sorted`, a sorted extremal failure with r″ ≤ r and R″ = r″ + 3.
- *Range of R″.* R″ ≥ 3 (`zero_le_trioR`; r ≤ −1 is therefore impossible). p ≤ 230R″ − 1, otherwise
  `trio_lowDensity_unconditional` solves the failure.
- *Range of p.* 4p ≥ 63R ≥ 63R″.
- *Case split.* R″ ≥ 3000: `Extremal.theoremE` (it needs p ≤ 230R″). 16 ≤ R″ ≤ 2999: S2. 3 ≤ R″ ≤ 15: S1.
  The cases leave no R and no p uncovered.
- *Pair form.* `concl_of_trio_cond` with Q p r := 63(r+3) ≤ 4p.

## 5. Independent computations (all exact)

### 5.1 Lemma S
`lemma_s_check.py`: fourier, phys, physBound (all eight indicator patterns) and objective identities hold
symbolically for all 17 coefficient directions. The objective/R⁴ has R-degree ≤ 4, so it is a polynomial in
δ = 1/R. PASS.

### 5.2 S1: every certificate, every pair, nothing from the authors' reductions
`s1_check.py --fourier all 3 … 15`. For each certificate I build θ_L and check the following.
- **Signs.** z0, zA, zB, zD ≥ 0 and s4 = −1; all 17 keys are present. Every pair in `pts` is in the region, and
  each region pair is covered exactly once.
- **hP by brute force.** Every natural triple of each pair's own hP set (literal Lean conditions; no union, no
  closed form), with `phys ≤ physBound` evaluated in exact integer arithmetic (θ_L scaled by the lcm of
  denominators). The triple counts agree with an independent counting formula.
- **Objective.** `objective(θ_L; a, b, R−3, p) < 0` at every integer p ∈ [max(⌈63R/4⌉, a+2b+r), 230R−1].
- **Fourier.** G_L = fourier(θ_L; s, x, z, −sgn(w)·sxz) ≥ 0 on the true domain of the group's largest pair.
  This covers each pair's own domain, by monotonicity.
  - Method: scaled coordinates obtained by exact substitution, then Bernstein branch and bound over two exact
    charts, s = (μ+ρ−x)τ and s = (λ+ρ−z)τ.
  - The cube [0, 1/2]³ around the origin, where G = 0, is handled by three projective charts with g = G/t².
  - This does not use Lemma F, AM–GM or concavity, and was done for **all** 213 certificates.

| R | certs | pairs | triples (hP) | p values | worst (Φ−bound)/R² | worst objective/R⁴ | Bernstein boxes (F) |
|---|---|---|---|---|---|---|---|
| 3 | 6 | 19 | 1 603 | 12 198 | −5.37e−3 | −63.6 | 906 |
| 4 | 10 | 32 | 5 509 | 27 424 | −2.46e−3 | −11.2 | 3 069 |
| 5 | 14 | 49 | 14 955 | 52 479 | −1.90e−3 | −4.73 | 3 174 |
| 6 | 12 | 69 | 34 016 | 88 665 | −1.66e−3 | −4.15 | 4 383 |
| 7 | 16 | 93 | 69 286 | 139 407 | −2.30e−3 | −5.79 | 6 190 |
| 8 | 15 | 120 | 128 504 | 205 680 | −2.40e−3 | −5.96 | 5 676 |
| 9 | 20 | 151 | 223 474 | 291 128 | −2.36e−3 | −5.87 | 6 133 |
| 10 | 18 | 185 | 366 666 | 396 270 | −2.28e−3 | −5.69 | 5 662 |
| 11 | 22 | 223 | 576 727 | 525 388 | −2.10e−3 | −5.24 | 6 743 |
| 12 | 18 | 264 | 871 855 | 678 744 | −1.49e−3 | −3.71 | 6 555 |
| 13 | 22 | 309 | 1 279 247 | 860 565 | −1.52e−3 | −3.78 | 6 928 |
| 14 | 18 | 357 | 1 823 752 | 1 070 643 | −1.25e−3 | −3.12 | 6 648 |
| 15 | 22 | 409 | 2 542 893 | 1 314 117 | −1.10e−3 | −2.74 | 6 904 |
| **all** | **213** | **2280** | **7 938 487** | **5 662 708** | | | **68 971** |

All PASS, with 0 uncovered pairs. This also fills SMALL.md's TBD rows for R = 9–13: 151/20, 185/18, 223/22,
264/18 and 309/22 (pairs/certificates), all with 0 failures.

### 5.3 S2 integer points (end to end)
For every record (`s2_check.py`, check `pts`):
- **R values.** R ∈ {R1, R2, one random R in the band}.
- **Pairs.** All integer pairs (a, b) of the region with (a/R, b/R) in the cell; if there are more than 40, a random
  sample of 40 that always includes the extreme pairs.
- **Certificate.** θ_L(a, b, R) is built from the band certificate.
- **hP.** For R ≤ 40, brute force over all integer triples. For larger R, the exact minimum of physBound − phys over
  the real relaxation at that (a, b, R): α ∈ {0} ∪ [1, R], σ ∈ [1, a+b+r], and the Lean inequalities. This set
  contains every integer triple.
- **Objective.** At every p for R ≤ 60; at both ends plus z0_L ≥ 0 for larger R.
- **Fourier.** 3-D Bernstein on the pair's own domain at one random pair.

Total: 10 134 pairs and 177 Fourier points, all PASS.

`deep_pts.py --rmax 32` runs the same checks on every record whose band meets [16, 32]: every R ∈ band ∩ [16, 32],
every pair in the cell (at most 40 per R), brute-force hP and every integer p. Final run: 11 289 (record, R, pair)
combinations, 290 344 746 integer triples and 59 927 505 values of p, with **0 violations**.

### 5.4 S2: each record as a proof for all R in its band and all (λ, μ) in its cell
These checks are `phys`, `obj` and `four` in `s2_check.py`.
- **phys.** The exact global minimum of Bd − Φ over the authors' relaxation, in the variables
  (λ, μ, σ[, α][, β]), with no corner argument. Also z0, zA, zB, zD ≥ 0 at the corners. No pattern returned an
  empty polytope. The minimum over all records is 3.93e−4, at the corner cell [1, 1.01]², bands [220, 305] and
  [1562, 2999]. Exactly at σ = 0, z0 can be about 1e−7; this is legitimate, since z0 ≥ 0 is all that is needed.
- **obj.** obj(λ, μ, δ) is built from the literal Lean `objective` with θ_L(R) and R^k ↦ δ^(4−k), giving 144/144
  exact identity checks against direct evaluation. I prove it < 0 by Bernstein on (cell ∩ Ω) × [1/R2, 1/R1] at
  N = 63/4 and N = 230 (exact SAT test for discarding boxes), and check z0 ≥ 0 on the cell.
- **four.** G_μ ≥ 0 on D(l2, μ, 1 − 3/R2) for all μ ∈ [m1, m2]. This is a 4-D Bernstein over the exact charts
  (μ, τ, x, ζ), split where w changes sign and at μ = l2 + ρ, with projective charts at the origin at the μ-endpoints.
  It does not use Lemma F. In total 105 831 boxes; the chart polynomials match direct evaluation 200/200.

**Result: all 278 ok records (185 distinct (certificate, band)) PASS all four checks. They use the 43 Theorem E
certificate boxes with 40 distinct bands; the corner [1, 1.01]² needs 21 bands.**

### 5.5 Coverage
These use only certificates that my checks verified, matched by a hash of (certificate, band).
- `coverage2.py`. On each of the 21 R-intervals with a constant active set, I use the breakpoint grid with λ, μ = 1
  and 3 always included and exact polygon clipping. Every elementary rectangle with area(E ∩ Ω) > 0 lies in an
  active cell. Uncovered: 0. The active cells are closed and Ω = cl(int Ω), so Ω is covered for every
  R ∈ [16, 2999].
- `int_cover_np.py`. An exhaustive integer test: for **every** R ∈ [16, 2999] and every pair
  R ≤ a ≤ b ≤ min(2a, 3R−1), (a/R, b/R) lies in an active cell, using exact ceil/floor. Uncovered pairs: 0.
- Planted-gap test. Dropping the single record [1, 1.01]² × [16, 19] makes both tools report exactly the pairs
  (R, R), R = 16..19.

### 5.6 Planted defects (the checks are not vacuous)
- **S1.** Each of the following produced exact failures: Ps×0.5, w×1.5, Px = 0, Pz = 0, s2x2×1.3 and s4 = −1.05 in
  the Fourier check; x4×0.5 and z0 − 0.1 in the hP check; z0 + 0.05, Pz + 30 and w×0.2 in the objective check.
- **S2.** Each of the following was caught: z0 − 0.02, yc − 0.1 and z0 + 1 (phys and obj); Ps×0.5, w×1.5 and
  s4 = −1.05 (four).
- **QP minima.** 300 000 random feasible points never fell below the exact QP minima.

## 6. Non-blocking remarks
1. Fix `check_bands.covers` as in §4 (v).
2. In SMALL.md, the S1 table rows 9–13, the S2 status and §5 are still TBD. The numbers are in §5.2 above.
3. Margins are exact but thin at the corner: relaxation minimum 3.9e−4 for [1, 1.01]². Some z0 values are about
   1e−7. Rounding was done before the exact checks, so this is not a soundness issue.
4. Tooling warning: in gmpy2 2.3.2, `mpq.limit_denominator` corrupted the heap in my tests and the process aborted
   later ("malloc(): unaligned fastbin chunk detected"). The authors' code uses `fractions.Fraction` and is not
   affected. The referee modules never call it.

## 7. Rerunning
`cd largeprime/scripts/small/referee && bash run_all.sh`. It runs Lemma S, S1 (all R, Fourier on every
certificate), S2 (cached by certificate hash, so only new records are recomputed), the deep test, coverage, and the
exhaustive integer coverage. Logs are written to `logs/`, results to `out/`. All steps run under `nice -n 10`, one
process at a time. Running time on the final data: about 15 minutes (S1 about 40 s; the S2 records about 15 min
the first time and seconds from the cache; deep test about 9 min; coverage about 2 min).

Final run (`logs/run_all_final.out`):
- Lemma S: PASS.
- S1: R = 3, …, 15 all PASS.
- S2: 278 records, ALL OK.
- Deep test: 0 violations.
- Coverage: 278 verified records, 21 R-intervals, 0 uncovered; integer pairs for R ≤ 64: 0 uncovered.
- Exhaustive integer coverage, all 2984 values of R: 0 uncovered.
