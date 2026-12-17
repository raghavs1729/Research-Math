# Independent exact checker for `results/pass2.jsonl`

This folder holds a self-contained Go program (standard library only, all decisions in exact
`math/big` arithmetic). It checks every certificate in `../results/pass2.jsonl` against the
hypotheses of `Extremal.adaptive_bound`.

It was written blind to the program that produced the certificates. The only inputs read were:

* the Lean file, read with
  `lean/LowDensity/LargePrime/Adaptive.lean` on the large-prime branch (read with `git show`);
* the certificate file itself. Only the keys `r, a, b, ok, theta` are used.

Nothing under `../lp/` or `../exact/` was read.

## Commands

```sh
cd smallexcess-ep63/indep
go run . ../results/pass2.jsonl            # the check: one line per size, then a summary per r
go run . -v ../results/pass2.jsonl         # also prints the (F) search statistics per size
go run . -neg 10 ../results/pass2.jsonl    # negative controls on 10 certificates spread over the file
go test .                                  # unit tests, cross-checks and negative controls
```

The exit status is 0 only if every `ok=true` line passes and no line is unparseable. Flags:

| Flag | Default | Meaning |
|---|---|---|
| `-workers` | 4 | Number of parallel workers. |
| `-maxboxes` | 400000 | Box budget per (F) piece. |
| `-maxdepth` | 90 | Maximum number of bisections. |

If a budget is exhausted, the result is reported as **FAIL ("undecided")**, never as a pass.

## What is checked

The data per line is `r, a, b` and a scaled vector θ′ of 17 exact fractions. With `R = r + 3`, the
certificate is θᵢ = SCLᵢ·θ′ᵢ, where SCL = (R, R, R, R², R², R², R², R², R², R², 1, 1, 1, 1, 1, 1, R)
in the field order `ya yb yc z0 zA zB zD Ps Px Pz s4 s2x2 s2z2 x4 z4 x2z2 w`. That is the order of
`structure AdaptiveCert`.

`cert.go` transcribes `fourier`, `phys`, `physBound` and `objective` term by term, with the Lean text
quoted next to each function. They are instantiated with `A.card = a`, `B.card = b`,
`trioR A B C = r` and `(A + B).card = a + b + r`. Only lines with `ok = true` are checked.

* **(Z)** checks `0 ≤ z0`, `0 ≤ zA`, `0 ≤ zB` and `0 ≤ zD` (the hypotheses `hz0 hzA hzB hzD`).
* **(O)** checks `objective(θ; a, b, r, p) < 0` at `p = 63R/4` and at `p = 230R`, exactly.
  * Remark, not needed by the check: `objective` is `z0·p² + (linear in p)`. Given (Z) it is
    convex in p, so (O) at the two endpoints gives `objective < 0` on all of `[63R/4, 230R]`.
* **(P)** checks `hP` exactly as stated in Lean:

  `∀ σ α β : ℕ, α ≤ r+3 → β ≤ r+3 → σ ≤ a+b+r → (0<α → b−3+2α ≤ σ) → (0<β → a−3+2β ≤ σ) →
  (σ = 0 → α = 0 ∧ β = 0) → phys σ α β ≤ physBound σ α β [σ>0] [α>0] [β>0]`.

  * The premises confine the quantifier to σ ∈ [0, a+b+r] and α, β ∈ [0, r+3], and every point
    of that box that satisfies all premises is evaluated.
  * Between 348 and 3216 points are checked per size in the run below.
  * A test re-derives the count by brute force over a larger box.
* **(F)** checks `hF`: for all real s, x, z, w with `0 ≤ s, x, z`, `x ≤ a`, `z ≤ b`, `|w| ≤ sxz`
  and `(s + x ≤ b + r ∨ s + z ≤ a + r)`, we have `fourier(s, x, z, w) ≥ 0`. This is a continuum
  statement; the method is below.

## How (F) is made rigorous

### 1. Elimination of w (exact)

`fourier` is affine in w with slope θ.w, and `sxz ≥ 0`. For every admissible w, therefore,
`fourier(s,x,z,w) ≥ G(s,x,z) := fourier(s,x,z,0) − |θ.w|·s·x·z`. Equality holds at the admissible
`w = −sign(θ.w)·sxz`, so hF is equivalent to `G ≥ 0` on

    D = D_B ∪ D_A,
    D_B = {0≤x≤a, 0≤z≤b, s≥0, s+x ≤ b+r} ⊆ [0,b+r]×[0,a]×[0,b],
    D_A = {0≤x≤a, 0≤z≤b, s≥0, s+z ≤ a+r} ⊆ [0,a+r]×[0,a]×[0,b].

G is a polynomial of degree ≤ 4 in each variable. A test checks that its monomial list equals the
transcribed `fourier` at the worst w at random rational points.

### 2. Branch and bound over dyadic boxes

Each piece is handled separately, starting from its root box. Bisection keeps every box endpoint
of the form `L/2^e` with integer L. A box is handled in one of three ways:

* **Discarded** if `l_s + l_x > b + r` (respectively `l_s + l_z > a + r`), tested exactly. Such a
  box contains no point of the piece.
* **Accepted** if one of the four exact certificates below holds.
* **Bisected** otherwise.

The leaves therefore cover the root box, and every point of the piece lies in an accepted box.
Bisection is along one of the axes whose width is at least a quarter of the widest. Among those,
the axis is chosen by a floating-point score, which only steers the search.

The acceptance certificates are:

* **(G)** All tensor Bernstein coefficients of G of degree (4,4,4) on the box are ≥ 0. Bernstein
  basis functions are ≥ 0 and sum to 1 on the box, so `min_coeff ≤ G` on the box (range
  enclosure).
* **(S)** This handles a box that crosses the slanted face `s + v = c` (`v = x, c = b+r` on D_B;
  `v = z, c = a+r` on D_A).
  * Put `u = c − s − v` and `G̃(u,x,z) = G(c − v − u, x, z)`. G̃ is expanded exactly; its degree
    is still ≤ 4 per variable, because every monomial of G has degree ≤ 4 in (s, v).
  * For points of `box ∩ {s+v ≤ c}`, u lies in `[0, c − l_s − l_v]`. So the box
    `[0, c−l_s−l_v] × [l_x,h_x] × [l_z,h_z]` in (u,x,z) maps onto a parallelogram containing that
    part of the box. Every image point satisfies `s + v ≤ c`.
  * The box is accepted if all Bernstein coefficients of G̃ on it are ≥ 0.
  * Without (S), boxes straddling the face are tested on their full extent. That extent includes
    points outside D, where G is negative near the faces on which the certificate is almost
    tight. A first version without (S) needed thousands of boxes and depth about 30 per size.
    With (S) it needs a mean of 53 boxes and depth ≤ 22.
* **(H)** All Bernstein coefficients of the AM-GM minorant `H_ε` (§3) are ≥ 0. They are taken in
  the squared variables `(S,X,Z) = (s²,x²,z²)` with degree (2,2,2), on the squared box
  `[l_s², h_s²] × [l_x², h_x²] × [l_z², h_z²]`. That is the exact image of the box, since squaring
  is monotone on [0, ∞).
* **(L)** The origin lemma (§3) holds for the box `[0,h_s]×[0,h_x]×[0,h_z]`, which contains the
  box.

**Exactness.** The Bernstein coefficients are computed in exact integers.

* Write each polynomial coefficient as `C_m / D`, with `D > 0` a common denominator.
* On an axis `[L/2^e, H/2^e]` of degree n, the univariate coefficient of `t^i` is its blossom.
  That gives

      β_i[I] = Ñ_i[I] / (M_n·2^{n e}),
      Ñ_i[I] = (M_n / C(n,i)) · Σ_k C(I,k) C(n−I,i−k) H^k L^{i−k} · 2^{(n−i)e},
      M_n = lcm_i C(n,i).

* Each Bernstein coefficient is then
  `Σ_m C_m Ñ^s Ñ^x Ñ^z / (D·M_n³·2^{n(e_s+e_x+e_z)})`. Its denominator is positive, so its sign is
  the sign of an exact integer.
* A test reconstructs random polynomials from their Bernstein forms exactly. It also checks the
  integer sign test against a direct rational computation.
* Floating point is used only to steer the search: it orders the bisection and skips exact work
  on boxes that are clearly failing. It never accepts a box.

### 3. The origin: AM-GM minorant and origin lemma

G vanishes at s = x = z = 0. In every certificate so far `Px = Pz = 0`, so near the origin G
behaves like

    Ps s² − |w| s x z + x4 x⁴ + z4 z⁴ + x2z2 x² z² + …

Subdivision alone cannot handle this.

* On any box `[0,h]×[0,h]×[0,h]` with `w ≠ 0`, the degree-4 Bernstein coefficient of G with index
  (1,1,1) is exactly `−|w|·h³/64 < 0`; every other monomial contributes 0 at that index. So no
  depth of subdivision can accept the box at the origin.
* Along the coordinate planes, the cubic term and the quartic terms compete at every scale.

The argument near the origin is therefore analytic, with every hypothesis checked exactly.

**AM-GM.** Assume `θ.Ps > 0`, choose a rational `0 ≤ ε < 1` and set `K = w² / (4(1−ε)Ps)`, which
is rational. Then `(1−ε)Ps·K = w²/4`, so for s, x, z ≥ 0

    (1−ε)Ps s² + K x²z² − |w| s x z = (√((1−ε)Ps)·s − √K·xz)² ≥ 0.

Hence G ≥ H_ε on the nonnegative orthant, where

    H_ε = εPs s² + Px x² + Pz z² + s4 s⁴ + s2x2 s²x² + s2z2 s²z² + x4 x⁴ + z4 z⁴ + c′ x²z²,
    c′ = x2z2 − K.

If θ.w = 0, take ε = 1 and K = 0, so that H = G.

**Origin lemma.** Write `S = s², X = x², Z = z²` and split H_ε into three parts:

    H_ε = S·(εPs + s4 S + s2x2 X + s2z2 Z)  +  (Px X + Pz Z)  +  (x4 X² + z4 Z² + c′ X Z).

Assume all of the following:

* (i) `Px ≥ 0` and `Pz ≥ 0`;
* (ii) `x4 ≥ 0`, `z4 ≥ 0`, and either `c′ ≥ 0` or `c′² ≤ 4·x4·z4`;
* (iii) `εPs + min(s4,0)h_s² + min(s2x2,0)h_x² + min(s2z2,0)h_z² ≥ 0`.

Then `G ≥ 0` on `[0,h_s]×[0,h_x]×[0,h_z]`.

*Proof.* Take a point of the box.

* First part: there `s4·S ≥ min(s4,0)·h_s²`, and likewise for the other two terms. So the first
  bracket is at least the quantity in (iii), which is ≥ 0. Its factor S is ≥ 0.
* Second part: ≥ 0 by (i).
* Third part, case `c′ ≥ 0`: every term is ≥ 0.
* Third part, case `c′ < 0`: AM-GM gives `x4 X² + z4 Z² ≥ 2√(x4 z4)·XZ`. Also
  `2√(x4 z4) ≥ |c′|` because `c′² ≤ 4 x4 z4`, so `x4 X² + z4 Z² + c′XZ ≥ 0`.

Hence `H_ε ≥ 0`, so `G ≥ H_ε ≥ 0`. ∎

(i), (ii) and the per-box inequality (iii) are rational inequalities checked exactly. Each box is
tested with `h` set to its upper corner, so (L) can accept a box anywhere inside such a corner
region.

**Choice of ε.** Any admissible ε is sound; the choice only affects efficiency.

* If `x2z2 > w²/(4Ps)`: take the 20-bit dyadic floors of `ε_max` and `ε_max/2`, where
  `ε_max = 1 − w²/(4Ps·x2z2)`. Rounding down keeps `c′ ≥ 0`.
* Otherwise, when x4, z4 > 0: take two dyadic ε below `1 − w²/(4Ps(x2z2 + 2√(x4 z4)))`. Here the
  copositivity condition `c′² ≤ 4 x4 z4` is re-verified exactly.

In the run below, 17 sizes have `x2z2 ≤ w²/(4Ps)` and therefore use the copositive branch
(`c′ < 0`), and 53 have `w = 0`.

The lemma alone covers a neighbourhood of the origin with radius of order
`√(εPs / (|s4| + |s2x2| + |s2z2|))`, a few units. (H) handles boxes that touch the coordinate
planes near the origin, where the cubic term and the quartics compete at every scale.

### 4. Counterexamples and failure reporting

Before the branch and bound, `CheckF` runs a floating-point search: a 25³ grid on each piece,
followed by a pattern search that stays inside the piece. Each final point is converted to an exact
rational, projected exactly into the piece, and evaluated exactly with the transcribed `fourier`
at the admissible worst w.

* If the value is < 0, F fails with that explicit counterexample.
* Failing boxes in the branch and bound are probed in the same way, at their corners, centre, and
  points on the curve `s = |w|xz/(2Ps)`.
* If the box or depth budget runs out, F is reported as FAIL ("undecided").

The search can only make F fail; it never makes F pass.

## Tests and negative controls

`go test .` runs five tests:

* **Bernstein:** Bernstein forms reproduce random polynomials exactly, and the integer sign test
  agrees with rational coefficients.
* **Transcription:** the G monomial list equals the transcribed `fourier` at the worst w, any
  admissible w gives a value ≥ G, and `H_ε ≤ G` at random rational points.
* **Shear:** the sheared expansion satisfies `G̃(u,x,z) = G(c−v−u, x, z)`.
* **Cross-check:** on about 60 certificates spread over the file, branch and bound alone (no
  pre-pass) certifies F, and an independent float search finds no point of D, away from the
  origin, with G < 0.
* **P enumeration:** the P point count matches a brute-force count.

The test suite also runs the negative controls on 3 certificates. `go run . -neg N` runs them on N
certificates spread over the file. There are two kinds of control:

* **Guaranteed** controls make the hypothesis false for any data of the observed shape, with a
  one-line argument in `negctl.go`. Each must be detected, or the exit status is 1.
* **Probe** controls are the requested perturbations. They break the hypothesis for a typical
  certificate, but not necessarily for every one.

| Control | Kind | Expected failure | Why it fails |
|---|---|---|---|
| Ps lowered by 10% | probe | F | |
| w scaled by 1.2 | probe | F | |
| ya raised by 0.1·R | probe | O | |
| yc lowered by 0.1·R | probe | P | |
| z0 set to −1/1000 | guaranteed | Z | It also fails P at (0,0,0). |
| Px set to −1/1000 | guaranteed | F | `G(0,x,0) = Px x² + x4 x⁴ < 0` for small x. |
| x2z2 := −(x4+z4+Px+Pz) − 1/10 | guaranteed | F | `G(0,1,1) = −1/10`. |
| \|w\| := Ps + x4 + z4 + x2z2 + 1 (past the AM-GM threshold) | guaranteed | F | Near the origin. This exercises the origin argument. |

**Results of `go run . -neg 10 ../results/pass2.jsonl`** (10 certificates, r = 4..8):

* All 10 unmodified certificates pass.
* **79 of 80 controls** make their expected check fail. Every F failure comes with an explicit
  exact counterexample, for example `fourier(s=12, x=0, z=0, w=0) = −2010.1 < 0` for "Ps −10%" at
  (r,a,b) = (4,7,8). Every guaranteed control is detected.
* The one exception is the probe "w ×1.2" at (7,13,24). That certificate has
  |w| = 285/16777216·R ≈ 1.7·10⁻⁴, so the perturbation is immaterial. The checker certifies F for
  it, and the independent float search finds min G ≈ 0.0207 > 0 away from the origin.

The test-suite run (3 certificates) detects all of its controls. An earlier probe run found a
similar case at (5,14,23) (|w| ≈ 0.011, x2z2 ≈ 0.008). There "w ×1.2" and "x2z2 = 0" both leave hF
true; the copositivity margin is large. This is why "x2z2 = 0" was replaced by the guaranteed
version above.

## Results on the lines present when last run

The file had 713 lines at the time of the last run; it is still being written and will have 772. Of
these, 711 have `ok=true` and are checked. 2 have `ok=false` and are not checked: (r,a,b) =
(7,21,29) and (7,27,29). 0 lines were unparseable. The run took 24 s wall.

| r | Checked | Z | O | P | F | All pass | Failures |
|---|---|---|---|---|---|---|---|
| 4 | 93 | 93 | 93 | 93 | 93 | 93 | 0 |
| 5 | 120 | 120 | 120 | 120 | 120 | 120 | 0 |
| 6 | 151 | 151 | 151 | 151 | 151 | 151 | 0 |
| 7 | 183 | 183 | 183 | 183 | 183 | 183 | 0 |
| 8 | 164 | 164 | 164 | 164 | 164 | 164 | 0 |
| **total** | **711** | | | | | **711** | **0** |

No size fails any item. The statistics below come from the preceding `-v` run, which had 688 lines
(686 checked, all passing).

**(F) statistics, summed over all 686 sizes.**

| Quantity | Value |
|---|---|
| Boxes | 36,428 |
| Boxes discarded | 1,530 |
| Leaves accepted by (G) Bernstein of G | 3,165 |
| Leaves accepted by (S) sheared Bernstein | 10,882 |
| Leaves accepted by (H) AM-GM Bernstein | 434 |
| Leaves accepted by (L) origin lemma | 2,889 |
| Maximum bisection depth | 22 |
| Boxes per size | mean 53, max 354 |

**(P) margin.** min(physBound − phys) over the enumerated points is positive for every size:
0.01·R² for 654 sizes, 0.003·R² for 28 and 0.001·R² for 4.

## Runtime

Measured with 4 workers on a 4-core machine that was also running the certificate generator:

| Stage | Mean per size | Max per size |
|---|---|---|
| Total | 0.15 s | 0.42 s |
| (P) | 0.09 s | 0.28 s |
| (F) | 0.05 s | 0.25 s |

The 686-line run took 25 s wall, and the 711-line run 24 s. The full 772-line file should take
about 30 s.
`go test .` takes about 4 s, and `-neg 10` about 4.5 s.

## Re-running on the full file

```sh
cd smallexcess-ep63/indep && go run . ../results/pass2.jsonl
```

Use `-v` for per-size (F) statistics, and `go run . -neg 10 ../results/pass2.jsonl` and
`go test .` for the controls.

## Files

* `cert.go`: `AdaptiveCert` fields, the Lean definitions (`fourier`, `phys`, `physBound`,
  `objective`), parsing and scaling.
* `checks.go`: (Z), (O), (P).
* `bern.go`: exact integer and float tensor Bernstein expansion.
* `fcheck.go`: (F). The w-reduction, pieces, branch and bound, the (G/S/H/L) certificates, the
  AM-GM minorant and origin lemma, and the counterexample search.
* `negctl.go`: negative controls (`-neg`).
* `main.go`: driver, per-size output, per-r summary.
* `indep_test.go`: tests.
