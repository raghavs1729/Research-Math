# The sharp 3k−4 conjecture modulo a prime for excess at most three (December 2026)

**Status: computer-assisted.** Conjecture 1.2 of D. J. Grynkiewicz, *The 3k − 4 Theorem modulo a
prime: high density for A + B*, [arXiv:2402.15028v1](https://arxiv.org/abs/2402.15028v1) (2024), with
both corrections, holds for excess r ≤ 3 at every prime p. A Lean 4 proof reduces the statement to
two finite propositions: FPsmall (p ≤ 29) and FP_r (29 < p < 622). Each finite proposition was
checked by two independent programs in different languages, and the two programs agree exactly.
The programs are not verified inside Lean. A separate Lean result needs no computation: r ≤ 3 for
p ≥ 622, r ≤ 4 for p ≥ 776, r ≤ 5 for p ≥ 929.

Later work: [`../2026-12-sharp-3k-4-every-prime/`](../2026-12-sharp-3k-4-every-prime/) proves the
conjecture whenever 4p ≥ 63(r + 3), at every prime, with the whole proof in Lean; for r ≤ 12 it uses
per-size certificates built on this folder's Lean files. Paper: [doi:10.5281/zenodo.25316633](https://doi.org/10.5281/zenodo.25316633).

## What is claimed

Let p be prime, A, B ⊆ ℤ/pℤ nonempty with A + B ≠ ℤ/pℤ, |A| ≥ |B|, C = −((ℤ/pℤ) ∖ (A + B)) and
|A + B| = |A| + |B| + r ≤ min{ |A| + 2|B| − 3 − δ_B , p − r − 3 − δ_C }, where δ_B, δ_C ∈ {0, 1} are
the two correction terms of the conjecture (defined in the paper and in `Statement.lean`). The
conjecture asserts arithmetic progressions P_A, P_B, P_C
with a common difference such that X ⊆ P_X and |P_X| ≤ |X| + r + 1 for X = A, B, C.

**Theorem.** This holds for every prime p whenever r ≤ 3.

The statement is `LowDensity.SmallExcessTarget`, defined in
[`lean/LowDensity/Statement.lean`](lean/LowDensity/Statement.lean) (unchanged from the companion
project). The Lean theorems are in namespace `LowDensity.SmallExcess`:

```lean
-- LowDensity/Statement.lean
def SmallExcessTarget : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → excess A B ≤ 3 → Concl A B
-- SmallExcess/Main.lean
theorem smallExcessTarget_of_FP (hs : FPsmall) (hFP : ∀ r : ℕ, r ≤ 3 → FP r) :
    SmallExcessTarget
-- SmallExcess/LargeR3.lean
theorem smallExcess_ge_622 : ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → excess A B ≤ 3 → 622 ≤ p → Concl A B
-- SmallExcess/LargeR45.lean
theorem excess_le_four_ge : ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → excess A B ≤ 4 → 776 ≤ p → Concl A B
theorem excess_le_five_ge : ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → excess A B ≤ 5 → 929 ≤ p → Concl A B
```

`FPsmall` and `FP r` are defined in [`lean/LowDensity/SmallExcess/FP.lean`](lean/LowDensity/SmallExcess/FP.lean).
`FPsmall`: the conjecture holds for every prime p ≤ 29 and every pair with r ≤ 3. `FP r`: for every
prime p > 29 and every pair (A, B) satisfying the predicate `Q r` (eleven conditions, including
p < T(r, |A|, |B|) ≤ 622), the trio (A, B, C) is solved. The last three theorems have no
computational input. `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound` for all
four. There is no `sorry` and no `native_decide`; the numeric certificates (1031 rational boxes in
48 rows for r ≤ 3) are evaluated by the Lean kernel (`decide +kernel`) in about 18 seconds.

## What is new compared with the earlier project

The companion project ([`../2026-12-sharp-3k-4-low-density/`](../2026-12-sharp-3k-4-low-density/),
[doi:10.5281/zenodo.25270429](https://doi.org/10.5281/zenodo.25270429)) proves the conjecture for
all r when p ≥ 230 (r + 3). Its Lean files are reused here unchanged. New in this folder:

- The conjecture for r ≤ 3 at every prime, including primes below 230 (r + 3). For r = 3, 4, 5 the
  unconditional Lean range improves from p ≥ 1380, 1610, 1840 (that is 230 (r + 3)) to p ≥ 622,
  776, 929 respectively.
- A Lean proof of Theorem 6 of Serra and Zémor (Integers 0 (2000), A10): if S ⊆ ℤ/pℤ has
  2 ≤ |S| < p − C(m + 4, 2) and |S + T| ≤ min{p − 2, |S| + |T| + m} for some T with |T| ≥ 2, then S
  is a union of at most m + 2 arithmetic progressions with a common difference. The published proof
  contains a few slips, which are repaired (see the paper).
- Size-dependent bounds T(r, a, b) on p, certified in the Lean kernel, and the two finite
  propositions that remain below them, each checked by two independent programs.

Earlier results for small excess, as stated in the paper: r = −1 is Vosper's theorem. For r = 0,
Hamidoune and Rødseth proved the conjecture under the additional assumption
7 ≤ |A| + |B| = |A + B| ≤ p − 4, and Grynkiewicz states that it holds without restriction (deriving
it from Theorem 4.1 of his Mathematika 55 (2009) paper). For r = 1, Hamidoune, Serra and Zémor
proved it under the additional assumptions p ≥ 53, |A + B| ≤ p − 5, min{|A|, |B|} ≥ 4 and
max{|A|, |B|} ≥ 5. We know of no earlier proof of the conjecture, for any fixed r ≥ 1, at every
prime. The result is new for r = 1, 2, 3 (for r = 1 it removes the additional assumptions), and for
r = 0 it is a second, computer-assisted proof whose reduction is machine-checked. The literature
search (arXiv listings, the citation lists of the two papers above, general web search) was carried
out up to 16 December 2026 and was not exhaustive; we would be grateful to learn of omissions.

For r ≥ 4 nothing is claimed beyond the ranges above (r = 4 for p ≥ 776, r = 5 for p ≥ 929, all r
for p ≥ 230 (r + 3)) and the program check of r = 4, 5 at p ≤ 29 reported in the paper.

## Verify it yourself

### (a) Lean

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean
lake exe cache get && lake build LowDensity.SmallExcess.Main LowDensity.SmallExcess.LargeR3 LowDensity.SmallExcess.LargeR45 && lake env lean scripts/CheckSmallExcess.lean
```

The check file prints the target statement, the two finite propositions, the four theorems and the
axioms each theorem depends on; expect `[propext, Classical.choice, Quot.sound]` for each. The folder
`lean/` is the published low-density project plus the 21 new files in `lean/LowDensity/SmallExcess/`
and the check file `scripts/CheckSmallExcess.lean` (the new modules are not imported
by the root file `LowDensity.lean`, hence the explicit targets; `LargeR45` imports `LargeR3`).
Toolchain `leanprover/lean4:v4.37.0-rc2`, mathlib pinned in `lake-manifest.json`.

Practical notes: `lake` repeats a harmless warning ("imports `Mathlib` … designed for use with the
module system") a very large number of times, which can produce gigabytes of output; append
`2>&1 | grep -v "designed for use with the module system"` to the build command. The `lake` process
stores these repeated warnings in its build records and needs up to about 10 GB of memory for these
targets (do not run two builds at once on a 16 GB machine); checking one file with `lake env lean`
needs about 4.5 GB. If `lake` is killed for lack of memory in its last steps, run it again (finished
modules are kept); if it is still killed, compile the three top files directly, which runs the same
kernel check without the build records:

```bash
lake env lean LowDensity/SmallExcess/Main.lean
lake env lean LowDensity/SmallExcess/LargeR3.lean
lake env lean LowDensity/SmallExcess/LargeR45.lean
```

Each must exit with status 0 and print `[propext, Classical.choice, Quot.sound]` for its theorems.

### (b) The programs

| Check | Program | Build and run | Expected result |
|---|---|---|---|
| FPsmall | `bf/bf.c` (C) | `gcc -O2 -o bf bf/bf.c`, then `./bf P` for each prime P ≤ 29 (for P = 29 use `-part k 3`, k = 0, 1, 2, and add the counts) | `failures=0` for every prime; counts in `bf/results/` (p = 23: about 3 s) |
| FPsmall | `bf2/` (Go) | `cd bf2 && go build -o bin/fast ./fast && go build -o bin/naive ./naive`, then `./bin/fast` | no failure; about 13 s; the 50 counts N(p, r), p ≤ 29, r = −1..3, equal those of `bf/bf.c`; see `bf2/README.md` |
| FP_r | `search/fp.c` (C) | `gcc -O2 -march=native -o search/fp_prod search/fp.c`, then `cd search && python3 run_fp.py NWORKERS`; one job: `./fp_prod r p thr_lean.txt a` | 708 jobs, 0 unsolved; `python3 summarize_fp.py` gives `results/fp/SUMMARY.txt`; about 17 hours in total |
| FP_r | `rsearch/` (Rust) | `cd rsearch && cargo build --release`, then `./target/release/rsearch full --threads 2 --out results` (resumable) | 708 jobs, 0 unsolved; 8.6 CPU hours for r = 3, under 6 minutes for r ≤ 2 |
| comparison | `search/compare_rs_fp.py`, `search/canon.py` | `python3 search/compare_rs_fp.py` | same 708 jobs, 0 unsolved, matching counts; see `search/results/compare/README.md` |

Recorded results: `search/results/fp/SUMMARY.txt` reads "jobs planned 708, finished 708, missing 0";
pairs satisfying Q: 0, 816, 1560, 26208 for r = 0, 1, 2, 3 (28,584 in all), `unsolved=0` in every
row. The Rust program found 136,416 normalised pairs, each re-checked by a slow literal checker with
no disagreement. Pairs satisfying Q occur only at |A| = r + 3 and their number does not depend on
p: 16, 20, 252 for r = 1, 2, 3 in the first program, which are 2, 4, 38 classes in the second.
Further details are in [`AUDIT.md`](AUDIT.md) and [`search/VALIDATION.md`](search/VALIDATION.md).

Comments in the programs and recorded logs refer to the original working layout, in which the
folder `lean/` was called `lowdensity/` and this folder `smallexcess/`. The only source changes made
for this copy are that path in `rsearch/src/driver.rs` (used by `rsearch selftest`) and in
`search/fourier_cert/emit.py` and `search/fourier_cert45/emit.py`.

## Folder → contents

| Folder | Contents |
|---|---|
| `lean/` | Lean 4 project: the published low-density project plus `LowDensity/SmallExcess/` (21 new files); `scripts/CheckSmallExcess.lean` prints the statements and their axioms |
| `search/` | `fp.c`, the fast search for FP_r (C); `naive_q.c`, a naive checker of Q; Python drivers, comparison and certificate scripts; `results/` |
| `rsearch/` | The second search for FP_r (Rust), its results and class lists |
| `bf/` | `bf.c`, brute force for FPsmall (C), results for p ≤ 29 |
| `bf2/` | Second brute force for FPsmall (Go), naive checker, validation scripts and results |
| `paper/` | `main.tex`, `main.pdf`: the paper |
| `AUDIT.md` | Checks performed and what was not checked |

## What is trusted

The Lean kernel checks the reduction `smallExcessTarget_of_FP`, the Serra–Zémor theorem, the local
lemmas on extremal counterexamples, the Fourier-analytic bounds with their certificates and the
three theorems for large p, together with everything used from the companion project (including the
integer 3k − 4 theorem and Kneser's theorem). The statement of the conjecture is the one in
`Statement.lean`, whose comparison with the paper is recorded in the companion project.

What rests on the programs: `FPsmall` and `FP r` for r = 0, 1, 2, 3. They are stated in Lean in
`FP.lean` but not proved there, because they quantify over all subsets of ℤ/pℤ for primes up to
622, beyond what the kernel can enumerate. Each is checked by two programs written independently
from the Lean definitions, in different languages. A bug common to both programs of a pair, or a
mismatch between a program and the Lean definition, would not be detected by Lean. No human expert
has refereed this work.

## The paper, authorship, licence

The paper is [`paper/main.pdf`](paper/main.pdf) (source [`paper/main.tex`](paper/main.tex)): the proof of the
reduction, the computations and their validation, and a table relating each statement to its Lean
declaration. It is deposited on Zenodo, [doi:10.5281/zenodo.25300490](https://doi.org/10.5281/zenodo.25300490)
(16 December 2026), together with a copy of this folder; the deposit links commit
`35448e68b45e72f0fdbc73de553d8bf74648d2c3`, which adds the compiled paper to commit
`9a1b59167d3565aefd8084fd7f2c830f528b2a89` cited in the paper.

This work was carried out with heavy use of AI systems; Raghav Sharma is the sole author.

Code is MIT-licensed unless a file says otherwise; `lean/LowDensity/Int/Kneser.lean` is Apache 2.0
(see [`lean/THIRD-PARTY.md`](lean/THIRD-PARTY.md)). Text (README, AUDIT, paper) is CC BY 4.0.
