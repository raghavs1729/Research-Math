# Build and verification record

**Complete.** The release build and the scan of the whole project are recorded under
[Completed release build](#completed-release-build). The sections before it record
two earlier runs on another machine, which were interrupted before they finished.
The text logs in [logs](logs) preserve the order of completed modules. All elapsed times below are wall times, including contention. Durations
are rounded from start and stop records or estimated from output timestamps.
No duration is inferred for a command that left no timing evidence.

## Machine and reconstruction

Linux 6.18.64 x86_64 VM, EPYC 9V74 (host model reported as 80-Core Processor),
five visible CPUs, four CPU equivalents allowed, 32 GiB memory, approximately
63 GB disk. Tools include Bash, Git, curl, tar, zstd, Python 3, flock, sha256sum
and, separately, a TeX distribution with BibTeX and latexmk 4.86.

The directories below describe the original layout. In a new environment use
two independent clones with no project build output. Run this setup from the
saved release checkout using a fresh destination for each clone. Save the
current commit before changing directories. Skip cloning if these paths exist.
Use the ordinary Git environment for cloning and pushing.

```bash
repo=$(git remote get-url origin)
release_rev=$(git rev-parse HEAD)
pkg=campaigns/dense-core/wall/lean-final
R=/workspace/release/$pkg
B=/workspace/initial/$pkg
git clone --no-checkout "$repo" /workspace/release
git -C /workspace/release checkout --detach "$release_rev"
git clone --no-checkout /workspace/release /workspace/initial
git -C /workspace/initial checkout --detach b184c53f8845cd4520ed34a14b8250c7099c9152
```

For the compiler, `host` is the HTTPS origin of the public source host used
by the pinned Mathlib URL. Installation used the official Linux archive.
The download took about 28 s, extraction and linking about 26 s. The compiler
reported Lean 4.37.0-rc2, release `97c12b4b3a30da846df0acb6ea9bedffa21428ea`.

```bash
host=$(python3 -c 'import json,sys,urllib.parse as u; print("https://"+u.urlsplit(next(p["url"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"]=="mathlib")).netloc)' "$R/lake-manifest.json")
cd /workspace
curl -fLsS --retry 3 -o lean.tar.zst "$host/leanprover/lean4/releases/download/v4.37.0-rc2/lean-4.37.0-rc2-linux.tar.zst" &&
tar --zstd -xf lean.tar.zst &&
ln -s lean-4.37.0-rc2-linux lean &&
lean/bin/lean --version
```

Use the following environment in a build shell. The two clones shared only
the dependency directory. The original clone started with no `.lake/build`.
The manifest pins Mathlib to `efb448445f31fa215b43ce9f0d58418a72679e45`.

```bash
mkdir -p /workspace/leanhome
export PATH=/workspace/lean/bin:$PATH HOME=/workspace/leanhome LEAN_NUM_THREADS=4
cd "$R"
lake exe cache get > /workspace/cache.log 2>&1
```

Lake fetched the pinned Git sources successfully. The binary cache at
`cache.mathlib.org` returned `CONNECT tunnel failed, response 403`.
Stopped the download after about 1 min 44 s. The last progress line shows
0 files downloaded and 1,544 failed attempts. No downloaded Mathlib binaries
were used. The following commands built Mathlib from source.

```bash
cd "$R"
lake build Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic Mathlib.Topology.Connected.Clopen Mathlib.Algebra.Group.Pointwise.Set.Basic Mathlib.Algebra.Group.Pointwise.Finset.Basic Mathlib.Data.ZMod.Basic Mathlib.Data.Fintype.Pi Mathlib.Tactic.NormNum.Prime > /workspace/deps.log 2>&1 &&
lake build Mathlib > /workspace/mathlib.log 2>&1
# Separate invocation during the first dependency build
lake build Mathlib.Algebra.Field.ZMod Mathlib.Data.Nat.Prime.Infinite Mathlib.Topology.Maps.Proper.Basic > /workspace/extra.log 2>&1
```

| Log | Elapsed | Observed result |
| --- | ---: | --- |
| [deps](logs/deps.txt) | 42 min 26 s | Completed 5,524 jobs |
| [extra](logs/extra.txt) | about 8 s, overlapping | Completed 2,598 jobs |
| [mathlib](logs/mathlib.txt) | 1 h 19 min 06 s | Machine interruption at 15,235/18,429, no compiler error recorded |
| [mathlib2](logs/mathlib2.txt) | 1 h 37 min 25 s | Resumed after about 4 min 44 s, completed 18,429 jobs |

Time from the start of source compilation to completed Mathlib was about
3 h 43 min 41 s, including the interruption. Counts include dependencies
and reused jobs. No project modules had started before Mathlib completed.
The recovery command reused dependency outputs. The `first.sh` script and
`final.sh` script are preserved in [checks](checks). They refer to the paths
above and require an empty project build directory. They overwrite the
corresponding working logs. The archived logs are separate.

```bash
mkdir -p "$B/.lake"
ln -s "$R/.lake/packages" "$B/.lake/packages"
cd "$R"
cp checks/first.sh checks/final.sh /workspace/
lake build Mathlib > /workspace/mathlib2.log 2>&1 && bash /workspace/first.sh
```

## Original clean run

In `$B` at `b184c53f8845cd4520ed34a14b8250c7099c9152` the following
commands in [first.sh](checks/first.sh) checked the original 2,738-file
manifest, verified the empty output tree and began the build.

```bash
cd "$B"
export LEAN_NUM_THREADS=2
sha256sum -c --quiet SHA256SUMS
test ! -e .lake/build
python3 build.py -j 3 P.LargePrimesFinal > /workspace/first.log 2>&1
```

[Original log](logs/first.txt) shows 2,734 to compile. Stopped intentionally
after 6 h 07 min 22 s. **440 passed, 0 failed, 0 skipped, 2,294 unfinished**.
Last completed `P.Bridge.Finite2.Data.D55_5`. The three unfinished compiler
jobs were `P/Bridge/Finite2/Data/D55_3.lean`, `D55_7.lean` and `D55_8.lean`.
One completed file, `D55_2.lean`, took 10,019 s. No error file or failure
diagnostic. The final query block below was never reached.

```bash
cat >/workspace/basecheck.lean <<'EOF'
import P.LargePrimesFinal
#print axioms CirclePlan.Assemble.circle_final
#print axioms CirclePlan.Assemble.quarter_final
#print axioms BridgePlan.Assemble.theoremC_final
#print axioms BridgePlan.Assemble.largePrimeTheorem_final
EOF
lake env lean /workspace/basecheck.lean > /workspace/basecheck.log 2>&1
```

## Release clean run

The release proof sources at `8d5b7431` have 2,733 reachable modules for
`P.LargePrimesFinal` and three further modules for `P.Main`. The build
started with an empty project output tree. To share the CPU budget during
the overlap, a lock serialized release compiler invocations while the
original build was still running. It passed the compiler arguments unchanged.

```bash
cd "$R"
mkdir -p /workspace/throttle
cat > /workspace/throttle/lean <<'EOF'
#!/bin/sh
set -eu
if [ ! -e /workspace/basecheck.log ]; then
  exec 9>/workspace/throttle/slot
  flock 9
fi
exec "$REAL_LEAN" "$@"
EOF
chmod +x /workspace/throttle/lean
bash /workspace/final.sh
```

[final.sh](checks/final.sh) ran the following checks and command.

```bash
cd "$R"
test ! -e .lake/build
sha256sum -c --quiet SHA256SUMS
export LEAN_NUM_THREADS=2
lake env bash -c 'export REAL_LEAN=$(command -v lean); PATH=/workspace/throttle:$PATH python3 build.py -j 3 P.Main' > /workspace/final.log 2>&1
```

[Release log](logs/final.txt) shows 2,736 to compile. Stopped intentionally
after 14 min 09 s. **62 passed, 0 failed, 0 skipped, 2,674 unfinished**.
Last completed `P.Bridge.Finite.E3MixClass`. The running or queued jobs were
`P/Bridge/Finite/LPQ2.lean`, `LQL2.lean` and `E3MixQuot.lean`. No error
file or failure diagnostic. `lake env lean Check.lean > /workspace/finalcheck.log 2>&1`
was never reached. Neither project run was within half an hour of completion.

The logs are the exact lists of completed project modules and per-file
times. At shutdown, counting files in each clone independently gave 440
stamps and 440 compiled modules in the original and 62 of each in the release.

```bash
find .lake/build/lib/lean -name '*.stamp' | wc -l
find .lake/build/lib/lean -name '*.olean' | wc -l
```

## Completed release build

On 27 December 2026 the release sources (`P` and `LowDensity` exactly as in this
directory) were built for the target `P.Main` and checked.

* Machine: x86_64 Linux, 4 cores, 15 GiB memory. Lean 4.37.0-rc2 and the pinned
  Mathlib revision of `lake-manifest.json`.
* Driver: the stamp-based build script of the original proof with three jobs. A
  module is compiled unless the hash of its source, the toolchain file and the
  stamps of all its imports is unchanged.
* The output tree held the compiled files of the original 2,734-module proof,
  built on the same machine with the same toolchain on 26 December 2026. Of the
  2,736 modules of `P.Main`, 305 had an unchanged source and an unchanged import
  cone and were reused. The other 2,431 were compiled in this run.
* Result: **2,431 passed, 0 failed, 0 skipped**, in 4 h 05 min. See the
  [log](logs/release-build.txt), one line per module with its compile time.
* `lake env lean Check.lean` then returned exit status 0 in 10 s. Its
  [output](logs/release-check.txt) reports exactly
  `[propext, Classical.choice, Quot.sound]` for all 11 named results and ends
  with `Checked 113954 declarations in 2736 project modules.`
* The target `P.LargePrimesFinal` has 2,733 modules, all among those above.

So every module of the release has been compiled from the sources in this
directory, and the scanner has run on the whole project. A single run from an
empty output tree has not been recorded: 305 modules come from the build of the
day before. The two interrupted runs described above were not continued.

## Isolated checks

These commands were run against subsets of the source while dependencies
were being built. They cannot establish a closed proof of a theorem whose
hypotheses were supplied as parameters. The archived scripts preserve the
inputs needed to reproduce the checks. Commands for reconstructing scratch
files are separated from the commands that compiled them. The original shell
history was incomplete. Where only a log or input survives, a replay command
is given. Individual edit and retry times were not measured.

### Finite case

From the release package, the following regenerates the input paths used for
the finite checks. The saved audit input is kept as text outside the module
tree. It contains the version of the proof used for that check.

```bash
cd "$R"
mkdir -p /workspace/scratch/equal /workspace/scratch/circlecheck
cp checks/equal.py /workspace/scratch/equal/min.py
cp checks/FiniteAudit.lean.txt /workspace/scratch/equal/Audit.lean
python3 /workspace/scratch/equal/min.py && LEAN_NUM_THREADS=1 lake env lean /workspace/scratch/equal/Mini.lean
lake env lean /workspace/scratch/equal/Audit.lean
```

The first Lean invocation took about 6.1 s. The second was untimed.
Both succeeded. The generator uses the statement, two proved auxiliary
lemmas from `P/Bridge/Extremal/Port.lean` and the equal-summand proof with
the large-prime theorem supplied. The audit checked `atPrime_iff`,
`largePrimes_iff` and `doubling_iff` by definitional equality. The relevant
terminal output was

```text
'BridgePlan.Assemble.corollaryAA_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.doubling_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Compact circle cases

The preliminary extractions ran as the file was evolving. The following
paths reproduce their layout. Use an empty scratch directory for a replay
to avoid picking up old statement outputs. The early finite and arc checks
tested fragments only. The later local checks cover the full arguments.

```bash
cd "$R"
D=/workspace/scratch/circlecheck
mkdir -p "$D" /workspace/scratch/equal
cp checks/extract.sh "$D/check.sh"
cp checks/mid.py "$D/mid.py"
cp checks/circlepartial.sh "$D/partial.sh"
bash "$D/check.sh" finite
bash "$D/check.sh" arcs
python3 "$D/mid.py"
LEAN_NUM_THREADS=1 lake env lean "$D/Mid.lean"
bash "$D/partial.sh" local > "$D/partial.log" 2>&1
bash "$D/check.sh" local > /workspace/circlecheck.log 2>&1
```

* The finite and interpolation fragments passed. The intermediate
  [measure check](logs/mid.txt) took about 2 min 02 s. This version
  supplied measure facts and produced linter warnings.
* The [first full conditional check](logs/circlepartial.txt) took about
  52 s, with both the large-prime theorem and the volume scaling lemma
  supplied. Both circle statements and their two equivalences checked.
* The [first attempt to include the scaling proof](logs/circlecheck.txt)
  failed after about 1 min 03 s. In scratch file `Circle.lean:40:91`
  the message was `failed to synthesize instance of type class
  IsProbabilityMeasure volume`, followed by `40:27: error: unsolved goals`.
  The extraction omitted an existing instance. Disregard all axiom output
  from this failed attempt. Neither project build reported this error.
* The following correction copied the existing instance from
  `P/Bridge/Reduce/L1Base.lean` into the scratch input. It changed no
  project theorem. [Successful rerun](logs/circleextra.txt) took about
  31 s, with one style warning and two deprecated-name warnings. Only
  the large-prime theorem remained a parameter. The scaling proof and
  both circle equivalences were included.

```bash
sed -i '10r /dev/stdin' "$D/Circle.lean" < <(sed -n '367p' P/Bridge/Reduce/L1Base.lean)
LEAN_NUM_THREADS=1 lake env bash -c 'D=/workspace/scratch/circlecheck; LEAN_PATH="$LEAN_PATH:$D" lean -R "$D" "$D/Circle.lean"' > /workspace/circleextra.log 2>&1
```

```text
'CirclePlan.equalMass' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirclePlan.jingMeng' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`bash checks/circle.sh local` combines the extraction and correction for
future replay. The archived local scripts omit unused exploratory modes.
The combined wrapper has not been run again since the pause.

### Source and checker validation

```bash
cd "$R"
python3 build.py --print P.LargePrimesFinal
python3 build.py --print P.Main
rg 'sor[r]y|ad[m]it' P LowDensity
git diff --check
python3 /workspace/comment-check.py
```

The first two commands enumerate dependencies and give 2,733 and 2,736
modules respectively in the release. Enumeration does no kernel checking.
The source search returned no matches. The whitespace check passed.
The comparison stripped comments, split on whitespace and matched the
protected files against the original checkout. Run `python3 checks/statements.py`
to repeat that part of the comparison. The original script also checked
comment-only edits against a temporary pre-edit copy.

The checker was exercised separately on one small module. To reproduce
the positive traversal and intentional negative test with the saved files,
use the following in the build shell. These tests were untimed.

```bash
cd "$R"
mkdir -p /workspace/min/P
for f in P/Test Scan Check; do cp "checks/min/$f.lean.txt" "/workspace/min/$f.lean"; done
cd /workspace/min
export LEAN_PATH=/workspace/min
lean -o P/Test.olean P/Test.lean
lean Scan.lean
lean Check.lean
```

The traversal found two declarations in one test module. The negative
case correctly rejected the equality example with `wrong axiom set for
test: []`. This test file is distinct from the project `Check.lean`.
The latter still needs the entire release target. The package manifest
was refreshed at checkpoints with `bash /workspace/hash`, preserved as
`bash checks/manifest.sh`, followed by `git add SHA256SUMS` and
`git diff --cached --check`. It covers all tracked package files except
itself.

### Paper

Run from `campaigns/dense-core/wall/paper-large` in the paper checkout.
The preliminary run used an output directory. The final run used a
separate copy of the paper sources. The commands below give the two
typesetting invocations, with the first reconstructed from the log.

```bash
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=/workspace/scratch/latex-paper main.tex
cd /workspace/scratch/paper-check
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex > build.txt 2>&1
```

The first run took approximately 61 s and the second about 83 s. Both
produced 351 pages. The final cross-reference pass finished with the
targets up to date. A font expansion warning remains. See `BUILD-FIRST.txt`
and `BUILD-LOG.txt` alongside `main.tex`. Typesetting does not validate
mathematical assertions.

## Log conventions

The project logs are complete through termination. The compiler wrappers
had no opportunity to write end times or run their final checks. Other
archived logs have trailing whitespace and terminal control sequences
normalized. The [cache log](logs/cache.txt) abbreviates the source host.
One dependency lint module in the first Mathlib log uses a Unicode escape
for its capital S. The failed scratch log labels the compiler's error
recovery axiom in words. No compiled output, downloaded cache or dependency
tree is part of this record.
