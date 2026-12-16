#!/bin/bash
# Cross-checks beyond p = 13 (run one process at a time, niced).
#  * fast, default search, p = 17..29: the reference output (with class lists).
#  * fast with -altrep and with the Case I / Case II boundary moved (-shift = -3, -1, 1, 3),
#    p = 17..29: COUNTS lines and class lists must equal the default ones.
#  * fast with -split=false (search over B only, no Case II), p = 17, 19, 23.
#  * naive -reps -dp (one A per orbit, every B, literal Hyp/Concl), p = 17, 19, 23.
#  * naive -dp (every pair (A, B), literal Hyp/Concl), p = 17.
# Usage: ./crosscheck.sh            (expects bin/fast and bin/naive to be built)
set -u
cd "$(dirname "$0")"
D=results/xcheck
mkdir -p "$D"
status=0

cmpout() { # cmpout p reference variant
  local p=$1 x=$2 y=$3
  if diff <(grep -E '^(ORBITS|COUNTS)' "$D/${x}_$p.out") <(grep -E '^(ORBITS|COUNTS)' "$D/${y}_$p.out") > /dev/null; then
    echo "p=$p counts   $x == $y : OK"
  else
    echo "p=$p counts   $x vs $y : MISMATCH"; status=1
  fi
  if cmp -s "$D/${x}_p$p.txt" "$D/${y}_p$p.txt"; then
    echo "p=$p classes  $x == $y : OK ($(wc -l < "$D/${x}_p$p.txt") lines)"
  else
    echo "p=$p classes  $x vs $y : MISMATCH"; status=1
  fi
}

for p in 17 19 23 29; do
  { time nice -n 10 ./bin/fast -p "$p" -dump "$D/fast" > "$D/fast_$p.out"; } 2> "$D/fast_$p.time"
  nice -n 10 ./bin/fast -p "$p" -altrep -dump "$D/fasta" > "$D/fasta_$p.out"
  cmpout "$p" fast fasta
  for t in -3 -1 1 3; do
    nice -n 10 ./bin/fast -p "$p" -shift="$t" -dump "$D/fastshift$t" > "$D/fastshift${t}_$p.out"
    cmpout "$p" fast "fastshift$t"
  done
  if [ "$p" -le 23 ]; then
    { time nice -n 10 ./bin/fast -p "$p" -split=false -dump "$D/fastb" > "$D/fastb_$p.out"; } 2> "$D/fastb_$p.time"
    cmpout "$p" fast fastb
    { time nice -n 10 ./bin/naive -p "$p" -reps -dp -dump "$D/naivereps" > "$D/naivereps_$p.out"; } 2> "$D/naivereps_$p.time"
    cmpout "$p" fast naivereps
  fi
  if [ "$p" -le 17 ]; then
    { time nice -n 10 ./bin/naive -p "$p" -dp -dump "$D/naivedp" > "$D/naivedp_$p.out"; } 2> "$D/naivedp_$p.time"
    cmpout "$p" fast naivedp
  fi
done
if [ $status -eq 0 ]; then echo "CROSSCHECK: ALL OK"; else echo "CROSSCHECK: MISMATCHES FOUND"; fi
exit $status
