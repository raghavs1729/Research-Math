#!/bin/bash
# Validation of the fast verifier against the naive enumeration (all pairs) for p <= 13.
# Compares, per prime: the ORBITS line, the COUNTS lines (N(p,r) and the weighted failure counts
# F(p,r) in all four modes) and the full list of classes of solutions and failures (-dump files).
# Fast variants compared: the default search (Case I / Case II split), the search over B only
# (-split=false), the search with other orbit representatives (-altrep) and the split moved by
# -shift=-3 and -shift=3. Naive variants compared with the default naive run: -nofilter (p <= 11),
# -dp (every pair, sumsets by recurrence) and -reps -dp (one A per orbit, all B).
# Usage: ./validate.sh            (expects bin/fast and bin/naive to be built)
set -u
cd "$(dirname "$0")"
D=results/val
mkdir -p "$D"
PRIMES="2 3 5 7 11 13"
status=0

for p in $PRIMES; do
  nice -n 10 ./bin/naive -p "$p" -dump "$D/naive" > "$D/naive_$p.out" || { echo "naive failed p=$p"; exit 1; }
  if [ "$p" -le 11 ]; then
    nice -n 10 ./bin/naive -p "$p" -nofilter -dump "$D/naivenf" > "$D/naivenf_$p.out" || { echo "naive -nofilter failed p=$p"; exit 1; }
  fi
  nice -n 10 ./bin/fast -p "$p" -dump "$D/fast" > "$D/fast_$p.out" || { echo "fast failed p=$p"; exit 1; }
  nice -n 10 ./bin/fast -p "$p" -split=false -dump "$D/fastb" > "$D/fastb_$p.out" || { echo "fast -split=false failed p=$p"; exit 1; }
  nice -n 10 ./bin/fast -p "$p" -altrep -dump "$D/fasta" > "$D/fasta_$p.out" || { echo "fast -altrep failed p=$p"; exit 1; }
  nice -n 10 ./bin/fast -p "$p" -shift=-3 -dump "$D/fastm3" > "$D/fastm3_$p.out" || { echo "fast -shift=-3 failed p=$p"; exit 1; }
  nice -n 10 ./bin/fast -p "$p" -shift=3 -dump "$D/fastp3" > "$D/fastp3_$p.out" || { echo "fast -shift=3 failed p=$p"; exit 1; }
  nice -n 10 ./bin/naive -p "$p" -dp -dump "$D/naivedp" > "$D/naivedp_$p.out" || { echo "naive -dp failed p=$p"; exit 1; }
  nice -n 10 ./bin/naive -p "$p" -dp -reps -dump "$D/naivereps" > "$D/naivereps_$p.out" || { echo "naive -reps failed p=$p"; exit 1; }

  grep -E '^(ORBITS|COUNTS)' "$D/naive_$p.out" > "$D/naive_$p.cnt"
  checks="naive_$p.out:fast_$p.out naive_$p.out:fastb_$p.out naive_$p.out:fasta_$p.out naive_$p.out:fastm3_$p.out naive_$p.out:fastp3_$p.out naive_$p.out:naivedp_$p.out naive_$p.out:naivereps_$p.out"
  dumps="naive_p$p.txt:fast_p$p.txt naive_p$p.txt:fastb_p$p.txt naive_p$p.txt:fasta_p$p.txt naive_p$p.txt:fastm3_p$p.txt naive_p$p.txt:fastp3_p$p.txt naive_p$p.txt:naivedp_p$p.txt naive_p$p.txt:naivereps_p$p.txt"
  if [ "$p" -le 11 ]; then
    checks="$checks naive_$p.out:naivenf_$p.out"
    dumps="$dumps naive_p$p.txt:naivenf_p$p.txt"
  fi
  for c in $checks; do
    x=${c%%:*}; y=${c##*:}
    if diff <(grep -E '^(ORBITS|COUNTS)' "$D/$x") <(grep -E '^(ORBITS|COUNTS)' "$D/$y") > /dev/null; then
      echo "p=$p counts   $x == $y : OK"
    else
      echo "p=$p counts   $x vs $y : MISMATCH"; status=1
    fi
  done
  for c in $dumps; do
    x=${c%%:*}; y=${c##*:}
    if cmp -s "$D/$x" "$D/$y"; then
      echo "p=$p classes  $x == $y : OK ($(wc -l < "$D/$x") lines, $(grep -c '^X' "$D/$x") failure lines)"
    else
      echo "p=$p classes  $x vs $y : MISMATCH"; status=1
    fi
  done
  grep -E 'constant on orbits|Burnside' "$D/naive_$p.out" "$D/fast_$p.out" | sed "s|^$D/||"
  grep -h 'non-minimal representative' "$D/fasta_$p.out" | sed "s|^|fasta_$p.out: |"
done
if [ $status -eq 0 ]; then echo "VALIDATION: ALL OK"; else echo "VALIDATION: MISMATCHES FOUND"; fi
exit $status
