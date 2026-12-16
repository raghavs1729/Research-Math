#!/bin/bash
# Validation of the extension to excess r = 4, 5 (option -rmax 5). Writes results/val_r45/ and
# results/xcheck_r45/; the r <= 3 files (results/val, results/xcheck) are only read.
#  p <= 13      : naive (all pairs, -rmax 5) vs fast -rmax 5 (split) and fast -rmax 5 -split=false;
#                 naive -nofilter -rmax 5 as well for p <= 11.
#  p = 17,19,23 : fast -rmax 5 vs fast -rmax 5 -split=false; naive -reps -dp -rmax 5 at p = 17, 19.
#  p = 29       : fast -rmax 5 vs -altrep and -shift = -3, -1, 1, 3; the r >= 4 part vs the search
#                 over B only restricted to r >= 4 (-split=false -rmin 4, no Case II); every line of
#                 the class list re-checked with the literal definitions (naive -checkfile).
#  all p        : the r <= 3 part of every -rmax 5 result (COUNTS entries r = -1..3 and class lines
#                 with r <= 3) equals the earlier r <= 3 results.
# Comparisons: ORBITS/COUNTS lines and the sorted class lists (-dump).
set -u
cd "$(dirname "$0")"
V=results/val_r45
X=results/xcheck_r45
mkdir -p "$V" "$X"
status=0

same_counts() { # same_counts label fileA fileB
  if diff <(grep -E '^(ORBITS|COUNTS)' "$2") <(grep -E '^(ORBITS|COUNTS)' "$3") > /dev/null; then
    echo "$1 counts  OK"
  else
    echo "$1 counts  MISMATCH"; status=1
  fi
}
same_file() { # same_file label fileA fileB
  if cmp -s "$2" "$3"; then
    echo "$1 classes OK ($(wc -l < "$2") lines)"
  else
    echo "$1 classes MISMATCH"; status=1
  fi
}
# r <= 3 part of a -rmax 5 output and class list versus the earlier r <= 3 output and class list.
r3_part() { # r3_part label out5 old_out [dump5 old_dump]
  local a b
  a=$(grep -E '^COUNTS' "$2" | awk '{split($4,n,"=");split(n[2],nn,",");split($5,f,"=");split(f[2],ff,",");
        printf "%s %s N=%s,%s,%s,%s,%s F=%s,%s,%s,%s,%s\n",$2,$3,nn[1],nn[2],nn[3],nn[4],nn[5],ff[1],ff[2],ff[3],ff[4],ff[5]}')
  b=$(grep -E '^COUNTS' "$3" | awk '{print $2, $3, $4, $5}')
  if [ "$a" == "$b" ]; then echo "$1 r<=3 counts unchanged OK"; else echo "$1 r<=3 counts CHANGED"; status=1; fi
  if [ $# -ge 5 ]; then
    if cmp -s <(awk '$3 <= 3' "$4") "$5"; then echo "$1 r<=3 classes unchanged OK"; else echo "$1 r<=3 classes CHANGED"; status=1; fi
  fi
}

for p in 2 3 5 7 11 13; do
  nice -n 10 ./bin/naive -p "$p" -rmax 5 -dump "$V/naive" > "$V/naive_$p.out" || exit 1
  nice -n 10 ./bin/fast -p "$p" -rmax 5 -dump "$V/fast" > "$V/fast_$p.out" || exit 1
  nice -n 10 ./bin/fast -p "$p" -rmax 5 -split=false -dump "$V/fastb" > "$V/fastb_$p.out" || exit 1
  same_counts "p=$p naive vs fast       " "$V/naive_$p.out" "$V/fast_$p.out"
  same_file   "p=$p naive vs fast       " "$V/naive_p$p.txt" "$V/fast_p$p.txt"
  same_counts "p=$p naive vs fast B-only" "$V/naive_$p.out" "$V/fastb_$p.out"
  same_file   "p=$p naive vs fast B-only" "$V/naive_p$p.txt" "$V/fastb_p$p.txt"
  if [ "$p" -le 11 ]; then
    nice -n 10 ./bin/naive -p "$p" -rmax 5 -nofilter -dump "$V/naivenf" > "$V/naivenf_$p.out" || exit 1
    same_counts "p=$p naive vs naive -nofilter" "$V/naive_$p.out" "$V/naivenf_$p.out"
    same_file   "p=$p naive vs naive -nofilter" "$V/naive_p$p.txt" "$V/naivenf_p$p.txt"
  fi
  grep -h 'constant on orbits' "$V/naive_$p.out" | sed "s/^/p=$p naive: /"
  r3_part "p=$p" "$V/fast_$p.out" "results/val/fast_$p.out" "$V/fast_p$p.txt" "results/val/fast_p$p.txt"
  r3_part "p=$p naive" "$V/naive_$p.out" "results/val/naive_$p.out"
done

for p in 17 19 23; do
  nice -n 10 ./bin/fast -p "$p" -rmax 5 -dump "$X/fast" > "$X/fast_$p.out" || exit 1
  { time nice -n 10 ./bin/fast -p "$p" -rmax 5 -split=false -dump "$X/fastb" > "$X/fastb_$p.out"; } 2> "$X/fastb_$p.time" || exit 1
  same_counts "p=$p fast vs fast B-only" "$X/fast_$p.out" "$X/fastb_$p.out"
  same_file   "p=$p fast vs fast B-only" "$X/fast_p$p.txt" "$X/fastb_p$p.txt"
  if [ "$p" -le 19 ]; then
    nice -n 10 ./bin/naive -p "$p" -rmax 5 -reps -dp -dump "$X/naivereps" > "$X/naivereps_$p.out" || exit 1
    same_counts "p=$p fast vs naive -reps" "$X/fast_$p.out" "$X/naivereps_$p.out"
    same_file   "p=$p fast vs naive -reps" "$X/fast_p$p.txt" "$X/naivereps_p$p.txt"
  fi
  r3_part "p=$p" "$X/fast_$p.out" "results/xcheck/fast_$p.out" "$X/fast_p$p.txt" "results/xcheck/fast_p$p.txt"
done

p=29
{ time nice -n 10 ./bin/fast -p $p -rmax 5 -dump "$X/fast" > "$X/fast_$p.out"; } 2> "$X/fast_$p.time" || exit 1
r3_part "p=$p" "$X/fast_$p.out" "results/xcheck/fast_$p.out" "$X/fast_p$p.txt" "results/xcheck/fast_p$p.txt"
for v in altrep shift=-3 shift=-1 shift=1 shift=3; do
  nice -n 10 ./bin/fast -p $p -rmax 5 -$v -dump "$X/fast_$v" > "$X/fast_${v}_$p.out" || exit 1
  same_counts "p=$p fast vs fast -$v" "$X/fast_$p.out" "$X/fast_${v}_$p.out"
  same_file   "p=$p fast vs fast -$v" "$X/fast_p$p.txt" "$X/fast_${v}_p$p.txt"
  cmp -s "$X/fast_p$p.txt" "$X/fast_${v}_p$p.txt" && rm -f "$X/fast_${v}_p$p.txt"
done
{ time nice -n 10 ./bin/fast -p $p -rmax 5 -split=false -rmin 4 -dump "$X/fastb_rmin4" > "$X/fastb_rmin4_$p.out"; } 2> "$X/fastb_rmin4_$p.time" || exit 1
a=$(grep -E '^COUNTS' "$X/fast_$p.out" | awk '{split($4,n,"=");split(n[2],x,",");split($5,f,"=");split(f[2],y,",");print $3, x[6], x[7], y[6], y[7]}')
b=$(grep -E '^COUNTS' "$X/fastb_rmin4_$p.out" | awk '{split($4,n,"=");split(n[2],x,",");split($5,f,"=");split(f[2],y,",");print $3, x[6], x[7], y[6], y[7]}')
z=$(grep -E '^COUNTS' "$X/fastb_rmin4_$p.out" | awk '{split($4,n,"=");split(n[2],x,",");s=x[1]+x[2]+x[3]+x[4]+x[5];print s}' | sort -u)
if [ "$a" == "$b" ] && [ "$z" == "0" ]; then echo "p=$p r=4,5 counts fast vs B-only -rmin 4 OK"; else echo "p=$p r=4,5 counts fast vs B-only -rmin 4 MISMATCH"; status=1; fi
if cmp -s <(awk '$3 >= 4' "$X/fast_p$p.txt") "$X/fastb_rmin4_p$p.txt"; then
  echo "p=$p r=4,5 classes fast vs B-only -rmin 4 OK ($(wc -l < "$X/fastb_rmin4_p$p.txt") lines)"
else
  echo "p=$p r=4,5 classes fast vs B-only -rmin 4 MISMATCH"; status=1
fi
{ time nice -n 10 ./bin/naive -p $p -checkfile "$X/fast_p$p.txt" > "$X/checkfile_$p.out"; } 2> "$X/checkfile_$p.time" || exit 1
cat "$X/checkfile_$p.out"
grep -q ', 0 errors$' "$X/checkfile_$p.out" || status=1

if [ $status -eq 0 ]; then echo "VALIDATION r<=5: ALL OK"; else echo "VALIDATION r<=5: MISMATCHES FOUND"; fi
exit $status
