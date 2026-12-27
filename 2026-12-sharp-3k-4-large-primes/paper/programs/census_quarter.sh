#!/bin/sh
# Runs the census of exceptional trios on the circle of length four.  Usage: sh census_quarter.sh > census_quarter.out
cd "$(dirname "$0")" || exit 1
BIN=$(mktemp); trap 'rm -f "$BIN"' EXIT
g++ -O3 -march=native -fopenmp -o "$BIN" census_quarter.cpp || exit 1
for g in 3 4 5 6 7 8; do "$BIN" all $g; done                      # all pairs of bodies
for g in 9 10 11 12; do for m in 1 2 3 4; do for n in 1 2 3 4; do  # at most four components on A and B
  [ $m -le $n ] && "$BIN" $g $m $n; done; done; done
for g in 13 14 15 16; do for m in 1 2 3; do for n in 1 2 3; do     # at most three components on A and B
  [ $m -le $n ] && "$BIN" $g $m $n; done; done; done
exit 0
