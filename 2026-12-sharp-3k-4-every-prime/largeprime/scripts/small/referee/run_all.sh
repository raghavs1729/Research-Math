#!/bin/bash
# Referee pipeline for SMALL.md (Theorems S1, S2).  Rerun on the final files with:
#   cd largeprime/scripts/small/referee && bash run_all.sh
# Every step is exact (gmpy2.mpq / Python int); nothing imports ptcert, band, vpc2, fastF, mpoly, polyqp, pcell2, cc.
# One heavy process at a time, niced.
set -u
cd "$(dirname "$0")"
mkdir -p out logs
N="nice -n 10"
echo "== Lemma S (symbolic)";                 $N python3 -u lemma_s_check.py | tail -1
echo "== S1: R = 3..15 (all pairs, brute-force hP, every p, Fourier on every certificate)"
$N python3 -u s1_check.py --fourier all 3 4 5 6 7 8 9 10 11 12 13 14 15 > logs/s1_final.log 2>&1; grep -E "^R=[0-9]+:|SUMMARY" logs/s1_final.log
echo "== S2: every ok record (relaxation QP, objective Bernstein, 4-D Fourier, integer points); cached by certificate hash"
$N python3 -u s2_check.py --checks phys,obj,four,pts --cache out/S2_cache.json ../bands/*.jsonl > logs/s2_final.log 2>&1; tail -1 logs/s2_final.log
echo "== S2: deep integer test for R <= 32"
$N python3 -u deep_pts.py --rmax 32 --cap 40 ../bands/*.jsonl > logs/deep_final.log 2>&1; tail -2 logs/deep_final.log
echo "== S2: coverage (ONLY certificates verified OK by s2_check, via the cache; ok records added later are ignored)"
$N python3 -u coverage2.py --int-max 64 --verified out/S2_cache.json ../bands/*.jsonl > logs/coverage_final.log 2>&1
grep -E "records used|R-intervals|integer-pair|COVERAGE" logs/coverage_final.log
echo "== S2: exhaustive integer-pair coverage, every R in [16, 2999] (verified certificates only)"
$N python3 -u int_cover_np.py --verified out/S2_cache.json --rall 2999 --nrand 0 ../bands/*.jsonl > logs/intcover_final.log 2>&1; tail -2 logs/intcover_final.log
