set -eu
cd /workspace/release/campaigns/dense-core/wall/lean-final
test ! -e .lake/build
sha256sum -c --quiet SHA256SUMS
export LEAN_NUM_THREADS=2
date -u > /workspace/final.time
start=$SECONDS
lake env bash -c 'export REAL_LEAN=$(command -v lean); PATH=/workspace/throttle:$PATH python3 build.py -j 3 P.Main' > /workspace/final.log 2>&1 || { echo "Failed after $((SECONDS-start)) seconds" >>/workspace/final.time; exit 1; }
echo "Elapsed $((SECONDS-start)) seconds" >> /workspace/final.time
date -u >>/workspace/final.time
lake env lean Check.lean > /workspace/finalcheck.log 2>&1
cat /workspace/final.time /workspace/finalcheck.log
