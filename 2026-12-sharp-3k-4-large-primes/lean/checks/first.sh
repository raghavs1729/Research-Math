set -eu
cd /workspace/initial/campaigns/dense-core/wall/lean-final
export LEAN_NUM_THREADS=2
until [ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; do
  if [ -s /workspace/mathlib.log ] && grep -q '^error: build failed$' /workspace/mathlib.log; then exit 2; fi
  sleep 30
done
sha256sum -c --quiet SHA256SUMS
test ! -e .lake/build
date -u > /workspace/first.time
start=$SECONDS
python3 build.py -j 3 P.LargePrimesFinal > /workspace/first.log 2>&1 || { echo "Failed after $((SECONDS-start)) seconds" >>/workspace/first.time; exit 1; }
echo "Elapsed $((SECONDS-start)) seconds" >> /workspace/first.time
date -u >>/workspace/first.time
cat >/workspace/basecheck.lean <<'EOF'
import P.LargePrimesFinal
#print axioms CirclePlan.Assemble.circle_final
#print axioms CirclePlan.Assemble.quarter_final
#print axioms BridgePlan.Assemble.theoremC_final
#print axioms BridgePlan.Assemble.largePrimeTheorem_final
EOF
lake env lean /workspace/basecheck.lean > /workspace/basecheck.log 2>&1
cat /workspace/first.time /workspace/basecheck.log
