"""Fallback for a failed (r, b) group: split the a-range in halves recursively until each
part certifies (a single size falls back to its per-size certificate in certs.jsonl)."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json
from run_groups import job


def solve(r, b, S, out):
    if len(S) == 1:
        out.append(dict(r=r, b=b, sizes=S, ok=True, source='per-size certs.jsonl')); return
    rec = job((r, b, S))
    if rec['ok']:
        out.append(rec); return
    h = len(S)//2
    solve(r, b, S[:h], out); solve(r, b, S[h:], out)


if __name__ == '__main__':
    r, b = int(sys.argv[1]), int(sys.argv[2]); R = r + 3
    S = [(a, b) for a in range(R, b + 1) if b <= 2*a]
    h = len(S)//2; out = []
    solve(r, b, S[:h], out); solve(r, b, S[h:], out)
    for rec in out: print(json.dumps(rec))
