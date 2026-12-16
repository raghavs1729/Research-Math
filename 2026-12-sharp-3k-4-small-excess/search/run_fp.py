"""Production driver for fp.c: every (r, a, p) with r <= 3, r+3 <= a <= 2r+4 and every prime
29 < p < max_b T(r, a, b) (thresholds from FP.lean via thr_lean.txt). One result file per job in
results/fp/ (resumable: finished jobs are skipped). usage: python3 run_fp.py NWORKERS [--reverse]"""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'fp')
T = {}
for line in open(os.path.join(HERE, 'thr_lean.txt')):
    r, a, b, t = map(int, line.split())
    T[(r, a, b)] = t

def isprime(n):
    return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))

jobs = []
for r in range(4):
    for a in range(r + 3, 2 * r + 5):
        tmax = max(t for (rr, aa, bb), t in T.items() if rr == r and aa == a)
        for p in range(30, tmax):
            if isprime(p):
                jobs.append((r, a, p))
jobs.sort(key=lambda j: -(j[2] ** 1.75) * (3 if j[0] == 3 else 1))

def run(job):
    r, a, p = job
    fn = os.path.join(OUT, 'r%d_a%d_p%d.txt' % (r, a, p))
    if os.path.exists(fn):
        return
    t0 = time.time()
    res = subprocess.run(['nice', '-n', '10', os.path.join(HERE, 'fp_prod'), str(r), str(p),
                          os.path.join(HERE, 'thr_lean.txt'), str(a)], capture_output=True, text=True)
    dt = time.time() - t0
    tmp = fn + '.tmp%d' % os.getpid()   # per-process name: two drivers may meet on one job
    with open(tmp, 'w') as f:
        f.write(res.stdout)
        f.write('exit=%d seconds=%.1f\n' % (res.returncode, dt))
        if res.stderr:
            f.write('stderr=' + res.stderr.replace('\n', ' ') + '\n')
    os.replace(tmp, fn)

if len(sys.argv) > 2 and sys.argv[2] == '--reverse':   # a second driver, cheapest jobs first
    jobs.reverse()

with ThreadPoolExecutor(int(sys.argv[1])) as ex:
    list(ex.map(run, jobs))
print('done', len(jobs), 'jobs')
