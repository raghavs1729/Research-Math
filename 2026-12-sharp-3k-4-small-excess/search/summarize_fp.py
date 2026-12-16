"""Summary of the production run of fp.c: per r, the number of (a, p) jobs, pairs satisfying Q
(admissible leaves), unsolved pairs, enumerated sets A, B-search nodes and wall seconds.
usage: python3 summarize_fp.py > results/fp/SUMMARY.txt"""
import glob, os, re
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
__file__ = os.path.join(HERE, 'run_fp.py')
exec(open(os.path.join(HERE, 'run_fp.py')).read().split('def run')[0])
done = {}
for f in glob.glob(os.path.join(HERE, 'results', 'fp', 'r*_a*_p*.txt')):
    r, a, p = map(int, re.match(r'r(\d)_a(\d+)_p(\d+)\.txt', os.path.basename(f)).groups())
    t = open(f).read()
    nsum = sum(1 for line in t.splitlines() if line.startswith('p='))
    if nsum != 1 or 'exit=0' not in t:
        print('MALFORMED', f)
        continue
    g = lambda k: int(re.search(k + r'=(\d+)', t).group(1))
    done[(r, a, p)] = dict(A=g('A'), adm=g('admissible'), uns=g('unsolved'), nodes=g('nodesB'),
                           sec=float(re.search(r'seconds=([\d.]+)', t).group(1)),
                           ok=('exit=0' in t))
missing = [j for j in jobs if j not in done]
print('jobs planned %d, finished %d, missing %d' % (len(jobs), len(done), len(missing)))
if missing:
    print('missing:', missing[:20])
bad = [k for k, v in done.items() if not v['ok']]
print('jobs with nonzero exit:', bad)
S = defaultdict(lambda: defaultdict(float))
for (r, a, p), v in done.items():
    for k in ('A', 'adm', 'uns', 'nodes', 'sec'):
        S[r][k] += v[k]
    S[r]['jobs'] += 1
    S[r]['pmax'] = max(S[r]['pmax'], p)
for r in sorted(S):
    s = S[r]
    print('r=%d jobs=%d max_p=%d A_enumerated=%d Q_pairs=%d unsolved=%d B_nodes=%d wall_seconds=%.0f'
          % (r, s['jobs'], s['pmax'], s['A'], s['adm'], s['uns'], s['nodes'], s['sec']))
tot = sum(S[r]['sec'] for r in S)
print('total wall seconds %.0f (= %.2f hours; jobs ran at nice 10 on a shared 4-core machine)' % (tot, tot / 3600))
