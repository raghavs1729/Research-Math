"""Compare the production results of the two programs for FP_r.

fp.c (search/results/fp/r{r}_a{a}_p{p}.txt) and the Rust program (rsearch/results/r{r}.tsv).
Checks: (1) both cover the same 708 jobs; (2) both report 0 unsolved everywhere; (3) per job, the
number of pairs satisfying Q (fp.c counts with its canonical reduction of A; Rust reports all
normalised pairs and their classes under the symmetries of item 5). The internal counters of the
two programs mean different things and are not compared.
usage: python3 compare_rs_fp.py"""
import glob, os, re
HERE = os.path.dirname(os.path.abspath(__file__))
fp = {}
for f in glob.glob(os.path.join(HERE, 'results', 'fp', 'r*_a*_p*.txt')):
    r, a, p = map(int, re.match(r'r(\d)_a(\d+)_p(\d+)\.txt', os.path.basename(f)).groups())
    t = open(f).read()
    g = lambda k: int(re.search(k + r'=(\d+)', t).group(1))
    fp[(r, a, p)] = dict(Aenergy=g('A_energy'), adm=g('admissible'), uns=g('unsolved'))
rs = {}
for f in glob.glob(os.path.join(HERE, '..', 'rsearch', 'results', 'r*.tsv')):
    for line in open(f):
        if line.startswith('#') or not line.strip():
            continue
        c = line.split()
        r, a, p = int(c[0]), int(c[1]), int(c[2])
        rs[(r, a, p)] = dict(pairs=int(c[3]), classes=int(c[4]), uns=int(c[5]), searched=int(c[8]),
                             naive_bad=int(c[12]))
print('jobs: fp.c %d, Rust %d, common %d' % (len(fp), len(rs), len(set(fp) & set(rs))))
print('only fp.c:', sorted(set(fp) - set(rs))[:10], ' only Rust:', sorted(set(rs) - set(fp))[:10])
print('unsolved: fp.c %d, Rust %d; Rust slow-checker disagreements %d'
      % (sum(v['uns'] for v in fp.values()), sum(v['uns'] for v in rs.values()),
         sum(v['naive_bad'] for v in rs.values())))
common = sorted(set(fp) & set(rs))
from collections import Counter
pat = Counter((k[0], k[1], fp[k]['adm'], rs[k]['classes'], rs[k]['pairs']) for k in common)
print('(r, a, fp.c pairs, Rust classes, Rust pairs): number of jobs')
for key, n in sorted(pat.items()):
    print('  ', key, n)
