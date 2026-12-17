"""Summarise S2 coverage gaps by Theorem E grid cell (cover/cells.json) and R-range (referee helper)."""
import sys, os, json
from gmpy2 import mpq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rcore import Q
from coverage2 import covers, RLO, RHI

def main(files):
    recs = []
    for f in files:
        for line in open(f):
            if line.strip():
                r = json.loads(line)
                if r.get('ok'):
                    recs.append((tuple(Q(v) for v in r['cert']['cell']), (int(r['band'][0]), int(r['band'][1]))))
    E = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'cover', 'cells.json')))
    grid = [tuple(Q(v) for v in c['grid_cell']) for c in E['cells']]
    cuts = sorted({RLO, RHI + 1} | {b[0] for _, b in recs} | {b[1] + 1 for _, b in recs})
    gaps = {}
    for lo, hi in zip(cuts, cuts[1:]):
        if lo > RHI or hi <= RLO: continue
        act = [c for c, b in recs if b[0] <= lo and hi - 1 <= b[1]]
        for (la, lb, ma, mb) in covers(act):
            g = [i for i, G in enumerate(grid) if G[0] <= la and lb <= G[1] and G[2] <= ma and mb <= G[3]]
            gaps.setdefault(tuple(g), []).append((lo, hi - 1))
    for g, rs in sorted(gaps.items()):
        # merge consecutive R-intervals
        m = []
        for a, b in sorted(set(rs)):
            if m and a <= m[-1][1] + 1: m[-1] = (m[-1][0], max(m[-1][1], b))
            else: m.append((a, b))
        print('Theorem E grid cell', g, [tuple(str(v) for v in grid[i]) for i in g], 'uncovered for R in', m)
    print('grid cells with gaps:', len(gaps))

main(sys.argv[1:])
