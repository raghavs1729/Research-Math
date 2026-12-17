import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Recursive piecewise certification of QP facts: polytope /\\ box pieces, each with an exact degree-2 certificate."""
import sys, json, time
from fractions import Fraction as Fr
import qpfacts, qpcert
import vpc2

def var_bounds(A, b, n):
    lo = [None]*n; hi = [None]*n
    for row, bb in zip(A, b):
        nz = [i for i in range(n) if row[i] != 0]
        if len(nz) == 1:
            i = nz[0]; a = Fr(row[i])
            if a > 0: v = -Fr(bb)/a; lo[i] = v if lo[i] is None else max(lo[i], v)
            else: v = -Fr(bb)/a; hi[i] = v if hi[i] is None else min(hi[i], v)
    return lo, hi

def with_box(A, b, box):
    A2 = [list(r) for r in A]; b2 = list(b); n = len(box)
    for i, (l, h) in enumerate(box):
        e = [Fr(0)]*n; e[i] = Fr(1); A2.append(e); b2.append(-l)
        e = [Fr(0)]*n; e[i] = Fr(-1); A2.append(e); b2.append(h)
    return A2, b2

def certify_split(Q, c, c0, A, b, maxdepth=10, maxpieces=256):
    n = len(c); lo, hi = var_bounds(A, b, n)
    assert all(x is not None for x in lo + hi), 'unbounded variable'
    stack = [(tuple(zip(lo, hi)), 0)]; out = []
    while stack:
        box, dep = stack.pop()
        A2, b2 = with_box(A, b, box)
        mn = vpc2.qp_min_polytope(Q, c, c0, A2, b2)
        if mn is None: out.append((box, 'empty')); continue          # piece disjoint from polytope
        if mn[0] < 0: return None, ('negative', box, float(mn[0]))
        cert = qpcert.certificate(Q, c, c0, A2, b2, center=mn[1])
        if cert is not None: out.append((box, cert)); continue
        if dep >= maxdepth or len(out) + len(stack) >= maxpieces: return None, ('depth', box)
        widths = [(box[i][1] - box[i][0]) / ((hi[i] - lo[i]) or 1) for i in range(n)]
        k = max(range(n), key=lambda i: widths[i])
        if box[k][1] == box[k][0]: return None, ('flat', box)
        mid = (box[k][0] + box[k][1])/2
        stack.append((box[:k] + ((box[k][0], mid),) + box[k+1:], dep + 1)); stack.append((box[:k] + ((mid, box[k][1]),) + box[k+1:], dep + 1))
    return out, None

if __name__ == '__main__':
    D = json.load(open((ROOT + '/cover/cells.json')))
    idx = [int(a) for a in sys.argv[1:]] or list(range(len(D['cells'])))
    T = {'facts': 0, 'pieces': 0, 'fail': []}
    for i in idx:
        cell = D['cells'][i]; C = vpc2.Cert.from_export(cell['cert']); C.rho = Fr(1)
        t0 = time.time(); fs = qpfacts.facts(C, Fr(1, 3000)); npc = 0; fails = []
        for name, (Q, cc, c0, A, b) in fs:
            res, err = certify_split(Q, cc, c0, A, b)
            if res is None: fails.append((name, err[0]))
            else: npc += sum(1 for bx, ce in res if ce != 'empty')
        T['facts'] += len(fs); T['pieces'] += npc; T['fail'] += [(i, f) for f in fails]
        print(f'cell {i}: {len(fs)} facts -> {npc} certified pieces; failures {fails} ({time.time()-t0:.0f}s)', flush=True)
    print('TOTAL', T['facts'], 'facts,', T['pieces'], 'pieces, failures:', T['fail'])
