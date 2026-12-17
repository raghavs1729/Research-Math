import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Enumerate the QP facts of a cell exactly as vpc2 checks them, and find exact certificates."""
import sys, json, time
from fractions import Fraction as Fr
from qpcert import certificate
import vpc2

def facts(C, d0):
    out = []
    # physical facts: record every QP of check_P
    rec = []
    orig = vpc2.qp_min_polytope
    def recq(Q, c, c0, A, b):
        rec.append((Q, c, c0, A, b)); return orig(Q, c, c0, A, b)
    vpc2.qp_min_polytope = recq
    try: P = vpc2.check_P(C, d0)
    finally: vpc2.qp_min_polytope = orig
    for k, q in enumerate(rec): out.append((f'P{k}', q))
    # inner pieces (from check_F's final pieces)
    F = vpc2.check_F(C)
    l1, l2, m1, m2 = C.cell; L = l2; Q = C.Q; sg2 = C.sig0**2
    Psmax = max(C.f('Ps', m1), C.f('Ps', m2))
    for mu, nm in ((m1, 'inner_m1'), (m2, 'inner_m2')):
        ok, val, arg, pieces = F[nm]
        assert ok, nm
        Ps, Px, Pz, w = (C.f(k, mu) for k in ('Ps', 'Px', 'Pz', 'w'))
        for t, (box, fr) in enumerate(pieces):
            (S0, S1), (X0, X1), (Z0, Z1) = box
            A = [[Fr(1),0,0],[Fr(-1),0,0],[0,Fr(1),0],[0,Fr(-1),0],[0,0,Fr(1)],[0,0,Fr(-1)],[Fr(-6), Q['s2x2'], Q['s2z2']]]
            b = [-S0, S1, -X0, X1, -Z0, Z1, Psmax + 6*sg2]
            Pp = Ps*fr; xz = Q['x2z2'] - w*w/(4*Pp)
            M = [[Fr(-1), Q['s2x2']/2, Q['s2z2']/2], [Q['s2x2']/2, Q['x4'], xz/2], [Q['s2z2']/2, xz/2, Q['z4']]]
            out.append((f'{nm}_{t}', (M, [Ps - Pp, Px, Pz], Fr(0), A, b)))
        nm0 = 'inner0_' + nm[-2:]
        if F[nm0][1] != 'covered':
            M = [[Q['x4'], Q['x2z2']/2], [Q['x2z2']/2, Q['z4']]]
            out.append((nm0, (M, [C.f('Px', mu), C.f('Pz', mu)], Fr(0), [[Fr(1), 0], [Fr(-1), 0], [0, Fr(1)], [0, Fr(-1)]], [Fr(0), L*L, Fr(0), mu*mu])))
    return out

if __name__ == '__main__':
    D = json.load(open((ROOT + '/cover/cells.json')))
    idx = [int(a) for a in sys.argv[1:]] or list(range(len(D['cells'])))
    tot = fails = 0
    for i in idx:
        c = D['cells'][i]; C = vpc2.Cert.from_export(c['cert']); C.rho = Fr(1)
        t0 = time.time(); fs = facts(C, Fr(1, 3000)); bad = []
        for name, (Q, cc, c0, A, b) in fs:
            mn = vpc2.qp_min_polytope(Q, cc, c0, A, b)
            cert = certificate(Q, cc, c0, A, b, center=(mn[1] if mn is not None else None))
            if cert is None: bad.append((name, float(mn[0]) if mn else None))
        tot += len(fs); fails += len(bad)
        print(f'cell {i} {c["grid_cell"]}: {len(fs)} QP facts, {len(bad)} without certificate {bad[:8]} ({time.time()-t0:.0f}s)', flush=True)
    print('TOTAL facts', tot, 'without certificate', fails)
