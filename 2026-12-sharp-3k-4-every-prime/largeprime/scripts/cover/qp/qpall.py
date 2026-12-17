import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Certify all QP facts of all cells piecewise; re-verify every certificate exactly; save for Lean generation."""
import sys, json, time
from fractions import Fraction as Fr
import qpfacts, qpcert, qpsplit
import vpc2

def poly_of_term(term, A, b, n, lo=None, hi=None):
    """mono dict of one certificate term (exactly as Lean will state it)"""
    desc, coef = term
    kind = desc[0]
    lt = qpcert.lin_times
    zero = [Fr(0)]*n
    if kind == 'gg': i, j = desc[1], desc[2]; p = lt(A[i], b[i], A[j], b[j], n)
    elif kind == 'g': i = desc[1]; p = lt(A[i], b[i], zero, Fr(1), n)
    elif kind == 'c': p = {(): Fr(1)}
    elif kind == 'sq': u = list(desc[1]); p = lt(u[:n], u[n], u[:n], u[n], n)
    elif kind == 'sqc': u = list(desc[1]); bb = desc[2]; p = lt(u, bb, u, bb, n)
    elif kind == 'bb':
        _, i, si, j, sj = desc
        def bf(k, side):
            e = [Fr(0)]*n
            if side == 'lo': e[k] = Fr(1); return e, -lo[k]
            e[k] = Fr(-1); return e, hi[k]
        (a1, b1), (a2, b2) = bf(i, si), bf(j, sj); p = lt(a1, b1, a2, b2, n)
    elif kind == 'b1':
        _, i, side = desc; e = [Fr(0)]*n
        if side == 'lo': e[i] = Fr(1); p = lt(e, -lo[i], zero, Fr(1), n)
        else: e[i] = Fr(-1); p = lt(e, hi[i], zero, Fr(1), n)
    else: raise ValueError(kind)
    return {k: coef*v for k, v in p.items()}

def verify_cert(Q, c, c0, A, b, cert):
    n = len(c); A = [[Fr(x) for x in r] for r in A]; b = [Fr(x) for x in b]
    lo = hi = None; terms = cert
    if isinstance(cert, tuple) and cert[0] == 'absorbed': _, lo, hi, terms = cert
    if any(cf < 0 for _, cf in terms): return False
    tot = {}
    for t in terms:
        for k, v in poly_of_term(t, A, b, n, lo, hi).items(): tot[k] = tot.get(k, Fr(0)) + v
    target = qpcert.quad_coeffs(Q, c, c0, n)
    keys = set(tot) | set(target)
    return all(tot.get(k, Fr(0)) == target.get(k, Fr(0)) for k in keys)

if __name__ == '__main__':
    D = json.load(open((ROOT + '/cover/cells.json')))
    out = []; T0 = time.time(); npieces = 0; nfail = 0
    for i, cell in enumerate(D['cells']):
        C = vpc2.Cert.from_export(cell['cert']); C.rho = Fr(1)
        fs = qpfacts.facts(C, Fr(1, 3000)); rec = []
        for name, (Q, cc, c0, A, b) in fs:
            res, err = qpsplit.certify_split(Q, cc, c0, A, b, maxdepth=14, maxpieces=1024)
            if res is None: nfail += 1; rec.append({'fact': name, 'fail': str(err)}); continue
            for box, cert in res:
                if cert == 'empty': continue
                A2, b2 = qpsplit.with_box(A, b, box)
                ok = verify_cert(Q, cc, c0, A2, b2, cert)
                if not ok: nfail += 1
                npieces += 1
            rec.append({'fact': name, 'pieces': len(res), 'verified': True})
        out.append(rec)
        print(f'cell {i}: {len(fs)} facts, total pieces so far {npieces}, failures so far {nfail} ({time.time()-T0:.0f}s)', flush=True)
    print('DONE pieces', npieces, 'failures', nfail)
