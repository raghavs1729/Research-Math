"""Final exact check of a cover file: (1) the certified grid cells cover the region
Omega = {1 <= lam <= mu <= min(2 lam, 3)}; (2) every certified cell passes the exact checks (vpc2.verify_export).
Usage: python3 final_check.py cover.json [d0_num d0_den]"""
from fractions import Fraction as Fr
import json, sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vpc2

def clip(poly, a, b, c):
    """keep the part of polygon with a*lam + b*mu + c >= 0 (exact)"""
    out = []
    for i in range(len(poly)):
        P, Q = poly[i], poly[(i + 1) % len(poly)]
        fP, fQ = a*P[0] + b*P[1] + c, a*Q[0] + b*Q[1] + c
        if fP >= 0: out.append(P)
        if (fP >= 0) != (fQ >= 0):
            t = fP/(fP - fQ); out.append((P[0] + t*(Q[0] - P[0]), P[1] + t*(Q[1] - P[1])))
    return out
def area(poly):
    return abs(sum(poly[i][0]*poly[(i+1) % len(poly)][1] - poly[(i+1) % len(poly)][0]*poly[i][1] for i in range(len(poly))))/2 if len(poly) >= 3 else Fr(0)
def omega_area(a1, a2, b1, b2):
    poly = [(a1, b1), (a2, b1), (a2, b2), (a1, b2)]
    for (a, b, c) in ((1, 0, -1), (-1, 1, 0), (2, -1, 0), (0, -1, 3)):   # lam>=1, mu>=lam, mu<=2lam, mu<=3
        poly = clip(poly, Fr(a), Fr(b), Fr(c))
        if not poly: return Fr(0)
    return area(poly)

def main(fn, d0):
    D = json.load(open(fn)); done = D['done'] if 'done' in D else D['cells']
    cells = [tuple(Fr(x).limit_denominator(10**9) if isinstance(x, float) else Fr(x) for x in r['grid_cell']) for r in done]
    # (1) coverage: elementary rectangles of the breakpoint grid
    xs = sorted({c[0] for c in cells} | {c[1] for c in cells} | {Fr(1), Fr(3)})
    ys = sorted({c[2] for c in cells} | {c[3] for c in cells} | {Fr(1), Fr(3)})
    uncovered = []
    for i in range(len(xs) - 1):
        for j in range(len(ys) - 1):
            a1, a2, b1, b2 = xs[i], xs[i+1], ys[j], ys[j+1]
            if omega_area(a1, a2, b1, b2) == 0: continue
            if not any(c[0] <= a1 and a2 <= c[1] and c[2] <= b1 and b2 <= c[3] for c in cells): uncovered.append((a1, a2, b1, b2))
    print(f'cells: {len(cells)}; elementary rectangles meeting Omega uncovered: {len(uncovered)}', flush=True)
    for u in uncovered[:10]: print('  uncovered', [str(x) for x in u])
    # eff box must contain grid cell /\ Omega: recompute and compare with the certificate's own cell
    bad_eff = []
    for r, c in zip(done, cells):
        l1, l2, m1, m2 = c
        l2e = min(l2, m2); m1e = max(m1, l1); m2e = min(m2, 2*l2, Fr(3)); l1e = max(l1, m1e/2)
        cc = [Fr(x) for x in r['cert']['cell']]
        if not (cc[0] <= l1e and l2e <= cc[1] and cc[2] <= m1e and m2e <= cc[3]): bad_eff.append(c)
    print(f'certificate boxes not containing cell /\\ Omega: {len(bad_eff)}', flush=True)
    # (2) exact re-verification
    allok = True; t0 = time.time(); stats = []
    for k, r in enumerate(done):
        C, F, P, O = vpc2.verify_export(r['cert'], d0)
        ok = bool(F.get('F_ok') and P.get('P_ok') and O.get('O_ok'))
        allok &= ok
        nb = sum(v[1] for kk, v in F.items() if kk.startswith(('bdry', 'inner_z')) and isinstance(v, tuple) and v[0] and isinstance(v[1], int))
        stats.append((r['grid_cell'], ok, nb, float(min(P[x] for x in ('P0', 'PS', 'PA', 'PB', 'PAB')))))
        if not ok: print('  FAIL', r['grid_cell'], {kk: (v[0] if isinstance(v, tuple) else v) for kk, v in F.items()},
                         {kk: float(v) for kk, v in P.items() if kk != 'witness' and not isinstance(v, bool)}, O, flush=True)
    print(f'exact re-verification: all ok = {allok}; {len(done)} cells; {time.time()-t0:.0f}s; Bernstein boxes (F) total = {sum(s[2] for s in stats)}')
    return allok and not uncovered and not bad_eff

if __name__ == '__main__':
    d0 = Fr(int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else Fr(1, 3000)
    print('RESULT', main(sys.argv[1], d0))
