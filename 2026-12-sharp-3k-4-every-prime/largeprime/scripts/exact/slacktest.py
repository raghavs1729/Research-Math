import json, numpy as np, sys
from fractions import Fraction as Fr
from verify_cell import Cert, IDX, objective_poly
from bern import certify_nonneg
D = json.load(open(sys.argv[1])); cert = Cert(D['C'], D['CELL'])
l1, l2, v1, v2 = [Fr(c).limit_denominator(10**9) for c in D['cell']]
slack = dict(Ps=Fr(2, 100), Px=Fr(1, 1000), Pz=Fr(1, 1000), z0=Fr(1, 1000))
for N in (Fr(63, 4), Fr(230)):
    obj = objective_poly(cert, slack, N, l1, l2, v1, v2)
    print('(O) N =', N, 'objective<0:', certify_nonneg({k: -v for k, v in obj.items()}, l1, l2, v1, v2, strict=True), flush=True)
def yfl(lam, mu): return np.array([float(v) for v in cert.y(Fr(lam), Fr(mu), slack)])
def F3dmin(y, lam, mu, n=140):
    g = lambda k: y[IDX[k]]
    x = np.linspace(0, lam, n)[:, None, None]; z = np.linspace(0, mu, n)[None, :, None]; u = np.linspace(0, 1, n)[None, None, :]
    s = u*np.maximum(mu + 1 - x, lam + 1 - z)
    F = (-s**4 + (g('Ps') + g('s2x2')*x**2 + g('s2z2')*z**2)*s**2 - abs(g('w'))*x*z*s
         + g('Px')*x**2 + g('Pz')*z**2 + g('x4')*x**4 + g('z4')*z**4 + g('x2z2')*x**2*z**2)
    F = F + 0*s; F[0, 0, 0] = 1.0     # ignore the origin (F = 0 there)
    return F.min()
def Pmin(y, lam, mu, n=120):
    g = lambda k: y[IDX[k]]; S = lam + mu + 1; out = []
    al = np.linspace(0, 1, n)[:, None, None]; be = np.linspace(0, 1, n)[None, :, None]; t = np.linspace(0, 1, n)[None, None, :]
    for IA, IB in [(1, 1), (1, 0), (0, 1), (0, 0)]:
        a = al if IA else 0*al; b = be if IB else 0*be
        lo = np.maximum(np.where(IA, mu + 2*a, 0), np.where(IB, lam + 2*b, 0)); sg = lo + t*(S - lo)
        ID = max(IA, IB)
        G = (g('ya')*a + g('yb')*b + g('yc')*sg + g('z0') + g('zA')*(1 - 4*IA) + g('zB')*(1 - 4*IB) + g('zD')*(1 - 4*ID)
             - (-sg**2 + g('s2x2')*sg*a + g('s2z2')*sg*b + g('x4')*a**2 + g('z4')*b**2 + g('x2z2')*a*b))
        out.append(np.where(lo <= S, G, np.inf).min())
    return min(out)
for lam, mu in [(1,1),(1,1.15),(1.15,1.15),(1.15,1.3),(1.075,1.15)]:
    y = yfl(lam, mu); print((lam, mu), 'min F (own domain, excl. origin)', f'{F3dmin(y, lam, mu):.3e}', ' min physical', f'{Pmin(y, lam, mu):.3e}', flush=True)
