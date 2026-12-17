import json, numpy as np, sys
from verify_cell import Cert, IDX
from fractions import Fraction as Fr
D = json.load(open(sys.argv[1])); cert = Cert(D['C'], D['CELL'])
def yfl(lam, mu): return np.array([float(v) for v in cert.y(Fr(lam), Fr(mu), dict(Px=Fr(1,10**4), Pz=Fr(1,10**4), z0=Fr(1,10**4)))])
def fourier_min(y, lmax, mmax, n=200):
    g = lambda k: y[IDX[k]]
    x = np.linspace(0, lmax, n)[:, None]; z = np.linspace(0, mmax, n)[None, :]
    B = g('Ps') + g('s2x2')*x**2 + g('s2z2')*z**2; C = abs(g('w'))*x*z
    E = g('Px')*x**2 + g('Pz')*z**2 + g('x4')*x**4 + g('z4')*z**4 + g('x2z2')*x**2*z**2
    F = lambda s: -s**4 + B*s**2 - C*s + E
    out = {}
    for name, s in [('sB', mmax + 1 - x + 0*z), ('sA', lmax + 1 - z + 0*x)]: out[name] = F(s).min()
    out['E'] = E.min(); Q = 10*B*E - 3*C**2; out['F3'] = np.where(B > 0, Q, 1).min()
    return out
for (lam, mu, lmax, mmax) in [(1, 1, 1, 1), (1, 1, 1.01, 1.02), (1, 1, 1.02, 1.04), (1, 1, 1.075, 1.15), (1.15, 1.3, 1.15, 1.3)]:
    print((lam, mu), 'domain', (lmax, mmax), {k: f'{v:.3e}' for k, v in fourier_min(yfl(lam, mu), lmax, mmax).items()})
