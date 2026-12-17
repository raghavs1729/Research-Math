import json, numpy as np, sys
from verify_cell import Cert, IDX
from fractions import Fraction as Fr
D = json.load(open(sys.argv[1])); cert = Cert(D['C'], D['CELL'])
def yfl(lam, mu, eps=1e-4): return np.array([float(v) for v in cert.y(Fr(lam), Fr(mu), dict(Px=Fr(1,10**4), Pz=Fr(1,10**4), z0=Fr(1,10**4)))])
def F3dmin(y, lam, mu, n=120):
    g = lambda k: y[IDX[k]]
    x = np.linspace(0, lam, n)[:, None, None]; z = np.linspace(0, mu, n)[None, :, None]; u = np.linspace(0, 1, n)[None, None, :]
    smax = np.maximum(mu + 1 - x, lam + 1 - z); s = u*smax
    F = (-s**4 + (g('Ps') + g('s2x2')*x**2 + g('s2z2')*z**2)*s**2 - abs(g('w'))*x*z*s
         + g('Px')*x**2 + g('Pz')*z**2 + g('x4')*x**4 + g('z4')*z**4 + g('x2z2')*x**2*z**2)
    i = np.unravel_index(F.argmin(), F.shape)
    return F.min(), (float(x[i[0],0,0]), float(z[0,i[1],0]), float(s[i])) 
for lam, mu in [(1,1),(1,1.15),(1.15,1.15),(1.15,1.3),(1.075,1.1)]:
    m, at = F3dmin(yfl(lam, mu), lam, mu)
    print((lam, mu), 'min F over own domain', f'{m:.3e}', 'at (x,z,s)=', tuple(round(v,4) for v in at))
