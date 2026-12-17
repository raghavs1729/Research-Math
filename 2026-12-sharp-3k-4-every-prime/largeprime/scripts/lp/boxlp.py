"""Box LP: one certificate (test function + physical multipliers) valid for all (lam, mu) in a box
and all N in [N1, N2].  Leading order (R -> infinity).  Variables:
  yP = (ya, yb, yc, z0, zA, zB)  physical linear multipliers per unit N  (z's >= 0)
  yF = (Ps, Px, Pz, s4, s2x2, s2z2, x4, z4, x2z2, w)  coefficients of -T (Fourier test function)
Physical (t != 0):  ya*al + yb*be + yc*sg + z0 + zA*(1[sg>0] - 4*1[al>0]) + zB*(1[sg>0]-4*1[be>0])
                     - (s4*sg^2 + s2x2*sg*al + s2z2*sg*be + x4*al^2 + z4*be^2 + x2z2*al*be) >= 0
Fourier (k != 0):   Ps s^2 + Px x^2 + Pz z^2 + s4 s^4 + ... + w*w >= 0     on D_A u D_B, |w|<=sxz
Objective at (lam,mu,N):  N*(ya lam^2 + yb mu^2 + yc S^2) + N^2 z0 + N (zA+zB) W
   + Ps (N S - S^2) + Px (N lam - lam^2) + Pz (N mu - mu^2)
   - s4 S^4 - s2x2 S^2 lam^2 - s2z2 S^2 mu^2 - x4 lam^4 - z4 mu^4 - x2z2 lam^2 mu^2 + w (N lam mu - lam mu S) <= -margin
"""
import numpy as np, sys
from scipy.optimize import linprog
def uniq(v): return np.unique(np.round(np.array(v, dtype=float), 12))
lin = lambda a, b, n: list(np.linspace(a, b, n + 1))

def phys_points(l1, m1, Smax, g):
    ag = uniq(lin(0, 1, g)); P = set()
    for al in ag:
        for be in ag:
            lo = 0.0
            if al > 0: lo = max(lo, m1 + 2*al)
            if be > 0: lo = max(lo, l1 + 2*be)
            if lo > Smax + 1e-12: continue
            for sg in uniq(lin(lo, Smax, 2*g) + ([0.0] if (al == 0 and be == 0) else [])):
                P.add((sg, al, be))
    return np.array(sorted(P))

def four_points(l2, m2, g):
    xs = uniq(lin(0, l2, g)); zs = uniq(lin(0, m2, g) + lin(0, l2, g))
    ss = uniq(lin(0, m2 + 1, 2*g) + lin(0, l2 + 1, 2*g)); F = set()
    for s in ss:
        xmax = min(l2, m2 + 1 - s)
        if xmax >= -1e-12:
            for x in uniq([v for v in xs if v <= xmax + 1e-12] + [xmax]):
                for z in zs: F.add((s, x, z))
        zmax = min(m2, l2 + 1 - s)
        if zmax >= -1e-12:
            for z in uniq([v for v in zs if v <= zmax + 1e-12] + [zmax]):
                for x in xs: F.add((s, x, z))
    return np.array(sorted(F))

def box_certificate(l1, l2, m1, m2, N1=15.75, N2=230.0, g=10, margin=1e-3, nsamp=3):
    P = phys_points(l1, m1, l2 + m2 + 1, g)
    F = four_points(l2, m2, g)
    sg, al, be = P.T; s, x, z = F.T
    nv = 6 + 10
    # physical rows: coefficient vectors (we require row . v >= 0)
    i_s, i_a, i_b = (sg > 0)*1.0, (al > 0)*1.0, (be > 0)*1.0
    Rp = np.column_stack([al, be, sg, np.ones_like(sg), i_s - 4*i_a, i_s - 4*i_b,
                          0*sg, 0*sg, 0*sg, -sg**2, -sg*al, -sg*be, -al**2, -be**2, -al*be, 0*sg])
    # Fourier rows, w = +-sxz
    def frow(sgn):
        w = sgn*s*x*z
        return np.column_stack([0*s]*6 + [s**2, x**2, z**2, s**4, s**2*x**2, s**2*z**2, x**4, z**4, x**2*z**2, w])
    Rf = np.vstack([frow(1.0), frow(-1.0)])
    # objective rows at sample points (must be <= -margin)
    Ro = []
    for lam in np.linspace(l1, l2, nsamp):
        for mu in np.linspace(m1, m2, nsamp):
            if mu < lam - 1e-12: continue
            S = lam + mu + 1; W = 3*(mu - lam + 1)
            for N in (N1, N2):
                Ro.append([N*lam**2, N*mu**2, N*S**2, N**2, N*W, N*W,
                           N*S - S**2, N*lam - lam**2, N*mu - mu**2, -S**4, -S**2*lam**2, -S**2*mu**2,
                           -lam**4, -mu**4, -lam**2*mu**2, N*lam*mu - lam*mu*S])
    Ro = np.array(Ro)
    A_ub = np.vstack([-Rp, -Rf, Ro]); b_ub = np.concatenate([np.zeros(len(Rp) + len(Rf)), -margin*np.ones(len(Ro))])
    bounds = [(-1e3, 1e3)]*3 + [(0, 1e3)]*3 + [(-1e3, 1e3)]*10
    bounds[9] = (-1, -1)          # s4 coefficient of -T fixed to -1
    res = linprog(np.zeros(nv), A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
    return res

if __name__ == '__main__':
    l1, l2, m1, m2 = map(float, sys.argv[1:5])
    g = int(sys.argv[5]) if len(sys.argv) > 5 else 10
    res = box_certificate(l1, l2, m1, m2, g=g)
    print('box', l1, l2, m1, m2, 'certified' if res.status == 0 else 'NOT certified', res.status)
    if res.status == 0: print(np.round(res.x, 4))
