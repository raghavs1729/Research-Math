import numpy as np, json, sys
from boxlp import box_certificate, phys_points, four_points
def check(b, y, gf=40, gp=40):
    l1, l2, m1, m2 = b
    ya, yb, yc, z0, zA, zB, Ps, Px, Pz, s4, s2x2, s2z2, x4, z4, x2z2, w = y
    F = four_points(l2, m2, gf); s, x, z = F.T
    fv = Ps*s**2 + Px*x**2 + Pz*z**2 + s4*s**4 + s2x2*s**2*x**2 + s2z2*s**2*z**2 + x4*x**4 + z4*z**4 + x2z2*x**2*z**2 - abs(w)*s*x*z
    P = phys_points(l1, m1, l2 + m2 + 1, gp); sg, al, be = P.T
    i_s, i_a, i_b = (sg > 0)*1.0, (al > 0)*1.0, (be > 0)*1.0
    pv = ya*al + yb*be + yc*sg + z0 + zA*(i_s - 4*i_a) + zB*(i_s - 4*i_b) - (s4*sg**2 + s2x2*sg*al + s2z2*sg*be + x4*al**2 + z4*be**2 + x2z2*al*be)
    # worst objective over a fine (lam, mu) sample and N in {15.75, 230}
    worst = -1e9
    for lam in np.linspace(l1, l2, 9):
        for mu in np.linspace(m1, m2, 9):
            if mu < lam - 1e-12: continue
            S = lam + mu + 1; W = 3*(mu - lam + 1)
            for N in (15.75, 230.0):
                o = (N*(ya*lam**2 + yb*mu**2 + yc*S**2) + N**2*z0 + N*(zA+zB)*W + Ps*(N*S - S**2) + Px*(N*lam - lam**2)
                     + Pz*(N*mu - mu**2) - s4*S**4 - s2x2*S**2*lam**2 - s2z2*S**2*mu**2 - x4*lam**4 - z4*mu**4
                     - x2z2*lam**2*mu**2 + w*(N*lam*mu - lam*mu*S))
                worst = max(worst, o)
    # repair: raise Ps by the needed amount eps (so fv + eps s^2 >= 0 where violated); cost eps*(N S - S^2)
    sneg = np.where(fv < 0)[0]
    eps = max([(-fv[i]) / max(s[i]**2, 1e-12) for i in sneg], default=0.0)
    return fv.min(), pv.min(), worst, eps
if __name__ == '__main__':
    G = int(sys.argv[1])
    data = json.load(open(f'cover_g{G}.json'))
    bad = 0
    for b in data['done'][:int(sys.argv[2]) if len(sys.argv) > 2 else None]:
        b = tuple(b)
        r = box_certificate(*b, g=G, nsamp=3)
        fmin, pmin, worst, eps = check(b, r.x)
        print(np.round(b, 4), f'Fmin={fmin:.2e} Pmin={pmin:.2e} worstObj={worst:.3e} epsPs={eps:.2e}', flush=True)
