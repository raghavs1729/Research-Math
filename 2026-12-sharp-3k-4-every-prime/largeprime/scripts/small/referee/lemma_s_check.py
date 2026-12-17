"""Symbolic check of Lemma S (EFFECTIVE.md section 2) with the referee's own Poly class and the literal Lean
definitions: theta_L = (quartic unchanged; Ps,Px,Pz = R^2 Ps(mu) ...; w_L = R w(mu); ya,yb,yc = R y(lam,mu);
z0..zD = R^2 z(lam,mu)) with generic affine coefficient functions (all coefficients symbolic is not needed:
the identities are linear in theta, so it suffices to check them for each basis direction of theta)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rcore import Poly, KEYS, lean_fourier, lean_phys, lean_physBound, lean_objective, ZERO, ONE
from gmpy2 import mpq

SCALE = {'Ps': 2, 'Px': 2, 'Pz': 2, 'z0': 2, 'zA': 2, 'zB': 2, 'zD': 2, 'ya': 1, 'yb': 1, 'yc': 1, 'w': 1,
         's4': 0, 's2x2': 0, 's2z2': 0, 'x4': 0, 'z4': 0, 'x2z2': 0}


def main():
    # variables: R, s, x, z, w, sg, al, be, lam, mu, N, iS, iA, iB  (14)
    n = 14
    V = [Poly.var(i, n) for i in range(n)]
    R, s, x, z, w, sg, al, be, lam, mu, N, iS, iA, iB = V
    ok = True
    for k in KEYS:
        th = {kk: ZERO for kk in KEYS}
        th[k] = ONE                                   # scaled basis direction
        TL = {kk: (R ** SCALE[kk]) * th[kk] for kk in KEYS}
        # (1) Fourier: fourier(T_L; Rs, Rx, Rz, R^3 w) = R^4 * scaled form
        lhs = lean_fourier(TL, R * s, R * x, R * z, R ** 3 * w)
        rhs = (R ** 4) * lean_fourier(th, s, x, z, w)
        ok1 = (lhs - rhs).is_zero()
        # (2) phys and physBound (indicators kept symbolic; max(iA,iB) only matters through zD, check patterns)
        lhs = lean_phys(TL, R * sg, R * al, R * be)
        rhs = (R ** 2) * lean_phys(th, sg, al, be)
        ok2 = (lhs - rhs).is_zero()
        ok3 = True
        for (a_, b_) in ((0, 0), (1, 0), (0, 1), (1, 1)):
            for s_ in (0, 1):
                lhs = lean_physBound(TL, R * sg, R * al, R * be, s_, a_, b_)
                rhs = (R ** 2) * lean_physBound(th, sg, al, be, s_, a_, b_)
                ok3 &= (lhs - rhs).is_zero()
        # (3) objective(T_L; lam R, mu R, R - 3, N R) = R^4 * obj(lam, mu, delta = 1/R, N): check that the left side
        # is a polynomial in R of degree <= 4 times ... and compare with EFFECTIVE.md's closed form
        lhs = lean_objective(TL, lam * R, mu * R, R - 3, N * R)
        dlt = None
        # EFFECTIVE.md S(3), multiplied by R^4 (delta = 1/R, rho = 1 - 3/R, S = lam + mu + rho):
        # obj*R^4 = N R [ya(l^2 R^3 - l R^2)... ] -- build directly in R
        S_R = (lam + mu + 1) * R - 3                    # = R*S
        phi = lambda T, a, b, c: lean_phys(T, a, b, c)
        q4 = lambda T, S, a, b: (T['s4'] * S ** 4 + T['s2x2'] * S ** 2 * a ** 2 + T['s2z2'] * S ** 2 * b ** 2
                                 + T['x4'] * a ** 4 + T['z4'] * b ** 4 + T['x2z2'] * a ** 2 * b ** 2)
        lR, mR = lam * R, mu * R
        rhs = ((N * R) * (th['ya'] * R * (lR ** 2 - lR) + th['yb'] * R * (mR ** 2 - mR) + th['yc'] * R * (S_R ** 2 - S_R)
                          + th['z0'] * R ** 2 * (N * R - 1)
                          + (th['zA'] + th['zB'] + th['zD']) * R ** 2 * (3 * (mR - lR + R - 3) + 3))
               + th['Ps'] * R ** 2 * (N * R * S_R - S_R ** 2) + th['Px'] * R ** 2 * (N * R * lR - lR ** 2)
               + th['Pz'] * R ** 2 * (N * R * mR - mR ** 2)
               + N * R * phi(th, S_R, lR, mR) - q4(th, S_R, lR, mR) + th['w'] * R * (N * R * lR * mR - lR * mR * S_R))
        ok4 = (lhs - rhs).is_zero()
        # and every monomial of lhs has R-degree <= 4 (so lhs / R^4 is a polynomial in delta = 1/R)
        ok5 = all(e[0] <= 4 for e in lhs.t)
        print(f'{k:5s}: fourier {ok1}  phys {ok2}  physBound {ok3}  objective {ok4}  R-degree<=4 {ok5}')
        ok &= ok1 and ok2 and ok3 and ok4 and ok5
    print('LEMMA S', 'PASS' if ok else 'FAIL')
    return ok


if __name__ == '__main__':
    main()
