"""
Generate, for each line (r, a, b, T), a z-cover certificate checked by `leancheck.ptCover` (the exact
mirror of the Lean kernel checker), for both sides.

  K   = T / (r + 3)                        (so K (r + 3) = T)
  q   = qFull at (1/a, b/a, 1-(r+3)/a)     (r >= 1, as in Extremal.dense_lt4_of_one_le)
      = qBasic                             (r  = 0, as in Extremal.dense_lt_zero)
  z0  = 2 - 1/a,   zmax = sig^2 / t = s^2 / (a b)

Breakpoints are dyadic rationals k / 2^m (m <= MAXM), chosen greedily (largest passing box).
Also computes the exact point threshold sup_z T(z) (float scan + golden refinement) for the report.

usage: python3 gen.py "r a b T" ["r a b T" ...]   -> writes certs/<r>_<a>_<b>.json
"""
import sys, json, math, os
from fractions import Fraction as F
from leancheck import point, qFullQ, qBasicQ, ptCheck, ptCover

HERE = os.path.dirname(os.path.abspath(__file__))
MAXM = 16


def setup(r, a, b, T):
    u, t, w = point(r, a, b)
    q = qBasicQ(u, t, w) if r == 0 else qFullQ(u, t, w)
    K = F(T, r + 3)
    s = a + b + r
    z0 = 2 - F(1, a)
    zmax = F(s * s, a * b)
    return u, t, w, q, K, z0, zmax


def snap_down(x, m):
    """largest k/2^m <= x."""
    return F(math.floor(x * 2 ** m), 2 ** m)


def greedy(r, a, b, T, side):
    u, t, w, q, K, z0, zmax = setup(r, a, b, T)
    ok = lambda zl, zh: ptCheck(K, q, u, t, w, side, zl, zh)
    zs = []
    zl = z0
    while zl <= zmax:
        # exponential search for a passing width, on dyadic grid 2^-m
        best = None
        for m in range(2, MAXM + 1):
            step = F(1, 2 ** m)
            zh = snap_down(zl, m) + step
            while zh <= zl:
                zh += step
            if ok(zl, zh):
                # grow: largest multiple of step that passes (doubling then bisection)
                lo = zh
                k = 1
                while True:
                    cand = lo + k * step
                    if ok(zl, cand) and cand <= zmax + 1:
                        lo = cand; k *= 2
                    else:
                        break
                # bisection between lo and lo + k*step
                hi = lo + k * step
                while hi - lo > step:
                    mid = snap_down((lo + hi) / 2, m)
                    if mid <= lo: break
                    if ok(zl, mid): lo = mid
                    else: hi = mid
                best = lo
                break
        if best is None:
            return None, zl
        zs.append(best)
        zl = best
    assert ptCover(K, q, u, t, w, side, zmax, z0, zs)
    return zs, None


# ---- exact point threshold (for the report) ---------------------------------------------------
def T_point(r, a, b, side, z, q):
    """threshold p > T(z) refutes, at the exact point (floats, Lean formulas)."""
    nY, nV = (b, a) if side else (a, b)
    s = a + b + r
    be = 1 + (r + 1) / (nY - 1); al = 1 + (r + 1) / (nV - 1)
    d = z * nY; m = z * nV
    c0 = be * (s - al * nV) + s - be * nY
    E = be * (be * d + (s - be * nY)) + (s - be * nY)
    G = lambda n: al * be * n + c0
    W3 = G(E); W4 = G(W3); H3 = G(G(G(d))); H4 = G(H3)
    K4 = 8 / q ** 4 - 8 / q ** 2 + 1
    K3 = 4 / q ** 3 - 3 / q
    c = (s + (nY - 3) * (m - 1) + 2 * nV * (nV - 1)) / (s * s)
    if c > 1: return 0.0
    tau = nY / d; nu = nV / s
    v4 = 1 - 8 / (q ** 4 * K4) * ((1 - tau) * (1 - c) ** 2)
    v3 = 1 - 4 / (q ** 3 * K3) * ((1 - tau) * (1 - c) * (1 - nu))
    best = math.inf
    for v, W, H, K in ((v4, W4, H4, K4), (v3, W3, H3, K3)):
        if not (W < H): continue
        lhs = 1 + max(0, v * H - W) ** 2 / (W * (H - W))
        den = lhs - H / (d * K ** 2)
        if den > 0:
            best = min(best, H * (1 - 1 / K ** 2) / den)
    return best


def sup_T(r, a, b):
    u, t, w = point(r, a, b)
    q = float(qBasicQ(u, t, w) if r == 0 else qFullQ(u, t, w))
    s = a + b + r
    z0 = 2 - 1 / a; zmax = s * s / (a * b)
    out = {}
    for side in (True, False):
        N = 20000
        zz = [z0 + (zmax - z0) * i / N for i in range(N + 1)]
        vals = [T_point(r, a, b, side, z, q) for z in zz]
        i = max(range(N + 1), key=lambda k: vals[k])
        # golden-section refine around the grid max
        lo = zz[max(i - 1, 0)]; hi = zz[min(i + 1, N)]
        f = lambda z: T_point(r, a, b, side, z, q)
        g = (math.sqrt(5) - 1) / 2
        for _ in range(100):
            m1 = hi - g * (hi - lo); m2 = lo + g * (hi - lo)
            if f(m1) < f(m2): lo = m1
            else: hi = m2
        zbest = (lo + hi) / 2
        out[side] = (max(f(zbest), vals[i]), zbest)
    return out


def main():
    os.makedirs(os.path.join(HERE, 'certs'), exist_ok=True)
    for line in sys.argv[1:]:
        r, a, b, T = map(int, line.split())
        sup = sup_T(r, a, b)
        res = {'r': r, 'a': a, 'b': b, 'T': T,
               'supT': {('true' if k else 'false'): v[0] for k, v in sup.items()},
               'zstar': {('true' if k else 'false'): v[1] for k, v in sup.items()}}
        u, t, w, q, K, z0, zmax = setup(r, a, b, T)
        res['q'] = str(q); res['K'] = str(K); res['z0'] = str(z0); res['zmax'] = str(zmax)
        good = True
        for side in (True, False):
            zs, bad = greedy(r, a, b, T, side)
            key = 'true' if side else 'false'
            if zs is None:
                res['fail_' + key] = str(bad); good = False
                print(f"{r} {a} {b} T={T} side={key}: FAIL at z={float(bad):.6f}"
                      f"  (sup T={sup[side][0]:.2f} at z={sup[side][1]:.4f})")
            else:
                res['zs_' + key] = [str(z) for z in zs]
                print(f"{r} {a} {b} T={T} side={key}: {len(zs)} boxes"
                      f"  (sup T={sup[side][0]:.2f} at z={sup[side][1]:.4f})")
        res['ok'] = good
        with open(os.path.join(HERE, 'certs', f'{r}_{a}_{b}.json'), 'w') as fh:
            json.dump(res, fh, indent=1)


if __name__ == '__main__':
    main()
