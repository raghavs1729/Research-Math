"""
Exact-rational (fractions.Fraction) transcription of the Lean checker `mainCheck4`
(lowdensity/LowDensity/Certificate{,2,3,4}.lean), used at a FIXED point
(u, t, w) = (1/a, b/a, 1 - (r+3)/a) with only z ranging over an interval [zl, zh].

Every function below mirrors the Lean definition of the same name line by line, including Lean's
convention x / 0 = 0 on ℚ (`qdiv`) and the short-circuit order of `&&` / `||`.  The Lean file
LowDensity/SmallExcess/FourierCheck.lean evaluates exactly the same expressions in the kernel.
"""
from fractions import Fraction as F


def qdiv(x, y):
    """Lean's division on ℚ: x / 0 = 0."""
    return F(0) if y == 0 else F(x) / F(y)


# --- Certificate.lean -------------------------------------------------------------------------
def slopeHi(ul, wl, yl):
    return 1 + qdiv(1 - wl - 2 * ul, yl - ul)


def icptHi(ul, wh, yh, vh):
    return vh - ul * (1 + qdiv(1 - wh - 2 * ul, yh - ul))


def icptOK(ul, uh, wh, yh):
    return 0 <= yh * (yh + 1 - wh) - 3 * ul * yh - 3 * uh * (yh - ul)


def stepHi(g, bg, d0, n):
    return g * n + qdiv(bg, d0)


def dnQ(q):
    return 8 - 8 * (q * q) + q * q * (q * q)


def kcQ(q):
    return qdiv(8, q * q * (q * q)) - qdiv(8, q * q) + 1


def pos0(a):
    return a if 0 <= a else F(0)


# --- Certificate2.lean ------------------------------------------------------------------------
def mQ(t):
    x = 1 + qdiv((t - 1) * (t - 1), t * t + 2 * (t - 1))
    return x if F(17, 16) <= x else F(17, 16)


# --- Certificate3.lean (degree 4 with the (1 - tau) bonus) -----------------------------------
def fin3b(W, H, den, K, clo, bon, nhi, nlo):
    if not (0 < W and W < H and 0 < den and 0 < K and nlo <= 1):
        return False
    v = 1 - qdiv(8 * (bon * ((1 - clo) * (1 - clo))), den)
    lhs = H * (nhi + qdiv(1 - nlo, K * K))
    rhs = 1 + qdiv(pos0(v * H - W) * pos0(v * H - W), W * (H - W))
    return lhs < rhs


def fin0pp(xh, jh, cLh, cJh, d0, clo, bon, qh, nhi, nlo):
    if not (0 <= cLh and 0 <= cJh):
        return False
    g = xh * jh
    bg = xh * cJh + cLh
    W = stepHi(g, bg, d0, stepHi(g, bg, d0, xh * xh + qdiv((xh + 1) * cLh, d0)))
    H = stepHi(g, bg, d0, stepHi(g, bg, d0, stepHi(g, bg, d0, stepHi(g, bg, d0, F(1)))))
    return fin3b(W, H, dnQ(qh), kcQ(qh), clo, bon, nhi, nlo)


# --- Certificate4.lean (degree 3) ---------------------------------------------------------------
def fin3d(W, H, den, K, clo, bon, nulo, nhi, nlo):
    if not (0 < W and W < H and 0 < den and 0 < K and nlo <= 1):
        return False
    v = 1 - qdiv(4 * (bon * (1 - clo) * (1 - nulo)), den)
    lhs = H * (nhi + qdiv(1 - nlo, K * K))
    rhs = 1 + qdiv(pos0(v * H - W) * pos0(v * H - W), W * (H - W))
    return lhs < rhs


def fin0d(xh, jh, cLh, cJh, d0, clo, bon, nulo, qh, nhi, nlo):
    if not (0 <= cLh and 0 <= cJh):
        return False
    g = xh * jh
    bg = xh * cJh + cLh
    W = stepHi(g, bg, d0, xh * xh + qdiv((xh + 1) * cLh, d0))
    H = stepHi(g, bg, d0, stepHi(g, bg, d0, stepHi(g, bg, d0, F(1))))
    return fin3d(W, H, 4 - 3 * (qh * qh), qdiv(4, qh * qh * qh) - qdiv(3, qh), clo, bon, nulo,
                 nhi, nlo)


def mainCheck4(K, qh, ul, uh, tl, th, wl, wh, zl, zh, yl, yh, vl, vh, why=None):
    """Lean `mainCheck4`.  If `why` is a list, the deciding branch is appended to it."""
    if not (0 <= ul and uh < 1 and 1 <= tl and wh < 1 and 0 < zl and 0 <= wl):
        return False
    sh = 2 + th - wl - 3 * ul
    if zl * tl > sh * sh:
        if why is not None: why.append('void')
        return True
    num = (yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)
    if not (0 <= yl - 3 * uh and 0 <= num and icptOK(ul, uh, wh, yh) and icptOK(ul, uh, wh, vh)):
        return False
    clo = qdiv(num, sh * sh)
    if 1 < clo:
        if why is not None: why.append('c>1')
        return True
    xh = slopeHi(ul, wl, yl); jh = slopeHi(ul, wl, vl)
    cLh = icptHi(ul, wh, yh, vh); cJh = icptHi(ul, wh, vh, yh)
    d0 = yl * zl
    nhi = qdiv(yh * zh, K * (1 - wh)); nlo = qdiv(yl * zl, K * (1 - wl))
    bon = 1 - qdiv(1, zh)
    if fin0pp(xh, jh, cLh, cJh, d0, clo, bon, qh, nhi, nlo):
        if why is not None: why.append('deg4')
        return True
    if fin0d(xh, jh, cLh, cJh, d0, clo, bon, qdiv(vl, sh), qh, nhi, nlo):
        if why is not None: why.append('deg3')
        return True
    return False


# --- the fixed-point checker of FourierCheck.lean ---------------------------------------------
def point(r, a, b):
    u = F(1, a); t = F(b, a); w = 1 - F(r + 3, a)
    return u, t, w


def qFullQ(u, t, w):
    return 1 - qdiv(mQ(t), 2 + t - w - 3 * u)


def qBasicQ(u, t, w):
    return 1 - qdiv(1, 2 + t - w - 3 * u)


def ptCheck(K, q, u, t, w, side, zl, zh, why=None):
    """Lean `ptCheck`: `side = True` is (Y, V) = (B, A), i.e. (y, v) = (t, 1)."""
    if side:
        return mainCheck4(K, q, u, u, t, t, w, w, zl, zh, t, t, F(1), F(1), why)
    return mainCheck4(K, q, u, u, t, t, w, w, zl, zh, F(1), F(1), t, t, why)


def ptCover(K, q, u, t, w, side, zmax, zl, zs):
    """Lean `ptCover`: consecutive boxes [zl, z1], [z1, z2], ... and finally zmax < last."""
    for zh in zs:
        if not ptCheck(K, q, u, t, w, side, zl, zh):
            return False
        zl = zh
    return zmax < zl
