import sys
sys.path.insert(0, '.')
from cert import build, bern_2d
from fractions import Fraction as F
from math import comb

Pc, co = build(F(1,50))

def q(f):
    f = F(f)
    if f.denominator == 1:
        return f"({f.numerator}:ℝ)"
    return f"({f.numerator}/{f.denominator}:ℝ)"

def pw(base, k):
    if k == 0: return None
    if k == 1: return base
    return f"{base}^{k}"

def atoms(x0, x1, z0, z1):
    ax0 = "x" if x0 == 0 else f"(x - {q(x0)})"
    ax1 = f"({q(x1)} - x)"
    az0 = "z" if z0 == 0 else f"(z - {q(z0)})"
    az1 = f"({q(z1)} - z)"
    return ax0, ax1, az0, az1

def nested(x0, x1, z0, z1):
    B = bern_2d(co, x0, x1, z0, z1)
    dx = x1 - x0; dz = z1 - z0
    ax0, ax1, az0, az1 = atoms(x0, x1, z0, z1)
    outer = []
    for i in range(5):
        inner = []
        for j in range(5):
            g = B[i][j]*comb(4,i)*comb(4,j)/(dx**4*dz**4)
            assert g >= 0
            if g == 0: continue
            parts = [q(g)] + [p for p in (pw(az0, j), pw(az1, 4-j)) if p]
            inner.append(" * ".join(parts))
        if not inner: continue
        xs = [p for p in (pw(ax0, i), pw(ax1, 4-i)) if p]
        outer.append(" * ".join(xs) + " *\n        (" + " +\n          ".join(inner) + ")")
    return " +\n      ".join(outer)

def tree(x0, x1, z0, z1):
    B = bern_2d(co, x0, x1, z0, z1)
    m = min(min(r) for r in B)
    if m >= 0:
        return ('leaf', x0, x1, z0, z1)
    xm = (x0+x1)/2; zm = (z0+z1)/2
    ch = []
    for (a, b) in ((x0, xm), (xm, x1)):
        for (c, e) in ((z0, zm), (zm, z1)):
            ch.append(tree(a, b, c, e))
    return ('node', x0, x1, z0, z1, ch)

out = []
nleaves = [0]
def hyps(x0, x1, z0, z1):
    return f"(h0 : {q(x0)} ≤ x) (h1 : x ≤ {q(x1)})\n    (h2 : {q(z0)} ≤ z) (h3 : z ≤ {q(z1)}) : 0 ≤ polyMarginPc x z := by"

def fr(f):
    f = F(f)
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"

def doc(x0, x1, z0, z1, leaf):
    how = "nonnegative Bernstein coefficients" if leaf else "split into four quarters"
    return f"/-- `P_c ≥ 0` on `[{fr(x0)}, {fr(x1)}] × [{fr(z0)}, {fr(z1)}]` ({how}). -/"

def emit(t, path):
    name = f"polyMarginPc_nonneg_{path}"
    if t[0] == 'leaf':
        _, x0, x1, z0, z1 = t
        nleaves[0] += 1
        ax0, ax1, az0, az1 = atoms(x0, x1, z0, z1)
        L = []
        L.append(doc(x0, x1, z0, z1, True))
        L.append(f"theorem {name} (x z : ℝ) {hyps(x0,x1,z0,z1)}")
        L.append(f"  have a0 : 0 ≤ {ax0} := by linarith")
        L.append(f"  have a1 : 0 ≤ {ax1} := by linarith")
        L.append(f"  have a2 : 0 ≤ {az0} := by linarith")
        L.append(f"  have a3 : 0 ≤ {az1} := by linarith")
        L.append(f"  have e : polyMarginPc x z =")
        L.append(f"      " + nested(x0, x1, z0, z1) + " := by")
        L.append(f"    unfold polyMarginPc; ring")
        L.append(f"  rw [e]; positivity")
        out.append("\n".join(L))
        return
    _, x0, x1, z0, z1, ch = t
    for k, c in enumerate(ch):
        emit(c, path + str(k))
    xm = (x0+x1)/2; zm = (z0+z1)/2
    L = []
    L.append(doc(x0, x1, z0, z1, False))
    L.append(f"theorem {name} (x z : ℝ) {hyps(x0,x1,z0,z1)}")
    L.append(f"  rcases le_total x {q(xm)} with hx | hx <;> rcases le_total z {q(zm)} with hz | hz")
    L.append(f"  · exact polyMarginPc_nonneg_{path}0 x z h0 hx h2 hz")
    L.append(f"  · exact polyMarginPc_nonneg_{path}1 x z h0 hx hz h3")
    L.append(f"  · exact polyMarginPc_nonneg_{path}2 x z hx h1 h2 hz")
    L.append(f"  · exact polyMarginPc_nonneg_{path}3 x z hx h1 hz h3")
    out.append("\n".join(L))

t = tree(F(0), F(1), F(0), F(1))
emit(t, "r")
print("leaves", nleaves[0], file=sys.stderr)
open('cert_lemmas.lean.txt', 'w').write("\n\n".join(out) + "\n")
