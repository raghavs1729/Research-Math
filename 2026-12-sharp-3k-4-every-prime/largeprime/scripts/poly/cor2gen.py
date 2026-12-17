import sympy as sp
a,b,r,R,x,y,d = sp.symbols('a b r R x y d')
s = a+b+r
lam = s**2 - 2*a**2 - 2*b**2 + 2*(a-3)/3*(s**2 - s) + 10*(a-3)/3*(a**2 - a + b**2 - b) - (a-3)**2/3*(b - a + r + 1) + 2*s*(a+b) - 4*a**2 - 4*b**2 - 3*(a-b)**2
K = lam + sp.Rational(13,2)*a*b**2 - (sp.Rational(9,2) - sp.Rational(1,50))*b**2*s
Q = s**4 + 2*s**2*(a**2+b**2) - 6*(a**4+b**4) - 3*(a**2-b**2)**2 + sp.Rational(13,2)*a*b**2*s - sp.Rational(9,2)*b**2*s**2
F = sp.Rational(63,4)*R*K - (Q + sp.Rational(1,50)*b**2*s**2)
sub = {a: R*(1+x), b: R*(1+y), r: R-3}
Kx = sp.expand(K.subs(sub))
Fx = sp.expand(F.subs(sub))

def split_by_R(expr, top):
    # expr = sum_m c_m(x,y) R^(top-m); return dict m -> c_m
    p = sp.Poly(expr, R)
    out = {}
    for (e,), c in p.terms():
        m = top - e
        assert 0 <= m
        out[m] = sp.expand(c)
    return out

def lean_poly(expr, vars_=(x,y,d)):
    p = sp.Poly(sp.expand(expr), *vars_)
    terms = []
    for mon, c in sorted(p.terms(), key=lambda t: (sum(t[0]), t[0])):
        c = sp.Rational(c)
        mstr = []
        for v, e in zip(vars_, mon):
            if e == 1: mstr.append(str(v))
            elif e > 1: mstr.append(f"{v}^{e}")
        num = abs(c)
        cstr = (f"{num.p}" if num.q == 1 else f"{num.p}/{num.q}")
        if mstr:
            t = (cstr + " * " if num != 1 else "") + " * ".join(mstr)
        else:
            t = cstr
        terms.append(("-" if c < 0 else "+", t))
    s = ""
    for i, (sg, t) in enumerate(terms):
        if i == 0:
            s += ("-" if sg == "-" else "") + t
        else:
            s += f" {sg} " + t
    return s

def build(expr, top):
    parts = split_by_R(expr, top)
    poly = sp.expand(sum(c*d**m for m, c in parts.items()))
    # E = - sum_m c_m R^(top-m) * sum_{l<m} (R d)^l
    E = sp.expand(-sum(c*R**(top-m)*sum((R*d)**l for l in range(m)) for m, c in parts.items()))
    # check
    assert sp.expand(expr - R**top*poly - E*(R*d-1)) == 0
    return poly, E

kpoly, EK = build(Kx, 3)
fpoly, EF = build(Fx, 4)
print("kpoly:", lean_poly(kpoly))
print("fpoly:", lean_poly(fpoly))
print("EK:", lean_poly(EK, (R,x,y,d)))
print("EF terms:", len(sp.Poly(EF, R,x,y,d).terms()))
mons = set()
for P in (kpoly, fpoly):
    for mon, c in sp.Poly(P, x, y, d).terms():
        if sum(mon) > 0: mons.add(mon)
print(sorted(mons), len(mons))
import pickle
pickle.dump((str(kpoly), str(fpoly), str(EK), str(EF)), open('cor2.pkl','wb'))

def lean_poly_full(expr, vars_):
    return lean_poly(expr, vars_)

kp = lean_poly(kpoly); fp = lean_poly(fpoly)
ek = lean_poly(EK, (R,x,y,d)); ef = lean_poly(EF, (R,x,y,d))
monos = sorted(mons, key=lambda m: (sum(m), m))
def mono_str(m):
    return f"x ^ {m[0]} * y ^ {m[1]} * d ^ {m[2]}"
L = []
L.append("theorem cor2_box (a b R : ℝ) (hR : 3000 ≤ R) (ha : R ≤ a) (hab : a ≤ b)")
L.append("    (hb : 3000 * b ≤ 3001 * R) :")
L.append("    0 < K63 a b (R - 3) ∧")
L.append("      Q63 a b (R - 3) + 1 / 50 * b ^ 2 * (a + b + (R - 3)) ^ 2 < 63 / 4 * R * K63 a b (R - 3) := by")
L.append("  have hR0 : 0 < R := by linarith")
L.append("  obtain ⟨x, rfl⟩ : ∃ x, a = R * (1 + x) := ⟨a / R - 1, by field_simp⟩")
L.append("  obtain ⟨y, rfl⟩ : ∃ y, b = R * (1 + y) := ⟨b / R - 1, by field_simp⟩")
L.append("  obtain ⟨d, hRd⟩ : ∃ d, R * d = 1 := ⟨1 / R, by field_simp⟩")
L.append("  have hx0 : 0 ≤ x := le_of_mul_le_mul_left (by linarith : R * 0 ≤ R * x) hR0")
L.append("  have hxy : x ≤ y := le_of_mul_le_mul_left (by linarith : R * x ≤ R * y) hR0")
L.append("  have hy1 : y ≤ 1 / 3000 := le_of_mul_le_mul_left (by linarith : R * y ≤ R * (1 / 3000)) hR0")
L.append("  have hd0 : 0 < d := by")
L.append("    by_contra h")
L.append("    push_neg at h")
L.append("    nlinarith")
L.append("  have hd1 : d ≤ 1 / 3000 := by nlinarith")
L.append("  have hy0 : 0 ≤ y := le_trans hx0 hxy")
L.append("  have hx1 : x ≤ 1 / 3000 := le_trans hxy hy1")
for i, m in enumerate(monos):
    L.append(f"  obtain ⟨m{i}a, m{i}b⟩ := cor2box_mono x y d hx0 hx1 hy0 hy1 hd0.le hd1 {m[0]} {m[1]} {m[2]} (by norm_num)")
L.append("  have hK : K63 (R * (1 + x)) (R * (1 + y)) (R - 3) = R ^ 3 * (" + kp + ") := by")
L.append("    unfold K63 lam63")
L.append("    linear_combination (" + ek + ") * hRd")
L.append("  have hF : 63 / 4 * R * K63 (R * (1 + x)) (R * (1 + y)) (R - 3) - (Q63 (R * (1 + x)) (R * (1 + y)) (R - 3)")
L.append("      + 1 / 50 * (R * (1 + y)) ^ 2 * (R * (1 + x) + R * (1 + y) + (R - 3)) ^ 2) = R ^ 4 * (" + fp + ") := by")
L.append("    unfold K63 lam63 Q63")
L.append("    linear_combination (" + ef + ") * hRd")
L.append("  have hk : 0 < " + kp + " := by")
L.append("    linarith")
L.append("  have hf : 0 < " + fp + " := by")
L.append("    linarith")
L.append("  refine ⟨?_, ?_⟩")
L.append("  · rw [hK]; positivity")
L.append("  · have h4 : 0 < R ^ 4 * (" + fp + ") := by positivity")
L.append("    linarith")
open('cor2_box.lean.txt','w').write("\n".join(L) + "\n")

# precise hint lists
def hints(P):
    p = sp.Poly(P, x, y, d)
    out = []
    for mon, c in p.terms():
        if sum(mon) == 0: continue
        idx = monos.index(mon)
        out.append(f"m{idx}a" if c > 0 else f"m{idx}b")
    return out
L2 = []
for l in L:
    if "(by norm_num)" in l and "cor2box_mono" in l:
        l = l.replace("(by norm_num)", "(by decide)")
    L2.append(l)
L = L2
src = "\n".join(L)
src = src.replace("  have hk : 0 < " + kp + " := by\n    linarith", "  have hk : 0 < " + kp + " := by\n    linarith only [" + ", ".join(hints(kpoly)) + "]")
src = src.replace("  have hf : 0 < " + fp + " := by\n    linarith", "  have hf : 0 < " + fp + " := by\n    linarith only [" + ", ".join(hints(fpoly)) + "]")
src = src.replace("""  have hd0 : 0 < d := by
    by_contra h
    push_neg at h
    nlinarith
""","""  have hd0 : 0 < d := by nlinarith
""")
src = src.replace("by field_simp⟩", "by field_simp; ring⟩").replace("⟨1 / R, by field_simp; ring⟩", "⟨1 / R, by field_simp⟩")
lines = src.split("\n")
iK = next(i for i,l in enumerate(lines) if l.startswith("  have hK :"))
ik = next(i for i,l in enumerate(lines) if l.startswith("  have hk :"))
iref = next(i for i,l in enumerate(lines) if l.startswith("  refine"))
lines = lines[:iK] + lines[ik:iref] + lines[iK:ik] + lines[iref:]
open('cor2_box2.lean.txt','w').write("\n".join(lines))
