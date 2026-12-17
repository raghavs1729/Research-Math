import sympy as sp
exec(open('cor2gen.py').read().split("print(\"kpoly:\"")[0])

def lean_terms(expr, vars_):
    p = sp.Poly(sp.expand(expr), *vars_)
    terms = []
    for mon, c in sorted(p.terms(), key=lambda t: (sum(t[0]), t[0])):
        c = sp.Rational(c)
        mstr = []
        for v, e in zip(vars_, mon):
            if e == 1: mstr.append(str(v))
            elif e > 1: mstr.append(f"{v} ^ {e}")
        num = abs(c)
        cstr = (f"{num.p}" if num.q == 1 else f"{num.p} / {num.q}")
        if mstr:
            t = (cstr + " * " if num != 1 else "") + " * ".join(mstr)
        else:
            t = cstr
        terms.append(("-" if c < 0 else "+", t))
    return terms

def wrap(expr, vars_, first_prefix, indent, width=100):
    terms = lean_terms(expr, vars_)
    toks = []
    for i, (sg, t) in enumerate(terms):
        if i == 0:
            toks.append(("-" if sg == "-" else "") + t)
        else:
            toks.append(f"{sg} {t}")
    lines = []
    cur = first_prefix
    for i, tok in enumerate(toks):
        add = tok if cur.endswith("(") or cur == first_prefix and first_prefix.endswith(" ") is False and False else tok
        cand = (cur + (" " if not (cur.endswith("(") or cur.endswith(" ")) else "") + tok)
        if len(cand) > width and cur.strip():
            lines.append(cur)
            cur = " " * indent + tok
        else:
            cur = cand
    lines.append(cur)
    return "\n".join(lines)

mons = set()
for P in (kpoly, fpoly):
    for mon, c in sp.Poly(P, x, y, d).terms():
        if sum(mon) > 0: mons.add(mon)
monos = sorted(mons, key=lambda m: (sum(m), m))
def hints(P):
    p = sp.Poly(P, x, y, d)
    out = []
    for mon, c in sorted(p.terms(), key=lambda t: (sum(t[0]), t[0])):
        if sum(mon) == 0: continue
        idx = monos.index(mon)
        out.append(f"l{idx}" if c > 0 else f"u{idx}")
    return out

def wrap_list(items, prefix, indent, suffix, width=100):
    lines = []; cur = prefix
    for i, it in enumerate(items):
        tok = it + ("," if i < len(items) - 1 else suffix)
        cand = cur + ("" if cur.endswith("[") else " ") + tok
        if len(cand) > width:
            lines.append(cur)
            cur = " " * indent + tok
        else:
            cur = cand
    lines.append(cur)
    return "\n".join(lines)

L = []
L.append("/-- `K(a,b,r)/R³` on the box, as a polynomial in `x = a/R - 1`, `y = b/R - 1`, `d = 1/R`. -/")
L.append("noncomputable def cor2box_k (x y d : ℝ) : ℝ :=")
L.append(wrap(kpoly, (x,y,d), "  ", 4))
L.append("")
L.append("/-- `((63/4) R K - Q₀ - c₀ b² s²)/R⁴` on the box, in the variables of `cor2box_k`. -/")
L.append("noncomputable def cor2box_f (x y d : ℝ) : ℝ :=")
L.append(wrap(fpoly, (x,y,d), "  ", 4))
L.append("")
L.append("theorem cor2box_K_eq (R x y d : ℝ) (hRd : R * d = 1) :")
L.append("    K63 (R * (1 + x)) (R * (1 + y)) (R - 3) = R ^ 3 * cor2box_k x y d := by")
L.append("  unfold K63 lam63 cor2box_k")
L.append(wrap(EK, (R,x,y,d), "  linear_combination (", 6) + ") * hRd")
L.append("")
L.append("theorem cor2box_F_eq (R x y d : ℝ) (hRd : R * d = 1) :")
L.append("    63 / 4 * R * K63 (R * (1 + x)) (R * (1 + y)) (R - 3)")
L.append("      - (Q63 (R * (1 + x)) (R * (1 + y)) (R - 3)")
L.append("        + 1 / 50 * (R * (1 + y)) ^ 2 * (R * (1 + x) + R * (1 + y) + (R - 3)) ^ 2)")
L.append("      = R ^ 4 * cor2box_f x y d := by")
L.append("  unfold K63 lam63 Q63 cor2box_f")
L.append(wrap(EF, (R,x,y,d), "  linear_combination (", 6) + ") * hRd")
L.append("")
L.append("theorem cor2box_pos (x y d : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3000) (hy0 : 0 ≤ y)")
L.append("    (hy1 : y ≤ 1 / 3000) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 3000) :")
L.append("    0 < cor2box_k x y d ∧ 0 < cor2box_f x y d := by")
for i, m in enumerate(monos):
    L.append(f"  obtain ⟨l{i}, u{i}⟩ := cor2box_mono x y d hx0 hx1 hy0 hy1 hd0 hd1 {m[0]} {m[1]} {m[2]} (by decide)")
L.append("  unfold cor2box_k cor2box_f")
L.append("  constructor")
L.append(wrap_list(hints(kpoly), "  · linarith only [", 6, "]"))
L.append(wrap_list(hints(fpoly), "  · linarith only [", 6, "]"))
L.append("")
L.append('''/-- Corollary 2 of T63-fourier on the box `R ≥ 3000`, `R ≤ a ≤ b ≤ (1 + 1/3000) R`, `r = R - 3`:
`K > 0` and `Q₀ + c₀ b² s² < (63/4) R K`. -/
theorem cor2_box (a b R : ℝ) (hR : 3000 ≤ R) (ha : R ≤ a) (hab : a ≤ b)
    (hb : 3000 * b ≤ 3001 * R) :
    0 < K63 a b (R - 3) ∧
      Q63 a b (R - 3) + 1 / 50 * b ^ 2 * (a + b + (R - 3)) ^ 2 < 63 / 4 * R * K63 a b (R - 3) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨x, rfl⟩ : ∃ x, a = R * (1 + x) := ⟨a / R - 1, by field_simp; ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = R * (1 + y) := ⟨b / R - 1, by field_simp; ring⟩
  obtain ⟨d, hRd⟩ : ∃ d, R * d = 1 := ⟨1 / R, by field_simp⟩
  have hx0 : 0 ≤ x := le_of_mul_le_mul_left (by linarith : R * 0 ≤ R * x) hR0
  have hxy : x ≤ y := le_of_mul_le_mul_left (by linarith : R * x ≤ R * y) hR0
  have hy1 : y ≤ 1 / 3000 := le_of_mul_le_mul_left (by linarith : R * y ≤ R * (1 / 3000)) hR0
  have hd0 : 0 < d := by nlinarith
  have hd1 : d ≤ 1 / 3000 := by nlinarith
  obtain ⟨hk, hf⟩ := cor2box_pos x y d hx0 (hxy.trans hy1) (hx0.trans hxy) hy1 hd0.le hd1
  refine ⟨?_, ?_⟩
  · rw [cor2box_K_eq R x y d hRd]
    positivity
  · have hF := cor2box_F_eq R x y d hRd
    have h4 : 0 < R ^ 4 * cor2box_f x y d := by positivity
    linarith''')
open('cor2_part.lean.txt', 'w').write("\n".join(L) + "\n")
