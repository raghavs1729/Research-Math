import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Generate Lean for the physical facts (PS, PA, PB, PAB) of one cell: bridge + piecewise certificates + glue."""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, (ROOT + '/scripts/cover/qp'))
import qpcert, qpsplit, qpall
import vpc2

def L(q):
    q = Fr(q)
    if q.denominator == 1: return f'({q.numerator} : ℝ)'
    return f'({q.numerator} / {q.denominator} : ℝ)'

def cellcert_def(name, cert):
    c = [Fr(x) for x in cert['cell']]; Q = {k: Fr(v) for k, v in cert['Q'].items()}
    F = {k: [Fr(a) for a in v] for k, v in cert['F'].items()}; P = {k: [Fr(a) for a in v] for k, v in cert['P'].items()}
    lines = [f'noncomputable def {name} : CellCert where',
             f'  l1 := {L(c[0])}', f'  l2 := {L(c[1])}', f'  m1 := {L(c[2])}', f'  m2 := {L(c[3])}']
    for k in ('s2x2', 's2z2', 'x4', 'z4', 'x2z2'): lines.append(f'  {k} := {L(Q[k])}')
    for k in ('Ps', 'Px', 'Pz', 'w'): lines += [f'  {k}0 := {L(F[k][0])}', f'  {k}1 := {L(F[k][1])}']
    for k, nm in (('ya', 'ya'), ('yb', 'yb'), ('yc', 'yc'), ('z0', 'z0'), ('zA', 'zA'), ('zB', 'zB'), ('zD', 'zD')):
        a, bl, bm = P[k]; base = 'z00' if k == 'z0' else f'{nm}0'
        lines += [f'  {base} := {L(a)}', f'  {nm}L := {L(bl)}', f'  {nm}M := {L(bm)}']
    return '\n'.join(lines)

VARS = {1: ['σ'], 2: None}
def linexpr(a, b, vs):
    """Lean expression for a.v + b (a list of Fractions)"""
    terms = []
    for ai, v in zip(a, vs):
        if ai == 0: continue
        terms.append(f'{L(ai)} * {v}')
    if b != 0 or not terms: terms.append(L(b))
    return '(' + ' + '.join(terms) + ')'

def poly_expr(mono_dict, vs):
    """Lean expression of a quadratic mono dict over vars vs"""
    terms = []
    for mo, cf in mono_dict.items():
        if cf == 0: continue
        if mo == (): terms.append(L(cf))
        elif len(mo) == 1: terms.append(f'{L(cf)} * {vs[mo[0]]}')
        else:
            i, j = mo; terms.append(f'{L(cf)} * {vs[i]} * {vs[j]}' if i != j else f'{L(cf)} * {vs[i]} ^ 2')
    return ' + '.join(terms) if terms else '(0 : ℝ)'

def cert_rhs(cert, A, b, vs, gnames, lo=None, hi=None):
    """Lean RHS for a certificate; returns (expression, list of needed atom facts as (name, expr))"""
    n = len(vs); parts = []; atoms = {}
    def g(i): return gnames[i]
    terms = cert
    if isinstance(cert, tuple) and cert[0] == 'absorbed': _, lo, hi, terms = cert
    for desc, cf in terms:
        if cf == 0: continue
        k = desc[0]
        if k == 'gg': parts.append(f'{L(cf)} * {g(desc[1])} * {g(desc[2])}')
        elif k == 'g': parts.append(f'{L(cf)} * {g(desc[1])}')
        elif k in ('c', 'c0'): parts.append(L(cf))
        elif k == 'sq': u = list(desc[1]); parts.append(f'{L(cf)} * {linexpr(u[:n], u[n], vs)} ^ 2')
        elif k == 'sqc': u = list(desc[1]); parts.append(f'{L(cf)} * {linexpr(u, desc[2], vs)} ^ 2')
        elif k == 'bb':
            _, i, si, j, sj = desc
            def bf(t, side):
                return f'({vs[t]} - {L(lo[t])})' if side == 'lo' else f'({L(hi[t])} - {vs[t]})'
            ai, aj = bf(i, si), bf(j, sj); atoms[ai] = 1; atoms[aj] = 1
            parts.append(f'{L(cf)} * {ai} * {aj}')
        elif k == 'b1':
            _, i, side = desc; a = f'({vs[i]} - {L(lo[i])})' if side == 'lo' else f'({L(hi[i])} - {vs[i]})'; atoms[a] = 1
            parts.append(f'{L(cf)} * {a}')
    return ' + '.join(parts) if parts else '(0 : ℝ)', list(atoms)

# ---------- tree splitter (mirrors qpsplit, but returns the tree for Lean glue) ----------
def split_tree(Q, c, c0, A, b, box, lo0, hi0, depth=0, maxdepth=16):
    A2, b2 = qpsplit.with_box(A, b, box)
    mn = vpc2.qp_min_polytope(Q, c, c0, A2, b2)
    if mn is None: return ('empty', box)
    if mn[0] < 0: raise ValueError(('negative', box))
    cert = qpcert.certificate(Q, c, c0, A2, b2, center=mn[1])
    if cert is not None:
        assert qpall.verify_cert(Q, c, c0, A2, b2, cert)
        return ('leaf', box, cert, A2, b2)
    if depth >= maxdepth: raise ValueError(('depth', box))
    n = len(box)
    widths = [(box[i][1] - box[i][0]) / ((hi0[i] - lo0[i]) or 1) for i in range(n)]
    k = max(range(n), key=lambda i: widths[i]); mid = (box[k][0] + box[k][1])/2
    l = split_tree(Q, c, c0, A, b, box[:k] + ((box[k][0], mid),) + box[k+1:], lo0, hi0, depth + 1, maxdepth)
    r = split_tree(Q, c, c0, A, b, box[:k] + ((mid, box[k][1]),) + box[k+1:], lo0, hi0, depth + 1, maxdepth)
    return ('split', k, mid, l, r)

class Emitter:
    def __init__(s): s.out = []; s.count = 0
    def fresh(s, base): s.count += 1; return f'{base}_{s.count}'

def emit_fact(E, name, vs, A, b, q, Q, c, c0):
    """emit lemmas proving: forall vs, (0 <= g_i for all constraints) -> 0 <= q(vs); returns the top lemma name.
    Box bounds are derived from the constraints (they must contain single-variable bounds)."""
    n = len(vs)
    lo, hi = qpsplit.var_bounds(A, b, n)
    root = tuple(zip(lo, hi))
    tree = split_tree(Q, c, c0, A, b, root, lo, hi)
    gexprs = [linexpr([Fr(x) for x in A[i]], Fr(b[i]), vs) for i in range(len(A))]
    binders = ' '.join(vs)
    base_h = ' '.join(f'(h{i} : 0 ≤ {gexprs[i]})' for i in range(len(A)))
    qexpr = poly_expr(qpcert.quad_coeffs(Q, c, c0, n), vs)
    def box_h(box):
        return ' '.join(f'(lo{i} : 0 ≤ {vs[i]} - {L(box[i][0])}) (hi{i} : 0 ≤ {L(box[i][1])} - {vs[i]})' for i in range(n))
    def gen(node):
        kind = node[0]; nm = E.fresh(name)
        if kind == 'empty':
            box = node[1]
            E.out.append(f'theorem {nm} ({binders} : ℝ) {base_h} {box_h(box)} : 0 ≤ {qexpr} := by\n  exfalso\n  linarith\n')
            return nm, box
        if kind == 'leaf':
            _, box, cert, A2, b2 = node
            gn = gexprs + []
            for i in range(n):
                gn.append(f'({vs[i]} - {L(box[i][0])})'); gn.append(f'({L(box[i][1])} - {vs[i]})')
            # box rows in with_box order: +v_i - lo_i, -v_i + hi_i -> use the same atoms as the hypotheses
            rhs, atoms = cert_rhs(cert, A2, b2, vs, [gexprs[i] for i in range(len(A))] + [g for i in range(n) for g in (f'({vs[i]} - {L(box[i][0])})', f'({L(box[i][1])} - {vs[i]})')])
            E.out.append(f'theorem {nm} ({binders} : ℝ) {base_h} {box_h(box)} : 0 ≤ {qexpr} := by\n'
                         f'  have e : {qexpr} = {rhs} := by ring\n  rw [e]\n  positivity\n')
            return nm, box
        _, k, mid, l, r = node
        ln, lbox = gen(l); rn, rbox = gen(r)
        box = lbox[:k] + ((lbox[k][0], rbox[k][1]),) + lbox[k+1:]
        hyps = ' '.join(f'h{i}' for i in range(len(A)))
        def call(sub, sbox):
            args = []
            for i in range(n):
                args.append(f'(by linarith)'); args.append(f'(by linarith)')
            return f'{sub} {binders} {hyps} ' + ' '.join(args)
        E.out.append(f'theorem {nm} ({binders} : ℝ) {base_h} {box_h(box)} : 0 ≤ {qexpr} := by\n'
                     f'  rcases le_total {vs[k]} {L(mid)} with hk | hk\n'
                     f'  · exact {call(ln, lbox)}\n  · exact {call(rn, rbox)}\n')
        return nm, box
    top, rbox = gen(tree)
    # wrapper without box hypotheses (derived from the constraints)
    hyps = ' '.join(f'h{i}' for i in range(len(A)))
    args = ' '.join('(by linarith) (by linarith)' for _ in range(n))
    E.out.append(f'theorem {name} ({binders} : ℝ) {base_h} : 0 ≤ {qexpr} := {top} {binders} {hyps} {args}\n')
    return name, qexpr, gexprs

# ---------- polynomial helpers in the fact variables ----------
def P_const(v, n): return {(): Fr(v)}
def P_var(i, n): return {(i,): Fr(1)}
def P_add(*ps):
    r = {}
    for p in ps:
        for k, v in p.items(): r[k] = r.get(k, Fr(0)) + v
    return {k: v for k, v in r.items() if v != 0}
def P_scale(p, c): return {k: Fr(c)*v for k, v in p.items()}
def P_mul(p, q):
    r = {}
    for a, x in p.items():
        for b_, y in q.items():
            k = tuple(sorted(a + b_)); r[k] = r.get(k, Fr(0)) + x*y
    return {k: v for k, v in r.items() if v != 0}
def to_Qc(p, n):
    Q = [[Fr(0)]*n for _ in range(n)]; c = [Fr(0)]*n; c0 = p.get((), Fr(0))
    for k, v in p.items():
        if len(k) == 1: c[k[0]] += v
        elif len(k) == 2:
            i, j = k
            if i == j: Q[i][i] += v
            else: Q[i][j] += v/2; Q[j][i] += v/2
    return Q, c, c0

def phys_facts(cert, d0):
    cl = [Fr(x) for x in cert['cell']]; l1, l2, m1, m2 = cl
    Qc = {k: Fr(v) for k, v in cert['Q'].items()}; Pm = {k: [Fr(a) for a in v] for k, v in cert['P'].items()}
    Smax = l2 + m2 + 1; e = 3*d0; facts = []
    def aff(k, lam, mu):   # multiplier k at (lam, mu) given as polys
        a, bl, bm = Pm[k]; return P_add(P_const(a, 0), P_scale(lam, bl), P_scale(mu, bm))
    def phi(sg, al, be):
        return P_add(P_scale(P_mul(sg, sg), -1), P_scale(P_mul(sg, al), Qc['s2x2']), P_scale(P_mul(sg, be), Qc['s2z2']),
                     P_scale(P_mul(al, al), Qc['x4']), P_scale(P_mul(be, be), Qc['z4']), P_scale(P_mul(al, be), Qc['x2z2']))
    # PS
    for lnm, lv in (('l1', l1), ('l2', l2)):
        for mnm, mv in (('m1', m1), ('m2', m2)):
            sg = P_var(0, 1); lam = P_const(lv, 1); mu = P_const(mv, 1)
            q = P_add(P_mul(sg, sg), P_mul(aff('yc', lam, mu), sg), aff('z0', lam, mu), aff('zA', lam, mu), aff('zB', lam, mu), aff('zD', lam, mu))
            A = [[Fr(1)], [Fr(-1)]]; b = [Fr(0), Smax]
            facts.append(dict(kind='PS', l=lnm, m=mnm, vs=['σ'], q=q, A=A, b=b))
    # PA, PB, PAB
    for kind in ('PA', 'PB', 'PAB'):
        IA = kind in ('PA', 'PAB'); IB = kind in ('PB', 'PAB')
        vs = ['σ'] + (['α'] if IA else []) + (['β'] if IB else []); n = len(vs)
        sg = P_var(0, n); al = P_var(1, n) if IA else {}; be = P_var(n - 1, n) if IB else {}
        lch = ['l1', 'l2'] + (['var'] if IB else []); mch = ['m1', 'm2'] + (['var'] if IA else [])
        for lc in lch:
            for mc in mch:
                lam = {'l1': P_const(l1, n), 'l2': P_const(l2, n), 'var': P_add(sg, P_const(e, n), P_scale(be, -2))}[lc]
                mu = {'m1': P_const(m1, n), 'm2': P_const(m2, n), 'var': P_add(sg, P_const(e, n), P_scale(al, -2))}[mc]
                cA = -3 if IA else 1; cB = -3 if IB else 1; cD = -3
                bd = P_add(P_mul(aff('ya', lam, mu), al) if IA else {}, P_mul(aff('yb', lam, mu), be) if IB else {},
                           P_mul(aff('yc', lam, mu), sg), aff('z0', lam, mu), P_scale(aff('zA', lam, mu), cA),
                           P_scale(aff('zB', lam, mu), cB), P_scale(aff('zD', lam, mu), cD))
                q = P_add(bd, P_scale(phi(sg, al, be), -1))
                A = []; b = []
                def row(coeffs, const): A.append([Fr(x) for x in coeffs]); b.append(Fr(const))
                z = [0]*n
                r = list(z); r[0] = 1; row(r, 0)                      # sigma >= 0
                r = list(z); r[0] = -1; row(r, Smax)                  # Smax - sigma >= 0
                if IA: r = list(z); r[1] = 1; row(r, 0); r = list(z); r[1] = -1; row(r, 1)
                if IB: r = list(z); r[n-1] = 1; row(r, 0); r = list(z); r[n-1] = -1; row(r, 1)
                if IA:
                    if mc == 'var':   # m1 <= sigma + e - 2 alpha <= m2
                        r = list(z); r[0] = 1; r[1] = -2; row(r, e - m1); r = list(z); r[0] = -1; r[1] = 2; row(r, m2 - e)
                    else:             # sigma - (m - e + 2 alpha) >= 0
                        mv = m1 if mc == 'm1' else m2; r = list(z); r[0] = 1; r[1] = -2; row(r, -(mv - e))
                if IB:
                    if lc == 'var':
                        r = list(z); r[0] = 1; r[n-1] = -2; row(r, e - l1); r = list(z); r[0] = -1; r[n-1] = 2; row(r, l2 - e)
                    else:
                        lv = l1 if lc == 'l1' else l2; r = list(z); r[0] = 1; r[n-1] = -2; row(r, -(lv - e))
                facts.append(dict(kind=kind, l=lc, m=mc, vs=vs, q=q, A=A, b=b))
    return facts
