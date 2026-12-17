import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Lean file for one banded record of Theorem S2 (largeprime/SMALL.md §3): `band{k}_false`.

Adapted from ../../cover/leangen (the Theorem E cells) with the band changes of `CellBand.lean`:
  * physical facts (Lemma P for a band): alpha, beta >= da, the cuts sigma >= mu' - alpha and sigma >= lam' - beta,
    the extra corners mu' = sigma + alpha and lam' = sigma + beta, Smax = l2 + m2 + 1 - 3 da, offset e = 3 d0;
  * Fourier boundary checks FB, FA1-FA3 with rho = 1 - 3 da (the inner facts Fin, Fin0, hs1z and Fz do not
    depend on the band);
  * objective facts O1, O2 on delta in [da, d0];
  * the assembly through `Extremal.cellband_false` with d0 = 1/R1, da = 1/R2.
The AM-GM parameter kappa of each inner piece is chosen by a floating-point search (as in ../fastF.py); every piece is
then certified exactly, and every fact is proved again in Lean.

usage: python3 gen_band.py <records.json> <outdir> [k ...]
"""
import sys, os, json, time
from fractions import Fraction as Fr
S = (ROOT + '/scripts')
for _p in (S + '/cover/exact', S + '/cover/lp', S + '/cover/qp', S + '/cover/leangen', S + '/small'):
    if _p not in sys.path: sys.path.insert(0, _p)
import numpy as np
import fastF                                   # float QP (physqp.qpmin) for the kappa search
import vpc2
import genphys
from genphys import L, Emitter, emit_fact, to_Qc, P_const, P_var, P_add, P_scale, P_mul, cellcert_def
import gen_inner
from gen_inner import exactC, emit_inner, SIG0, H_qp
from gen_misc import emit_fin0, emit_hs1z, emit_zw, sqrt_up
from bernplan import plan, box_int
from gen_bern import int_array, lst, cover2_plan, UNF, UNFO, obj_quadtree
from gen_full import emit_pos3
from mpoly import pvar, pconst, padd, pmul, pscale

# ---------- kappa by a float golden-section search, then one exact QP ----------
def best_kappa_fast(C, mu, box, Psmax):
    Q = C.Q; Ps, Px, Pz, w = (C.f(k, mu) for k in ('Ps', 'Px', 'Pz', 'w'))
    (S0, S1), (X0, X1), (Z0, Z1) = box
    A = np.array([[1., 0, 0], [-1., 0, 0], [0, 1., 0], [0, -1., 0], [0, 0, 1.], [0, 0, -1.],
                  [-6., float(Q['s2x2']), float(Q['s2z2'])]])
    b = np.array([-float(S0), float(S1), -float(X0), float(X1), -float(Z0), float(Z1), float(Psmax + 6*SIG0**2)])
    def Hf(fr):
        Pp = float(Ps)*fr; xz = float(Q['x2z2']) - float(w)**2/(4*Pp)
        M = np.array([[-1., float(Q['s2x2'])/2, float(Q['s2z2'])/2], [float(Q['s2x2'])/2, float(Q['x4']), xz/2],
                      [float(Q['s2z2'])/2, xz/2, float(Q['z4'])]])
        v = fastF._qpmin_f(M, np.array([float(Ps) - Pp, float(Px), float(Pz)]), 0.0, A, b)
        return v[0] if v[1] is not None else 1e9
    a_, b_ = 0.001, 0.999
    for _ in range(30):
        c1 = a_ + (b_ - a_)*0.382; c2 = a_ + (b_ - a_)*0.618
        if Hf(c1) < Hf(c2): a_ = c1
        else: b_ = c2
    k = Fr((a_ + b_)/2).limit_denominator(10**4)
    if k <= 0 or k >= 1: k = Fr(1, 2)
    M, c, c0, A_, b_ = H_qp(C, mu, k, box, Psmax); r = vpc2.qp_min_polytope(M, c, c0, A_, b_)
    return k, (r[0] if r is not None else Fr(10**9))
gen_inner.best_kappa = best_kappa_fast

# ---------- physical facts for a band ----------
def phys_facts_b(cert, d0, da):
    l1, l2, m1, m2 = [Fr(x) for x in cert['cell']]
    Qc = {k: Fr(v) for k, v in cert['Q'].items()}; Pm = {k: [Fr(a) for a in v] for k, v in cert['P'].items()}
    Smax = l2 + m2 + 1 - 3*da; e = 3*d0; facts = []
    def aff(k, lam, mu):
        a, bl, bm = Pm[k]; return P_add(P_const(a, 0), P_scale(lam, bl), P_scale(mu, bm))
    def phi(sg, al, be):
        return P_add(P_scale(P_mul(sg, sg), -1), P_scale(P_mul(sg, al), Qc['s2x2']), P_scale(P_mul(sg, be), Qc['s2z2']),
                     P_scale(P_mul(al, al), Qc['x4']), P_scale(P_mul(be, be), Qc['z4']), P_scale(P_mul(al, be), Qc['x2z2']))
    for lnm, lv in (('l1', l1), ('l2', l2)):
        for mnm, mv in (('m1', m1), ('m2', m2)):
            sg = P_var(0, 1); lam = P_const(lv, 1); mu = P_const(mv, 1)
            q = P_add(P_mul(sg, sg), P_mul(aff('yc', lam, mu), sg), aff('z0', lam, mu), aff('zA', lam, mu),
                      aff('zB', lam, mu), aff('zD', lam, mu))
            facts.append(dict(kind='PS', l=lnm, m=mnm, vs=['σ'], q=q, A=[[Fr(1)], [Fr(-1)]], b=[Fr(0), Smax]))
    for kind in ('PA', 'PB', 'PAB'):
        IA = kind in ('PA', 'PAB'); IB = kind in ('PB', 'PAB')
        vs = ['σ'] + (['α'] if IA else []) + (['β'] if IB else []); n = len(vs)
        sg = P_var(0, n); al = P_var(1, n) if IA else {}; be = P_var(n - 1, n) if IB else {}
        lch = ['l1', 'l2'] + (['var', 'var2'] if IB else []); mch = ['m1', 'm2'] + (['var', 'var2'] if IA else [])
        for lc in lch:
            for mc in mch:
                lam = {'l1': P_const(l1, n), 'l2': P_const(l2, n), 'var': P_add(sg, P_const(e, n), P_scale(be, -2)),
                       'var2': P_add(sg, be)}[lc]
                mu = {'m1': P_const(m1, n), 'm2': P_const(m2, n), 'var': P_add(sg, P_const(e, n), P_scale(al, -2)),
                      'var2': P_add(sg, al)}[mc]
                cA = -3 if IA else 1; cB = -3 if IB else 1; cD = -3
                bd = P_add(P_mul(aff('ya', lam, mu), al) if IA else {}, P_mul(aff('yb', lam, mu), be) if IB else {},
                           P_mul(aff('yc', lam, mu), sg), aff('z0', lam, mu), P_scale(aff('zA', lam, mu), cA),
                           P_scale(aff('zB', lam, mu), cB), P_scale(aff('zD', lam, mu), cD))
                q = P_add(bd, P_scale(phi(sg, al, be), -1))
                A = []; b = []
                def row(poly):                       # the constraint 0 <= poly (affine); constant rows >= 0 dropped
                    co = [poly.get((i,), Fr(0)) for i in range(n)]; c0 = poly.get((), Fr(0))
                    if all(x == 0 for x in co) and c0 >= 0: return
                    A.append(co); b.append(c0)
                row(sg); row(P_add(P_const(Smax, n), P_scale(sg, -1)))
                if IA: row(P_add(al, P_const(-da, n))); row(P_add(P_const(1, n), P_scale(al, -1)))
                if IB: row(P_add(be, P_const(-da, n))); row(P_add(P_const(1, n), P_scale(be, -1)))
                if lc in ('var', 'var2'): row(P_add(lam, P_const(-l1, n))); row(P_add(P_const(l2, n), P_scale(lam, -1)))
                if mc in ('var', 'var2'): row(P_add(mu, P_const(-m1, n))); row(P_add(P_const(m2, n), P_scale(mu, -1)))
                if IA: row(P_add(sg, P_scale(mu, -1), P_const(e, n), P_scale(al, -2)))     # sigma >= mu' - e + 2 alpha
                if IB: row(P_add(sg, P_scale(lam, -1), P_const(e, n), P_scale(be, -2)))    # sigma >= lam' - e + 2 beta
                if IA: row(P_add(sg, P_scale(mu, -1), al))                                  # sigma >= mu' - alpha
                if IB: row(P_add(sg, P_scale(lam, -1), be))                                 # sigma >= lam' - beta
                facts.append(dict(kind=kind, l=lc, m=mc, vs=vs, q=q, A=A, b=b))
    return facts

UNFP = 'CellCert.Bd, CellCert.Phi, CellCert.ya, CellCert.yb, CellCert.yc, CellCert.z0, CellCert.zA, CellCert.zB, CellCert.zD'

def hyp_proofs(gexprs, ctx, name):
    return ' '.join(f'(by norm_num [{name}] at {ctx} ⊢; linarith)' for _ in gexprs)

def glue_phys_b(name, lemmas, D0, DA):
    out = []; disp = {}
    for lc in ('l1', 'l2'):
        for mc in ('m1', 'm2'):
            nm, qexpr, gex, vs = lemmas[('PS', lc, mc)]
            lhs = (f'σ ^ 2 + {name}.yc {name}.{lc} {name}.{mc} * σ + ({name}.z0 {name}.{lc} {name}.{mc} + '
                   f'{name}.zA {name}.{lc} {name}.{mc} + {name}.zB {name}.{lc} {name}.{mc} + {name}.zD {name}.{lc} {name}.{mc})')
            cn = f'{nm}_case'
            out.append(f'theorem {cn} (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ {name}.l2 + {name}.m2 + 1 - 3 * {DA}) : 0 ≤ {lhs} := by\n'
                       f'  have hq := {nm} σ {hyp_proofs(gex, "h0 h1", name)}\n'
                       f'  have e : {lhs} = {qexpr} := by\n    simp only [{UNFP}, {name}]\n    (try norm_num) <;> ring\n'
                       f'  linarith\n')
            disp[('PS', lc, mc)] = cn
    specs = [('PA', ['σ', 'α'], 'σ α 0', '1 1 0'), ('PB', ['σ', 'β'], 'σ 0 β', '1 0 1'),
             ('PAB', ['σ', 'α', 'β'], 'σ α β', '1 1 1')]
    LT = {'var': f'(σ + 3 * {D0} - 2 * β)', 'var2': '(σ + β)'}
    MT = {'var': f'(σ + 3 * {D0} - 2 * α)', 'var2': '(σ + α)'}
    for kind, vs_, args, inds in specs:
        IA = 'α' in vs_; IB = 'β' in vs_
        lch = ['l1', 'l2'] + (['var', 'var2'] if IB else []); mch = ['m1', 'm2'] + (['var', 'var2'] if IA else [])
        for lc in lch:
            for mc in mch:
                nm, qexpr, gex, vs = lemmas[(kind, lc, mc)]
                lterm = LT.get(lc, f'{name}.{lc}'); mterm = MT.get(mc, f'{name}.{mc}')
                hyps = ['(hσ : 0 < σ)', f'(hσS : σ ≤ {name}.l2 + {name}.m2 + 1 - 3 * {DA})']; names = ['hσ', 'hσS']
                if IA: hyps += [f'(hα : {DA} ≤ α)', '(hα1 : α ≤ 1)']; names += ['hα', 'hα1']
                if IB: hyps += [f'(hβ : {DA} ≤ β)', '(hβ1 : β ≤ 1)']; names += ['hβ', 'hβ1']
                if lc in LT: hyps += [f'(hl1 : {name}.l1 ≤ {lterm})', f'(hl2 : {lterm} ≤ {name}.l2)']; names += ['hl1', 'hl2']
                if mc in MT: hyps += [f'(hm1 : {name}.m1 ≤ {mterm})', f'(hm2 : {mterm} ≤ {name}.m2)']; names += ['hm1', 'hm2']
                if IA: hyps += [f'(hdA : {mterm} - 3 * {D0} + 2 * α ≤ σ)', f'(hcA : {mterm} - α ≤ σ)']; names += ['hdA', 'hcA']
                if IB: hyps += [f'(hdB : {lterm} - 3 * {D0} + 2 * β ≤ σ)', f'(hcB : {lterm} - β ≤ σ)']; names += ['hdB', 'hcB']
                cn = f'{nm}_case'
                out.append(f'theorem {cn} ({" ".join(vs_)} : ℝ) {" ".join(hyps)} :\n'
                           f'    {name}.Phi {args} ≤ {name}.Bd {lterm} {mterm} {args} {inds} := by\n'
                           f'  have hq := {nm} {" ".join(vs_)} {hyp_proofs(gex, " ".join(names), name)}\n'
                           f'  have e : {name}.Bd {lterm} {mterm} {args} {inds} - {name}.Phi {args} = {qexpr} := by\n'
                           f'    simp only [{UNFP}, {name}]\n    (try norm_num) <;> ring\n  linarith\n')
                disp[(kind, lc, mc)] = (cn, names)
    out.append(f'theorem {name}_phys : {name}.PhysCondB {D0} {DA} := by')
    out.append(f'  apply physCondB_of_checks {name} {D0} {DA}')
    out.append('  · intro l m hl hm')
    out.append(f'    rcases hl with rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num [CellCert.z0, {name}]')
    out.append('  · intro l m hl hm σ h0 h1')
    out.append('    rcases hl with rfl | rfl <;> rcases hm with rfl | rfl')
    for lc in ('l1', 'l2'):
        for mc in ('m1', 'm2'):
            out.append(f'    · exact {disp[("PS", lc, mc)]} σ h0 h1')
    intro = {'PA': 'σ α hσ hσS hα hα1 l m hl hm hdA hcA', 'PB': 'σ β hσ hσS hβ hβ1 l m hl hm hdB hcB',
             'PAB': 'σ α β hσ hσS hα hα1 hβ hβ1 l m hl hm hdA hcA hdB hcB'}
    for kind, vs_, args, inds in specs:
        IA = 'α' in vs_; IB = 'β' in vs_
        lch = ['l1', 'l2'] + (['var', 'var2'] if IB else []); mch = ['m1', 'm2'] + (['var', 'var2'] if IA else [])
        out.append(f'  · intro {intro[kind]}')
        lpat = 'rfl | rfl' + (' | ⟨rfl, hl1, hl2⟩ | ⟨rfl, hl1, hl2⟩' if IB else '')
        mpat = 'rfl | rfl' + (' | ⟨rfl, hm1, hm2⟩ | ⟨rfl, hm1, hm2⟩' if IA else '')
        out.append(f'    rcases hl with {lpat} <;> rcases hm with {mpat}')
        for lc in lch:
            for mc in mch:
                cn, names = disp[(kind, lc, mc)]
                out.append(f'    · exact {cn} {" ".join(vs_)} {" ".join(names)}')
    return '\n'.join(out) + '\n'

def gen_phys_b(name, cert, d0, da, D0, DA):
    E = Emitter(); lemmas = {}
    for f in phys_facts_b(cert, d0, da):
        n = len(f['vs']); Q, c, c0 = to_Qc(f['q'], n)
        fname = f"{name}_{f['kind']}_{f['l']}_{f['m']}"
        nm, qexpr, gexprs = emit_fact(E, fname, f['vs'], f['A'], f['b'], f['q'], Q, c, c0)
        lemmas[(f['kind'], f['l'], f['m'])] = (nm, qexpr, gexprs, f['vs'])
    return '\n'.join(E.out) + '\n' + glue_phys_b(name, lemmas, D0, DA), E.count

# ---------- Bernstein facts for a band ----------
def bern_facts_b(cert, d0, da):
    C = exactC(cert); l1, l2, m1, m2 = C.cell; L_ = l2; Q = C.Q; rho = 1 - 3*da
    Psmax = max(C.f('Ps', m1), C.f('Ps', m2))
    top = max(Psmax + Q['s2x2']*X + Q['s2z2']*Z for X in (0, L_*L_) for Z in (m1*m1, m2*m2))/6 + SIG0**2
    s1z = sqrt_up(max(top, Fr(0)))
    n = 3; v0, v1, v2 = pvar(0, n), pvar(1, n), pvar(2, n)
    F = {}
    F['Fz'] = (vpc2.Gpoly_mu(C, n, v0, v1, v2, v2, -1), [(Fr(0), s1z), (Fr(0), L_), (m1, m2)])
    F['FB'] = (vpc2.Gpoly_mu(C, n, padd(padd(v2, pconst(rho, n)), v0, -1), v0, pmul(v2, v1), v2, -1),
               [(Fr(0), L_), (Fr(0), Fr(1)), (m1, m2)])
    n2 = 2; x2, z2 = pvar(0, n2), pvar(1, n2); sA = padd(pconst(L_ + rho, n2), z2, -1)
    F['FA1'] = (vpc2.Gpoly_mu(C, n2, sA, x2, z2, pconst(m1, n2), -1), [(Fr(0), L_), (Fr(0), m1)])
    F['FA2'] = (vpc2.Gpoly_mu(C, n2, sA, x2, z2, pconst(m2, n2), -1), [(Fr(0), L_), (Fr(0), m2)])
    F['FA3'] = (vpc2.Gpoly_mu(C, n2, sA, x2, z2, z2, -1), [(Fr(0), L_), (m1, m2)])
    for N, nm in ((Fr(63, 4), 'O1'), (Fr(230), 'O2')):
        F[nm] = (pscale(vpc2.objective_poly_param(C, N), Fr(-1)), [(l1, l2), (m1, m2), (da, d0)])
    return F, s1z

def emit_quadtree_b(out, name, k, P, p, box, tree, fuel, maxcalls, D0, DA):
    leaves = []
    def walk(node):
        if node[0] == 'pos':
            j = len(leaves) + 1; leaves.append(node[1]); return ('pos', j)
        if node[0] == 'out': return ('out',)
        return ('split', node[1], node[2], walk(node[3]), walk(node[4]))
    t = walk(tree); total = 0
    for j, b in enumerate(leaves, 1):
        B, c = emit_pos3(out, name, k, str(j), P, p, b, fuel, maxcalls); total += c
        (la, lb), (ma, mb) = b[0], b[1]
        out.append(f'theorem {name}_{k}_leaf{j} (l m δ : ℝ) (a1 : {L(la)} ≤ l) (a2 : l ≤ {L(lb)}) (a3 : {L(ma)} ≤ m)\n'
                   f'    (a4 : m ≤ {L(mb)}) (a5 : {DA} ≤ δ) (a6 : δ ≤ {D0}) : 0 < BernZ.eval3 {P} l m δ := by\n'
                   f'  have hm : {B}.Mem l m δ := by\n'
                   f'    rw [BernZ.Box3.mem_iff (by norm_num [{B}])]\n'
                   f'    norm_num [{B}]\n'
                   f'    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩\n'
                   f'  exact {name}_{k}_pos{j} l m δ hm\n')
    def tac(node, qn):
        if node[0] == 'out': return ['exfalso', 'linarith']
        if node[0] == 'pos':
            return [f'exact {name}_{k}_leaf{node[1]} l m δ (by linarith) (by linarith) (by linarith) (by linarith) h9 h10']
        _, ax, mid, l, r = node
        v = 'l' if ax == 0 else 'm'; q = f'q{qn}'
        lines = [f'rcases le_total {v} {L(mid)} with {q} | {q}']
        for sub in (l, r):
            st = tac(sub, qn + 1)
            lines.append('· ' + st[0]); lines += ['  ' + s for s in st[1:]]
        return lines
    (l1, l2), (m1, m2) = box[0], box[1]
    out.append(f'theorem {name}_{k}_all (l m δ : ℝ) (h1 : {L(l1)} ≤ l) (h2 : l ≤ {L(l2)}) (h3 : {L(m1)} ≤ m)\n'
               f'    (h4 : m ≤ {L(m2)}) (h6 : l ≤ m) (h7 : m ≤ 2 * l) (h8 : m ≤ 3) (h9 : {DA} ≤ δ) (h10 : δ ≤ {D0}) :\n'
               f'    0 < BernZ.eval3 {P} l m δ := by\n' + ''.join('  ' + s + '\n' for s in tac(t, 1)))
    return len(leaves), total

def emit_bern_b(name, cert, d0, da, D0, DA, maxcalls=48, fuel=30):
    F, s1z = bern_facts_b(cert, d0, da)
    out = []; qt = {}; info = {}
    RHO = f'(1 - 3 * {DA})'
    stmts = {
        'Fz': ('(s x z : ℝ)', f'BernZ.eval3 {{P}} s x z = {{D}} * {name}.G z s x z', UNF),
        'FB': ('(x zh m : ℝ)', f'BernZ.eval3 {{P}} x zh m = {{D}} * {name}.G m (m + {RHO} - x) x (m * zh)', UNF),
        'FA1': ('(x z : ℝ)', f'BernZ.eval2 {{P}} x z = {{D}} * {name}.G {name}.m1 ({name}.l2 + {RHO} - z) x z', UNF),
        'FA2': ('(x z : ℝ)', f'BernZ.eval2 {{P}} x z = {{D}} * {name}.G {name}.m2 ({name}.l2 + {RHO} - z) x z', UNF),
        'FA3': ('(x z : ℝ)', f'BernZ.eval2 {{P}} x z = {{D}} * {name}.G z ({name}.l2 + {RHO} - z) x z', UNF),
        'O1': ('(l m δ : ℝ)', f'BernZ.eval3 {{P}} l m δ = {{D}} * -{name}.obj l m δ (63 / 4)', UNFO),
        'O2': ('(l m δ : ℝ)', f'BernZ.eval3 {{P}} l m δ = {{D}} * -{name}.obj l m δ 230', UNFO)}
    for k, (p, box) in F.items():
        nv = len(box); arr, Dc = int_array(p, nv)
        P = f'{name}_{k}_p'
        out.append(f'def {P} : {"BernZ.Arr3" if nv == 3 else "List (List ℤ)"} := {lst(arr)}\n')
        if nv == 3:
            full_ok = plan(p, box, fuel=fuel + 12, maxcalls=maxcalls)[0]
            if full_ok:
                _, c = emit_pos3(out, name, k, '', P, p, box, fuel, maxcalls); info[k] = c
            else:
                assert k in ('O1', 'O2'), (name, k, 'full-box plan failed')
                tree = obj_quadtree(p, box)
                nl, c = emit_quadtree_b(out, name, k, P, p, box, tree, fuel, maxcalls, D0, DA); qt[k] = nl; info[k] = c
        else:
            a, h, Db = box_int(box); B = f'{name}_{k}_b'
            out.append(f'def {B} : BernZ.Box2 := ⟨{a[0]}, {h[0]}, {a[1]}, {h[1]}, {Db}⟩\n')
            tr = cover2_plan(p, box, maxcalls * 2)
            cnt = [0]
            def emit_tree(node, bexpr):
                cnt[0] += 1; nm = f'{name}_{k}_t{cnt[0]}'
                if node[0] == 'leaf':
                    out.append(f'theorem {nm} : BernZ.PosOn2 {P} ({bexpr}) :=\n  BernZ.cover2_sound (by decide +kernel : '
                               f'BernZ.cover2 {P} {fuel} {node[1]} ({bexpr}) = true)\n')
                    return nm
                _, ax, l, r = node
                ln = emit_tree(l, f'(BernZ.splitBox2 ({bexpr}) {ax}).1'); rn = emit_tree(r, f'(BernZ.splitBox2 ({bexpr}) {ax}).2')
                out.append(f'theorem {nm} : BernZ.PosOn2 {P} ({bexpr}) := BernZ.PosOn2.split {ax} {ln} {rn}\n')
                return nm
            top = emit_tree(tr, B)
            out.append(f'theorem {name}_{k}_pos : BernZ.PosOn2 {P} {B} := {top}\n')
        binders, eq, unf = stmts[k]
        eqs = eq.replace('{P}', P).replace('{D}', L(Dc))
        evdef = 'BernZ.eval3' if nv == 3 else 'BernZ.eval2'
        out.append(f'theorem {name}_{k}_eval {binders} : {eqs} := by\n  simp [{evdef}, {P}]\n  simp only [{unf}, {name}]\n  ring\n')
    return '\n'.join(out), s1z, qt, info

def emit_facts_b(name, s1z, qt, D0, DA):
    out = []; RHO = f'(1 - 3 * {DA})'
    def mem3(k, vs, hyps):
        return (f'  have hm : {name}_{k}_b.Mem {vs} := by\n'
                f'    rw [BernZ.Box3.mem_iff (by norm_num [{name}_{k}_b])]\n'
                f'    norm_num [{name}_{k}_b]\n'
                f'    norm_num [{name}] at {hyps}\n'
                f'    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩\n')
    def mem2(k, vs, hyps):
        return (f'  have hm : {name}_{k}_b.Mem {vs} := by\n'
                f'    simp only [BernZ.Box2.Mem, {name}_{k}_b]\n'
                f'    norm_num [{name}] at {hyps} ⊢\n'
                f'    refine ⟨by linarith, by linarith, by linarith, by linarith⟩\n')
    out.append(f'theorem {name}_Fz : ∀ s x z, 0 ≤ s → s ≤ {L(s1z)} → 0 ≤ x → x ≤ {name}.l2 → {name}.m1 ≤ z → z ≤ {name}.m2 →\n'
               f'    0 ≤ {name}.G z s x z := by\n  intro s x z h1 h2 h3 h4 h5 h6\n' + mem3('Fz', 's x z', 'h4 h5 h6') +
               f'  have hp := {name}_Fz_pos s x z hm\n  rw [{name}_Fz_eval] at hp\n  nlinarith\n')
    out.append(f'theorem {name}_FB : ∀ x zh m, 0 ≤ x → x ≤ {name}.l2 → 0 ≤ zh → zh ≤ 1 → {name}.m1 ≤ m → m ≤ {name}.m2 →\n'
               f'    0 ≤ {name}.G m (m + {RHO} - x) x (m * zh) := by\n  intro x zh m h1 h2 h3 h4 h5 h6\n' +
               mem3('FB', 'x zh m', 'h2 h5 h6') +
               f'  have hp := {name}_FB_pos x zh m hm\n  rw [{name}_FB_eval] at hp\n  nlinarith\n')
    for k, mu, zlo, zhi in (('FA1', f'{name}.m1', '0 ≤ z', f'z ≤ {name}.m1'), ('FA2', f'{name}.m2', '0 ≤ z', f'z ≤ {name}.m2'),
                            ('FA3', 'z', f'{name}.m1 ≤ z', f'z ≤ {name}.m2')):
        out.append(f'theorem {name}_{k} : ∀ x z, 0 ≤ x → x ≤ {name}.l2 → {zlo} → {zhi} →\n'
                   f'    0 ≤ {name}.G {mu} ({name}.l2 + {RHO} - z) x z := by\n  intro x z h1 h2 h3 h4\n' +
                   mem2(k, 'x z', 'h2 h3 h4') +
                   f'  have hp := {name}_{k}_pos x z hm\n  rw [{name}_{k}_eval] at hp\n  nlinarith\n')
    def obj_branch(k):
        if k in qt:
            return (f'  · have hp : 0 < BernZ.eval3 {name}_{k}_p l m δ := by\n'
                    f'      norm_num [{name}] at h1 h2 h3 h4\n'
                    f'      exact {name}_{k}_all l m δ (by linarith) (by linarith) (by linarith) (by linarith) h6 h7 h8 h9 h10\n'
                    f'    rw [{name}_{k}_eval] at hp\n    nlinarith\n')
        return (f'  · have hm : {name}_{k}_b.Mem l m δ := by\n'
                f'      rw [BernZ.Box3.mem_iff (by norm_num [{name}_{k}_b])]\n'
                f'      norm_num [{name}_{k}_b]\n      norm_num [{name}] at h1 h2 h3 h4\n'
                f'      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩\n'
                f'    have hp := {name}_{k}_pos l m δ hm\n    rw [{name}_{k}_eval] at hp\n    nlinarith\n')
    out.append(f'theorem {name}_O : ∀ l m δ, {name}.l1 ≤ l → l ≤ {name}.l2 → {name}.m1 ≤ m → m ≤ {name}.m2 → 1 ≤ l → l ≤ m →\n'
               f'    m ≤ 2 * l → m ≤ 3 → {DA} ≤ δ → δ ≤ {D0} → {name}.obj l m δ (63 / 4) < 0 ∧ {name}.obj l m δ 230 < 0 := by\n'
               f'  intro l m δ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10\n  constructor\n' + obj_branch('O1') + obj_branch('O2'))
    return '\n'.join(out)

def emit_assembly_b(name, cert, s1z, R1, R2, D0, DA):
    c = [Fr(x) for x in cert['cell']]
    return (f'/-- No sorted extremal failure has `(|A|/R, |B|/R)` in this cell when `{R1} ≤ R ≤ {R2}` and\n'
            f'`63 R ≤ 4p ≤ 920 R`. -/\n'
            f'theorem {name}_false {{p : ℕ}} [Fact p.Prime] {{A B C : Finset (ZMod p)}} (h : Extremal A B C)\n'
            f'    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (R : ℝ) (hRdef : R = (trioR A B C : ℝ) + 3)\n'
            f'    (hcell : {L(c[0])} * R ≤ A.card ∧ (A.card : ℝ) ≤ {L(c[1])} * R ∧ {L(c[2])} * R ≤ B.card ∧\n'
            f'      (B.card : ℝ) ≤ {L(c[3])} * R)\n'
            f'    (hR1 : ({R1} : ℝ) ≤ R) (hR2 : R ≤ {R2}) (hp1 : 63 * R ≤ 4 * p) (hp2 : (p : ℝ) ≤ 230 * R) : False :=\n'
            f'  Extremal.cellband_false h hab hbc {name} {D0} {DA} R hRdef (by simp only [{name}]; exact hcell)\n'
            f'    (by linarith) (by linarith) hp1 hp2 {name}_w\n'
            f'    (fourierCondB_of_checks {name} (1 - 3 * {DA}) {L(SIG0)} {L(s1z)} {name}_Fin_m1 {name}_Fin_m2\n'
            f'      {name}_Fin0_m1 {name}_Fin0_m2 (by norm_num) {name}_hs1z {name}_Fz {name}_FB {name}_FA1 {name}_FA2\n'
            f'      {name}_FA3)\n'
            f'    {name}_phys {name}_z\n'
            f'    (objCondB_of_ends {name} {D0} {DA} (fun l m h1 h2 h3 h4 => ({name}_z l m h1 h2 h3 h4).1) {name}_O)\n')

HDR = ("import LowDensity.LargePrime.CellBand\nimport LowDensity.LargePrime.BernZ\n"
       "set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n"
       "set_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\n"
       "set_option Elab.async false\nset_option maxHeartbeats 1000000\n\n")

def gen_one(k, rec, outdir):
    t0 = time.time(); name = f'band{k}'; cert = rec['cert']; R1, R2 = rec['band']
    d0, da = Fr(1, R1), Fr(1, R2); D0, DA = f'(1 / {R1} : ℝ)', f'(1 / {R2} : ℝ)'
    C = exactC(cert)
    phys, cnt = gen_phys_b(name, cert, d0, da, D0, DA)
    E = Emitter()
    emit_inner(E, name, cert, 'm1', C, C.cell[2]); emit_inner(E, name, cert, 'm2', C, C.cell[3])
    emit_fin0(E, name, 'm1', C, C.cell[2]); emit_fin0(E, name, 'm2', C, C.cell[3])
    emit_hs1z(E, name, C); emit_zw(E, name)
    bern, s1z, qt, info = emit_bern_b(name, cert, d0, da, D0, DA)
    body = '\n'.join(E.out)
    assert f'≤ {L(s1z)} ^ 2' in body, (k, 's1z mismatch')
    facts = emit_facts_b(name, s1z, qt, D0, DA)
    asm = emit_assembly_b(name, cert, s1z, R1, R2, D0, DA)
    cl = cert['cell']
    doc = (f"/-! Banded record {k} of Theorem S2 (largeprime/SMALL.md §3; generated from\n"
           f"largeprime/scripts/small/leanband/records.json by gen_band.py): the cell\n"
           f"[{cl[0]}, {cl[1]}] × [{cl[2]}, {cl[3]}] for {R1} ≤ R ≤ {R2}. Proves `{name}_false`. -/\n\n")
    out = (HDR + doc + 'namespace LowDensity\nopen CellCert\n\n' + cellcert_def(name, cert) + '\n\n' + phys + '\n' + body +
           '\n' + bern + '\n' + facts + '\n' + asm + '\nend LowDensity\n')
    open(os.path.join(outdir, f'B{k}.lean'), 'w').write(out)
    return dict(k=k, lines=out.count('\n'), bern_calls=sum(info.values()), quadtree=qt, secs=round(time.time() - t0))

if __name__ == '__main__':
    recs = json.load(open(sys.argv[1])); outdir = sys.argv[2]; os.makedirs(outdir, exist_ok=True)
    idx = [int(a) for a in sys.argv[3:]] or range(len(recs))
    for k in idx:
        try:
            print(json.dumps(gen_one(k, recs[k], outdir)), flush=True)
        except Exception as ex:
            print(json.dumps(dict(k=k, error=repr(ex)[:400])), flush=True)
