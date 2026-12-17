"""Lean generation for the inner Fourier facts Fin1/Fin2 (+ Fin01/Fin02, hs1z, ZCond, WNonpos) of a cell."""
import sys, json, math
from fractions import Fraction as Fr
from genphys import *
import vpc2

SIG0 = Fr(1, 20)

def exactC(cert):
    C = vpc2.Cert.from_export(cert); C.rho = Fr(1); return C

def H_qp(C, mu, kappa, box, Psmax):
    """H_{mu,kappa}(S,X,Z) on box /\\ {6S <= Psmax + s2x2 X + s2z2 Z + 6 sig0^2}: (Q, c, c0, A, b)"""
    Q = C.Q; Ps, Px, Pz, w = (C.f(k, mu) for k in ('Ps', 'Px', 'Pz', 'w'))
    xz = Q['x2z2'] - w*w/(4*kappa*Ps)
    M = [[Fr(-1), Q['s2x2']/2, Q['s2z2']/2], [Q['s2x2']/2, Q['x4'], xz/2], [Q['s2z2']/2, xz/2, Q['z4']]]
    (S0, S1), (X0, X1), (Z0, Z1) = box
    A = [[Fr(1),0,0],[Fr(-1),0,0],[0,Fr(1),0],[0,Fr(-1),0],[0,0,Fr(1)],[0,0,Fr(-1)],[Fr(-6), Q['s2x2'], Q['s2z2']]]
    b = [-S0, S1, -X0, X1, -Z0, Z1, Psmax + 6*SIG0**2]
    return M, [Ps - Ps*kappa, Px, Pz], Fr(0), [[Fr(x) for x in r] for r in A], b

def best_kappa(C, mu, box, Psmax):
    def val(k):
        M, c, c0, A, b = H_qp(C, mu, k, box, Psmax); r = vpc2.qp_min_polytope(M, c, c0, A, b)
        return r[0] if r is not None else Fr(10**9)
    a_, b_ = Fr(1, 1000), Fr(999, 1000)
    for _ in range(24):
        c1 = a_ + (b_ - a_)*Fr(382, 1000); c2 = a_ + (b_ - a_)*Fr(618, 1000)
        if val(c1) < val(c2): a_ = c1
        else: b_ = c2
    k = Fr((a_ + b_)/2).limit_denominator(10**4); return k, val(k)

def inner_tree(C, mu, Psmax, box, root, depth=0, maxdepth=14):
    k, v = best_kappa(C, mu, box, Psmax)
    if v >= 0:
        M, c, c0, A, b = H_qp(C, mu, k, box, Psmax)
        mn = vpc2.qp_min_polytope(M, c, c0, A, b)
        if mn is None: return ('empty', box)
        cert = qpcert.certificate(M, c, c0, A, b, center=mn[1])
        if cert is not None:
            assert qpall.verify_cert(M, c, c0, A, b, cert)
            return ('leaf', box, k, cert, M, c, c0, A, b)
    if depth >= maxdepth: raise ValueError(('inner depth', box, float(v)))
    widths = [(box[i][1] - box[i][0]) / ((root[i][1] - root[i][0]) or 1) for i in range(3)]
    i = max(range(3), key=lambda t: widths[t]); mid = (box[i][0] + box[i][1])/2
    l = inner_tree(C, mu, Psmax, box[:i] + ((box[i][0], mid),) + box[i+1:], root, depth + 1, maxdepth)
    r = inner_tree(C, mu, Psmax, box[:i] + ((mid, box[i][1]),) + box[i+1:], root, depth + 1, maxdepth)
    return ('split', i, mid, l, r)

UNF_G = 'CellCert.H, CellCert.Ps, CellCert.Px, CellCert.Pz, CellCert.w'

def emit_inner(E, name, cell, mu_name, C, mu):
    l1, l2, m1, m2 = C.cell; L = l2; Q = C.Q
    Psmax = max(C.f('Ps', m1), C.f('Ps', m2))
    top = max(Psmax + Q['s2x2']*X + Q['s2z2']*Z for X in (0, L*L) for Z in (0, mu*mu))/6 + SIG0**2
    Stop = max(top, Fr(0))
    root = ((Fr(0), Stop), (Fr(0), L*L), (Fr(0), mu*mu))
    tree = inner_tree(C, mu, Psmax, root, root)
    sq = ['s ^ 2', 'x ^ 2', 'z ^ 2']
    cut = linexpr([Fr(-6), Q['s2x2'], Q['s2z2']], Psmax + 6*SIG0**2, sq)
    def box_h(box):
        return ' '.join(f'(lo{i} : 0 ≤ {sq[i]} - {L_(box[i][0])}) (hi{i} : 0 ≤ {L_(box[i][1])} - {sq[i]})' for i in range(3))
    common = f'(s x z : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (hz : 0 ≤ z) (hcut : 0 ≤ {cut})'
    goal = f'0 ≤ {name}.G {name}.{mu_name} s x z'
    def gen(node):
        nm = E.fresh(f'{name}_in_{mu_name}')
        if node[0] == 'empty':
            box = node[1]
            E.out.append(f'theorem {nm} {common} {box_h(box)} : {goal} := by\n  exfalso\n  linarith\n'); return nm, box
        if node[0] == 'leaf':
            _, box, k, cert, M, c, c0, A, b = node
            gn = [linexpr(A[i], b[i], sq) for i in range(len(A))]
            gn += [g for i in range(3) for g in (f'({sq[i]} - {L_(box[i][0])})', f'({L_(box[i][1])} - {sq[i]})')]
            rhs, _ = cert_rhs(cert, A, b, sq, gn)
            atoms = ' '.join(f'(g{i} : 0 ≤ {linexpr(A[i], b[i], sq)} := by linarith)' for i in range(len(A)))
            haves = '\n'.join(f'  have g{i} : 0 ≤ {linexpr(A[i], b[i], sq)} := by linarith' for i in range(len(A)))
            E.out.append(
                f'theorem {nm} {common} {box_h(box)} : {goal} := by\n'
                f'  have hH := {name}.H_le_G (m := {name}.{mu_name}) (κ := {L_(k)}) (by norm_num [CellCert.Ps, {name}]) (by norm_num) s x z\n'
                f'{haves}\n'
                f'  have e : {name}.H {name}.{mu_name} {L_(k)} (s ^ 2) (x ^ 2) (z ^ 2) = {rhs} := by\n'
                f'    simp only [{UNF_G}, {name}]\n    ring\n'
                f'  have hR : 0 ≤ {rhs} := by positivity\n  linarith\n')
            return nm, box
        _, i, mid, l, r = node
        ln, lb = gen(l); rn, rb = gen(r)
        box = lb[:i] + ((lb[i][0], rb[i][1]),) + lb[i+1:]
        args = ' '.join('(by linarith) (by linarith)' for _ in range(3))
        E.out.append(f'theorem {nm} {common} {box_h(box)} : {goal} := by\n'
                     f'  rcases le_total ({sq[i]}) {L_(mid)} with hk | hk\n'
                     f'  · exact {ln} s x z hs hx hz hcut {args}\n  · exact {rn} s x z hs hx hz hcut {args}\n')
        return nm, box
    topn, _ = gen(tree)
    # Fin lemma in the exact form of fourierCond_of_checks
    fin = f'{name}_Fin_{mu_name}'
    zb = f'{name}.{mu_name}'
    E.out.append(
        f'theorem {fin} : ∀ s x z, 0 ≤ s → 0 ≤ x → x ≤ {name}.l2 → 0 ≤ z → z ≤ {zb} →\n'
        f'    s ^ 2 ≤ {name}.Bhat x z / 6 + {L_(SIG0)} ^ 2 → 0 ≤ {name}.G {zb} s x z := by\n'
        f'  intro s x z hs hx hxl hz hzm hin\n'
        f'  have hB : {name}.Bhat x z = {L_(Psmax)} + {L_(Q["s2x2"])} * x ^ 2 + {L_(Q["s2z2"])} * z ^ 2 := by\n'
        f'    simp only [CellCert.Bhat, CellCert.Ps, {name}]\n    norm_num\n'
        f'  have hxl\' : x ≤ {L_(L)} := by norm_num [{name}] at hxl; linarith\n'
        f'  have hzm\' : z ≤ {L_(mu)} := by norm_num [{name}] at hzm; linarith\n'
        f'  have hX : x ^ 2 ≤ {L_(L*L)} := by nlinarith\n'
        f'  have hZ : z ^ 2 ≤ {L_(mu*mu)} := by nlinarith\n'
        f'  rw [hB] at hin\n'
        f'  have hs2 := sq_nonneg s\n  have hx2 := sq_nonneg x\n  have hz2 := sq_nonneg z\n'
        f'  exact {topn} s x z hs hx hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)\n')
    return fin

def L_(q): return L(q)
