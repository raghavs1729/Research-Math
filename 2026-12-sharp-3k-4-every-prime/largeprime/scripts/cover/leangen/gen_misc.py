"""Small per-cell facts: Fin0 (F1'), hs1z, ZCond, WNonpos."""
import math
from fractions import Fraction as Fr
from genphys import *
from gen_inner import SIG0, L_

def sqrt_up(q, den=2**20):
    r = Fr(math.ceil(math.sqrt(float(q))*den) + 1, den)
    while r*r < q: r += Fr(1, den)
    return r

def emit_fin0(E, name, mu_name, C, mu):
    l1, l2, m1, m2 = C.cell; L = l2; Q = C.Q
    Psmax = max(C.f('Ps', m1), C.f('Ps', m2))
    nm = f'{name}_Fin0_{mu_name}'; zb = f'{name}.{mu_name}'
    stmt = (f'theorem {nm} : ∀ x z, 0 ≤ x → x ≤ {name}.l2 → 0 ≤ z → z ≤ {zb} → '
            f'{name}.Bhat x z / 6 + {L_(SIG0)} ^ 2 < 0 → 0 ≤ {name}.G {zb} 0 x z := by\n')
    covered = min(Psmax + Q['s2x2']*X + Q['s2z2']*Z + 6*SIG0**2 for X in (0, L*L) for Z in (0, mu*mu)) >= 0
    if covered:
        E.out.append(stmt +
            f'  intro x z hx hxl hz hzm hneg\n  exfalso\n'
            f'  have := {name}.Bhat_nonneg_of_corners {L_(SIG0)} {zb} (by\n'
            f'    intro x z hx hz\n    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;>\n'
            f'      norm_num [CellCert.Bhat, CellCert.Ps, {name}]) x z hx hxl hz hzm\n  linarith\n')
        return nm
    # not covered: 0 <= Px X + Pz Z + x4 X^2 + z4 Z^2 + x2z2 X Z on [0,L^2] x [0,mu^2]
    vs = ['X', 'Z']
    q = P_add(P_scale(P_var(0, 2), C.f('Px', mu)), P_scale(P_var(1, 2), C.f('Pz', mu)), P_scale(P_mul(P_var(0, 2), P_var(0, 2)), Q['x4']),
              P_scale(P_mul(P_var(1, 2), P_var(1, 2)), Q['z4']), P_scale(P_mul(P_var(0, 2), P_var(1, 2)), Q['x2z2']))
    A = [[Fr(1), Fr(0)], [Fr(-1), Fr(0)], [Fr(0), Fr(1)], [Fr(0), Fr(-1)]]; b = [Fr(0), L*L, Fr(0), mu*mu]
    Qm, c, c0 = to_Qc(q, 2)
    fl, qexpr, gex = emit_fact(E, f'{nm}_qp', vs, A, b, q, Qm, c, c0)
    qx = qexpr.replace('X', '(x ^ 2)').replace('Z', '(z ^ 2)')
    E.out.append(stmt +
        f'  intro x z hx hxl hz hzm hneg\n'
        f'  have hxl\' : x ≤ {L_(L)} := by norm_num [{name}] at hxl; linarith\n'
        f'  have hzm\' : z ≤ {L_(mu)} := by norm_num [{name}] at hzm; linarith\n'
        f'  have hq := {fl} (x ^ 2) (z ^ 2) (by positivity) (by nlinarith) (by positivity) (by nlinarith)\n'
        f'  have e : {name}.G {zb} 0 x z = {qx} := by\n    simp only [CellCert.G, CellCert.Ps, CellCert.Px, CellCert.Pz, CellCert.w, {name}]\n    ring\n'
        f'  linarith\n')
    return nm

def emit_hs1z(E, name, C):
    l1, l2, m1, m2 = C.cell; L = l2; Q = C.Q
    Psmax = max(C.f('Ps', m1), C.f('Ps', m2))
    top = max(Psmax + Q['s2x2']*X + Q['s2z2']*Z for X in (0, L*L) for Z in (m1*m1, m2*m2))/6 + SIG0**2
    s1z = sqrt_up(max(top, Fr(0)))
    nm = f'{name}_hs1z'
    E.out.append(
        f'theorem {nm} : ∀ x z, 0 ≤ x → x ≤ {name}.l2 → {name}.m1 ≤ z → z ≤ {name}.m2 →\n'
        f'    {name}.Bhat x z / 6 + {L_(SIG0)} ^ 2 ≤ {L_(s1z)} ^ 2 :=\n'
        f'  {name}.hs1z_of_corners {L_(SIG0)} {L_(s1z)} (by norm_num [{name}]) (by\n'
        f'    intro x z hx hz\n    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;>\n'
        f'      norm_num [CellCert.Bhat, CellCert.Ps, {name}])\n')
    return nm, s1z

def emit_zw(E, name):
    E.out.append(
        f'theorem {name}_z : {name}.ZCond :=\n  {name}.zCond_of_corners (by\n'
        f'    intro l m hl hm\n    rcases hl with rfl | rfl <;> rcases hm with rfl | rfl <;>\n'
        f'      norm_num [CellCert.z0, CellCert.zA, CellCert.zB, CellCert.zD, {name}])\n')
    E.out.append(
        f'theorem {name}_w : {name}.WNonpos :=\n  {name}.wNonpos_of_ends (by norm_num [CellCert.w, {name}]) (by norm_num [CellCert.w, {name}])\n')
