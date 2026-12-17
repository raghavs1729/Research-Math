import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Lean emission for the Bernstein-checked facts of a cell (Fz, FB, FA1-3, objective) using BernZ."""
import sys, json
from fractions import Fraction as Fr
from math import lcm
from bernfacts import bern_facts
from bernplan import plan, box_int, check
from mpoly import degs
from genphys import L
from gen_inner import SIG0

def int_array(p, nvars):
    den = 1
    for v in p.values(): den = lcm(den, v.denominator)
    ds = degs(p, nvars)
    if nvars == 3:
        arr = [[[int(p.get((i, j, k), Fr(0))*den) for k in range(ds[2]+1)] for j in range(ds[1]+1)] for i in range(ds[0]+1)]
    else:
        arr = [[int(p.get((i, j), Fr(0))*den) for j in range(ds[1]+1)] for i in range(ds[0]+1)]
    return arr, den

def lst(a): return '[' + ', '.join(lst(x) if isinstance(x, list) else str(x) for x in a) + ']'

def cover2_plan(p, box, maxcalls):
    ds = [max(d, 1) for d in degs(p, 2)]
    def calls(n, ax, b):
        c = [0]
        def rec(n, ax, b):
            c[0] += 1
            if check(p, b, ds): return True
            if n == 0: return False
            k = ax % 2; lo, hi = b[k]; mid = (lo + hi)/2
            l = b[:k] + ((lo, mid),) + b[k+1:]; r = b[:k] + ((mid, hi),) + b[k+1:]
            return rec(n-1, ax+1, l) and rec(n-1, ax+1, r)
        ok = rec(n, ax, b); return ok, c[0]
    # recursive manual splitting until each piece fits
    def tree(b, ax, depth):
        ok, c = calls(30, ax, b)
        assert ok
        if c <= maxcalls: return ('leaf', ax)
        k = ax % 2; lo, hi = b[k]; mid = (lo + hi)/2
        l = b[:k] + ((lo, mid),) + b[k+1:]; r = b[:k] + ((mid, hi),) + b[k+1:]
        return ('split', ax, tree(l, ax + 1, depth + 1), tree(r, ax + 1, depth + 1))
    return tree(tuple(box), 0, 0)

UNF = 'CellCert.G, CellCert.Ps, CellCert.Px, CellCert.Pz, CellCert.w'
UNFO = 'CellCert.obj, CellCert.Phi, CellCert.Q4, CellCert.ya, CellCert.yb, CellCert.yc, CellCert.z0, CellCert.zA, CellCert.zB, CellCert.zD, CellCert.Ps, CellCert.Px, CellCert.Pz, CellCert.w'

def emit_bern(name, cert, maxcalls=48, fuel=30):
    F, s1z = bern_facts(cert)
    out = []
    stmts = {
        'Fz': ('(s x z : ℝ)', f'BernZ.eval3 {{P}} s x z = {{D}} * {name}.G z s x z', UNF),
        'FB': ('(x zh m : ℝ)', f'BernZ.eval3 {{P}} x zh m = {{D}} * {name}.G m (m + 1 - x) x (m * zh)', UNF),
        'FA1': ('(x z : ℝ)', f'BernZ.eval2 {{P}} x z = {{D}} * {name}.G {name}.m1 ({name}.l2 + 1 - z) x z', UNF),
        'FA2': ('(x z : ℝ)', f'BernZ.eval2 {{P}} x z = {{D}} * {name}.G {name}.m2 ({name}.l2 + 1 - z) x z', UNF),
        'FA3': ('(x z : ℝ)', f'BernZ.eval2 {{P}} x z = {{D}} * {name}.G z ({name}.l2 + 1 - z) x z', UNF),
        'O1': ('(l m δ : ℝ)', f'BernZ.eval3 {{P}} l m δ = {{D}} * -{name}.obj l m δ (63 / 4)', UNFO),
        'O2': ('(l m δ : ℝ)', f'BernZ.eval3 {{P}} l m δ = {{D}} * -{name}.obj l m δ 230', UNFO)}
    for k, (p, box) in F.items():
        nv = len(box); arr, Dc = int_array(p, nv); a, h, Db = box_int(box)
        P = f'{name}_{k}_p'; B = f'{name}_{k}_b'
        out.append(f'def {P} : {"BernZ.Arr3" if nv == 3 else "List (List ℤ)"} := {lst(arr)}\n')
        if nv == 3:
            out.append(f'def {B} : BernZ.Box3 := ⟨{a[0]}, {h[0]}, {a[1]}, {h[1]}, {a[2]}, {h[2]}, {Db}⟩\n')
            ok, calls, d, slices = plan(p, box, fuel=fuel + 12, maxcalls=maxcalls)
            assert ok, (k, 'plan failed')
            for t, (i, j, c) in enumerate(slices):
                out.append(f'theorem {name}_{k}_s{t} : BernZ.coverSlice {P} {fuel} {d} 0 {B} {i} {j} = true := by decide +kernel\n')
            # chain
            chain = f'BernZ.coverSlice_sound {name}_{k}_s{len(slices)-1}'
            for t in range(len(slices) - 2, -1, -1):
                i, j, c = slices[t]; jn = slices[t][1]
                chain = f'BernZ.SliceOK.trans (j := {jn}) (by norm_num) (by norm_num) (BernZ.coverSlice_sound {name}_{k}_s{t}) ({chain})'
            out.append(f'theorem {name}_{k}_pos : BernZ.PosOn {P} {B} :=\n  BernZ.SliceOK.posOn ({chain})\n')
        else:
            out.append(f'def {B} : BernZ.Box2 := ⟨{a[0]}, {h[0]}, {a[1]}, {h[1]}, {Db}⟩\n')
            tr = cover2_plan(p, box, maxcalls * 2)
            cnt = [0]
            def emit_tree(node, bexpr):
                cnt[0] += 1; nm = f'{name}_{k}_t{cnt[0]}'
                if node[0] == 'leaf':
                    out.append(f'theorem {nm} : BernZ.PosOn2 {P} ({bexpr}) :=\n  BernZ.cover2_sound (by decide +kernel : BernZ.cover2 {P} {fuel} {node[1]} ({bexpr}) = true)\n')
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
    return '\n'.join(out), s1z

if __name__ == '__main__':
    ci = int(sys.argv[1]); name = f'cell{ci}'
    D = json.load(open((ROOT + '/cover/cells.json')))
    body, s1z = emit_bern(name, D['cells'][ci]['cert'])
    open(f'B{ci}.part', 'w').write(body)
    print('s1z', s1z, 'lines', body.count('\n'))

def emit_facts(name, s1z, d0='(1/3000 : ℝ)'):
    out = []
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
    tail = ('  by_contra hneg\n  push Not at hneg\n'
            '  have h0 : (0 : ℝ) < {D} := by norm_num\n  nlinarith\n')
    out.append(f'theorem {name}_Fz : ∀ s x z, 0 ≤ s → s ≤ {L(s1z)} → 0 ≤ x → x ≤ {name}.l2 → {name}.m1 ≤ z → z ≤ {name}.m2 →\n'
               f'    0 ≤ {name}.G z s x z := by\n  intro s x z h1 h2 h3 h4 h5 h6\n' + mem3('Fz', 's x z', 'h4 h5 h6') +
               f'  have hp := {name}_Fz_pos s x z hm\n  rw [{name}_Fz_eval] at hp\n  nlinarith\n')
    out.append(f'theorem {name}_FB : ∀ x zh m, 0 ≤ x → x ≤ {name}.l2 → 0 ≤ zh → zh ≤ 1 → {name}.m1 ≤ m → m ≤ {name}.m2 →\n'
               f'    0 ≤ {name}.G m (m + 1 - x) x (m * zh) := by\n  intro x zh m h1 h2 h3 h4 h5 h6\n' + mem3('FB', 'x zh m', 'h2 h5 h6') +
               f'  have hp := {name}_FB_pos x zh m hm\n  rw [{name}_FB_eval] at hp\n  nlinarith\n')
    for k, mu, zlo, zhi in (('FA1', f'{name}.m1', '0 ≤ z', f'z ≤ {name}.m1'), ('FA2', f'{name}.m2', '0 ≤ z', f'z ≤ {name}.m2'),
                            ('FA3', 'z', f'{name}.m1 ≤ z', f'z ≤ {name}.m2')):
        out.append(f'theorem {name}_{k} : ∀ x z, 0 ≤ x → x ≤ {name}.l2 → {zlo} → {zhi} →\n'
                   f'    0 ≤ {name}.G {mu} ({name}.l2 + 1 - z) x z := by\n  intro x z h1 h2 h3 h4\n' + mem2(k, 'x z', 'h2 h3 h4') +
                   f'  have hp := {name}_{k}_pos x z hm\n  rw [{name}_{k}_eval] at hp\n  nlinarith\n')
    out.append(f'theorem {name}_O : ∀ l m δ, {name}.l1 ≤ l → l ≤ {name}.l2 → {name}.m1 ≤ m → m ≤ {name}.m2 → 1 ≤ l → l ≤ m →\n'
               f'    m ≤ 2 * l → m ≤ 3 → 0 ≤ δ → δ ≤ {d0} → {name}.obj l m δ (63 / 4) < 0 ∧ {name}.obj l m δ 230 < 0 := by\n'
               f'  intro l m δ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10\n  constructor\n'
               + ''.join(f'  · have hm : {name}_{k}_b.Mem l m δ := by\n'
                         f'      rw [BernZ.Box3.mem_iff (by norm_num [{name}_{k}_b])]\n'
                         f'      norm_num [{name}_{k}_b]\n      norm_num [{name}] at h1 h2 h3 h4\n'
                         f'      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩\n'
                         f'    have hp := {name}_{k}_pos l m δ hm\n    rw [{name}_{k}_eval] at hp\n    nlinarith\n' for k in ('O1', 'O2')))
    return '\n'.join(out)

def emit_assembly(name, cert, s1z, d0='(1/3000 : ℝ)'):
    c = [Fr(x) for x in cert['cell']]
    return (f'theorem {name}_false {{p : ℕ}} [Fact p.Prime] {{A B C : Finset (ZMod p)}} (h : Extremal A B C)\n'
            f'    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (R : ℝ) (hRdef : R = (trioR A B C : ℝ) + 3)\n'
            f'    (hcell : {L(c[0])} * R ≤ A.card ∧ (A.card : ℝ) ≤ {L(c[1])} * R ∧ {L(c[2])} * R ≤ B.card ∧\n'
            f'      (B.card : ℝ) ≤ {L(c[3])} * R)\n'
            f'    (hR : 1 ≤ {d0} * R) (hp1 : 63 * R ≤ 4 * p) (hp2 : (p : ℝ) ≤ 230 * R) : False :=\n'
            f'  Extremal.cell_false h hab hbc {name} {d0} R hRdef (by simp only [{name}]; exact hcell) hR hp1 hp2 {name}_w\n'
            f'    (fourierCond_of_checks {name} {L(SIG0)} {L(s1z)} {name}_Fin_m1 {name}_Fin_m2 {name}_Fin0_m1 {name}_Fin0_m2\n'
            f'      (by norm_num) {name}_hs1z {name}_Fz {name}_FB {name}_FA1 {name}_FA2 {name}_FA3)\n'
            f'    {name}_phys {name}_z\n'
            f'    (objCond_of_ends {name} {d0} (fun l m h1 h2 h3 h4 => ({name}_z l m h1 h2 h3 h4).1) {name}_O)\n')

def obj_quadtree(p, box, maxdepth=10):
    """(lam, mu) quadtree over box[0] x box[1] (delta = box[2] kept whole). Leaves: ('out',) if the sub-box misses
    {mu <= 2 lam} (the only region side that can fail here) or {lam <= mu}, or ('pos', subbox) if BernZ-plannable."""
    def misses(b):
        (la, lb), (ma, mb) = b[0], b[1]
        return ma > 2*lb or mb < la or ma > 3
    def rec(b, depth):
        if misses(b): return ('out', b)
        ok, calls, d, slices = plan(p, b)
        if ok: return ('pos', b)
        if depth >= maxdepth: raise ValueError(('objective quadtree depth', b))
        k = 0 if (b[0][1] - b[0][0]) >= (b[1][1] - b[1][0]) else 1
        lo, hi = b[k]; mid = (lo + hi)/2
        l = b[:k] + ((lo, mid),) + b[k+1:]; r = b[:k] + ((mid, hi),) + b[k+1:]
        return ('split', k, mid, rec(l, depth + 1), rec(r, depth + 1))
    return rec(tuple(box), 0)
