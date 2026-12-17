import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Complete Lean file of every cell: A part (CellCert, PhysCond, inner Fourier, Fin0, hs1z, Z/W) + Bernstein facts
(with an (l, m) quadtree restricted to the region for objective facts whose full box fails) + assembly."""
import sys, json, os, time
from fractions import Fraction as Fr
from bernfacts import bern_facts
from bernplan import plan, box_int
from genphys import L
from gen_bern import int_array, lst, cover2_plan, UNF, UNFO, emit_assembly, obj_quadtree

D0 = '(1/3000 : ℝ)'

def emit_pos3(out, name, k, tag, P, p, box, fuel, maxcalls):
    a, h, Db = box_int(box)
    B = f'{name}_{k}_b{tag}'
    out.append(f'def {B} : BernZ.Box3 := ⟨{a[0]}, {h[0]}, {a[1]}, {h[1]}, {a[2]}, {h[2]}, {Db}⟩\n')
    ok, calls, d, slices = plan(p, box, fuel=fuel + 12, maxcalls=maxcalls)
    assert ok, (name, k, tag, 'plan failed')
    for t, (i, j, c) in enumerate(slices):
        out.append(f'theorem {name}_{k}{tag}_s{t} : BernZ.coverSlice {P} {fuel} {d} 0 {B} {i} {j} = true := by decide +kernel\n')
    chain = f'BernZ.coverSlice_sound {name}_{k}{tag}_s{len(slices)-1}'
    for t in range(len(slices) - 2, -1, -1):
        i, j, c = slices[t]
        chain = f'BernZ.SliceOK.trans (j := {j}) (by norm_num) (by norm_num) (BernZ.coverSlice_sound {name}_{k}{tag}_s{t}) ({chain})'
    out.append(f'theorem {name}_{k}_pos{tag} : BernZ.PosOn {P} {B} :=\n  BernZ.SliceOK.posOn ({chain})\n')
    return B, calls

def emit_quadtree(out, name, k, P, p, box, tree, fuel, maxcalls):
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
                   f'    (a4 : m ≤ {L(mb)}) (a5 : 0 ≤ δ) (a6 : δ ≤ {D0}) : 0 < BernZ.eval3 {P} l m δ := by\n'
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
               f'    (h4 : m ≤ {L(m2)}) (h6 : l ≤ m) (h7 : m ≤ 2 * l) (h8 : m ≤ 3) (h9 : 0 ≤ δ) (h10 : δ ≤ {D0}) :\n'
               f'    0 < BernZ.eval3 {P} l m δ := by\n' + ''.join('  ' + s + '\n' for s in tac(t, 1)))
    return len(leaves), total

def emit_bern2(name, cert, maxcalls=48, fuel=30):
    F, s1z = bern_facts(cert)
    out = []; qt = {}; info = {}
    stmts = {
        'Fz': ('(s x z : ℝ)', f'BernZ.eval3 {{P}} s x z = {{D}} * {name}.G z s x z', UNF),
        'FB': ('(x zh m : ℝ)', f'BernZ.eval3 {{P}} x zh m = {{D}} * {name}.G m (m + 1 - x) x (m * zh)', UNF),
        'FA1': ('(x z : ℝ)', f'BernZ.eval2 {{P}} x z = {{D}} * {name}.G {name}.m1 ({name}.l2 + 1 - z) x z', UNF),
        'FA2': ('(x z : ℝ)', f'BernZ.eval2 {{P}} x z = {{D}} * {name}.G {name}.m2 ({name}.l2 + 1 - z) x z', UNF),
        'FA3': ('(x z : ℝ)', f'BernZ.eval2 {{P}} x z = {{D}} * {name}.G z ({name}.l2 + 1 - z) x z', UNF),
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
                nl, c = emit_quadtree(out, name, k, P, p, box, tree, fuel, maxcalls); qt[k] = nl; info[k] = c
        else:
            a, h, Db = box_int(box); B = f'{name}_{k}_b'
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
    return '\n'.join(out), s1z, qt, info

def emit_facts2(name, s1z, qt):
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
               f'    m ≤ 2 * l → m ≤ 3 → 0 ≤ δ → δ ≤ {D0} → {name}.obj l m δ (63 / 4) < 0 ∧ {name}.obj l m δ 230 < 0 := by\n'
               f'  intro l m δ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10\n  constructor\n' + obj_branch('O1') + obj_branch('O2'))
    return '\n'.join(out)

HDR = ("import LowDensity.LargePrime.Cell\nimport LowDensity.LargePrime.BernZ\n"
       "set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n"
       "set_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\n"
       "set_option Elab.async false\nset_option maxHeartbeats 1000000\n\n")

if __name__ == '__main__':
    Dj = json.load(open((ROOT + '/cover/cells.json')))
    outdir = sys.argv[1]; idx = [int(a) for a in sys.argv[2:]] or range(len(Dj['cells']))
    os.makedirs(outdir, exist_ok=True)
    for ci in idx:
        t0 = time.time(); name = f'cell{ci}'; cert = Dj['cells'][ci]['cert']
        A = open(f'A/C{ci}A.lean').read()
        body = A.split('namespace LowDensity\nopen CellCert\n\n', 1)[1].rsplit('end LowDensity', 1)[0]
        bern, s1z, qt, info = emit_bern2(name, cert)
        assert f'≤ {L(s1z)} ^ 2' in body, (ci, 's1z mismatch with A part')
        facts = emit_facts2(name, s1z, qt)
        asm = emit_assembly(name, cert, s1z)
        doc = (f"/-! Cell {ci} of the Theorem E cover (generated from largeprime/cover/cells.json by\n"
               f"largeprime/scripts/cover/leangen). Proves `{name}_false`: no extremal failure has its scaled sizes\n"
               f"in this cell when 63R ≤ 4p, p ≤ 230R and R ≥ 3000. -/\n\n")
        out = HDR + doc + 'namespace LowDensity\nopen CellCert\n\n' + body + '\n' + bern + '\n' + facts + '\n' + asm + '\nend LowDensity\n'
        open(os.path.join(outdir, f'C{ci}.lean'), 'w').write(out)
        print(f'cell {ci}: ok lines={out.count(chr(10))} bern_calls={sum(info.values())} quadtree={qt} ({time.time()-t0:.0f}s)', flush=True)
