"""Lean glue: cellN.PhysCond d0 from the generated fact lemmas; one lemma per case, then dispatch."""
UNF = 'CellCert.Bd, CellCert.Phi, CellCert.ya, CellCert.yb, CellCert.yc, CellCert.z0, CellCert.zA, CellCert.zB, CellCert.zD'

def hyp_proofs(gexprs, ctx_names, name):
    return ' '.join(f'(by norm_num [{name}] at {ctx_names} ⊢; linarith)' for _ in gexprs)

def glue_phys(name, lemmas, d0='(1/3000 : ℝ)'):
    L = []; disp = {}
    # PS cases
    for lc in ('l1', 'l2'):
        for mc in ('m1', 'm2'):
            nm, qexpr, gex, vs = lemmas[('PS', lc, mc)]
            lhs = (f'σ ^ 2 + {name}.yc {name}.{lc} {name}.{mc} * σ + ({name}.z0 {name}.{lc} {name}.{mc} + {name}.zA {name}.{lc} {name}.{mc}'
                   f' + {name}.zB {name}.{lc} {name}.{mc} + {name}.zD {name}.{lc} {name}.{mc})')
            cn = f'{nm}_case'
            L.append(f'theorem {cn} (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ {name}.l2 + {name}.m2 + 1) : 0 ≤ {lhs} := by\n'
                     f'  have hq := {nm} σ {hyp_proofs(gex, "h0 h1", name)}\n'
                     f'  have e : {lhs} = {qexpr} := by\n    simp only [{UNF}, {name}]\n    (try norm_num) <;> ring\n  linarith\n')
            disp[('PS', lc, mc)] = cn
    specs = [('PA', ['σ', 'α'], 'σ α 0', '1 1 0', ['l1', 'l2'], ['m1', 'm2', 'var']),
             ('PB', ['σ', 'β'], 'σ 0 β', '1 0 1', ['l1', 'l2', 'var'], ['m1', 'm2']),
             ('PAB', ['σ', 'α', 'β'], 'σ α β', '1 1 1', ['l1', 'l2', 'var'], ['m1', 'm2', 'var'])]
    for kind, vs_, args, inds, lch, mch in specs:
        IA = 'α' in vs_; IB = 'β' in vs_
        for lc in lch:
            for mc in mch:
                nm, qexpr, gex, vs = lemmas[(kind, lc, mc)]
                lterm = f'{name}.{lc}' if lc != 'var' else f'(σ + 3 * {d0} - 2 * β)'
                mterm = f'{name}.{mc}' if mc != 'var' else f'(σ + 3 * {d0} - 2 * α)'
                hyps = [f'(hσ : 0 < σ)', f'(hσS : σ ≤ {name}.l2 + {name}.m2 + 1)']
                names = ['hσ', 'hσS']
                if IA: hyps += ['(hα : 0 < α)', '(hα1 : α ≤ 1)']; names += ['hα', 'hα1']
                if IB: hyps += ['(hβ : 0 < β)', '(hβ1 : β ≤ 1)']; names += ['hβ', 'hβ1']
                if lc == 'var': hyps += [f'(hl1 : {name}.l1 ≤ {lterm})', f'(hl2 : {lterm} ≤ {name}.l2)']; names += ['hl1', 'hl2']
                if mc == 'var': hyps += [f'(hm1 : {name}.m1 ≤ {mterm})', f'(hm2 : {mterm} ≤ {name}.m2)']; names += ['hm1', 'hm2']
                if IA: hyps.append(f'(hdA : {mterm} - 3 * {d0} + 2 * α ≤ σ)'); names.append('hdA')
                if IB: hyps.append(f'(hdB : {lterm} - 3 * {d0} + 2 * β ≤ σ)'); names.append('hdB')
                cn = f'{nm}_case'
                L.append(f'theorem {cn} ({" ".join(vs_)} : ℝ) {" ".join(hyps)} :\n    {name}.Phi {args} ≤ {name}.Bd {lterm} {mterm} {args} {inds} := by\n'
                         f'  have hq := {nm} {" ".join(vs_)} {hyp_proofs(gex, " ".join(names), name)}\n'
                         f'  have e : {name}.Bd {lterm} {mterm} {args} {inds} - {name}.Phi {args} = {qexpr} := by\n'
                         f'    simp only [{UNF}, {name}]\n    (try norm_num) <;> ring\n  linarith\n')
                disp[(kind, lc, mc)] = (cn, names)
    # dispatch
    L.append(f'theorem {name}_phys : {name}.PhysCond {d0} := by')
    L.append(f'  apply physCond_of_checks {name} {d0}')
    L.append('  · intro l m hl hm')
    L.append(f'    rcases hl with rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num [CellCert.z0, {name}]')
    L.append('  · intro l m hl hm σ h0 h1')
    L.append('    rcases hl with rfl | rfl <;> rcases hm with rfl | rfl')
    for lc in ('l1', 'l2'):
        for mc in ('m1', 'm2'):
            L.append(f'    · exact {disp[("PS", lc, mc)]} σ h0 h1')
    for kind, vs_, args, inds, lch, mch in specs:
        IA = 'α' in vs_; IB = 'β' in vs_
        intro_h = 'hσ hσS' + (' hα hα1' if IA else '') + (' hβ hβ1' if IB else '')
        hd = ('hdA' if IA else '') + (' hdB' if IB else '') if kind == 'PAB' else ('hdA' if IA else 'hdB')
        L.append(f'  · intro {" ".join(vs_)} {intro_h} l m hl hm {hd}')
        lpat = 'rfl | rfl' + (' | ⟨rfl, hl1, hl2⟩' if 'var' in lch else '')
        mpat = 'rfl | rfl' + (' | ⟨rfl, hm1, hm2⟩' if 'var' in mch else '')
        L.append(f'    rcases hl with {lpat} <;> rcases hm with {mpat}')
        for lc in lch:
            for mc in mch:
                cn, names = disp[(kind, lc, mc)]
                L.append(f'    · exact {cn} {" ".join(vs_)} {" ".join(names)}')
    return '\n'.join(L) + '\n'
