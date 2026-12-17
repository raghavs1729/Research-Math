import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Lean generator for T63Eff.lean: Theorem E by a case split over the grid breakpoints; each elementary rectangle
meeting the region Omega is sent to a certified cell whose certificate box contains (rectangle meet Omega)."""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
from final_check import clip
from genphys import L

def omega_poly(a1, a2, b1, b2):
    poly = [(a1, b1), (a2, b1), (a2, b2), (a1, b2)]
    for (a, b, c) in ((1, 0, -1), (-1, 1, 0), (2, -1, 0), (0, -1, 3)):
        poly = clip(poly, Fr(a), Fr(b), Fr(c))
        if not poly: return []
    return poly

def gen_cover(grid, certbox):
    xs = sorted({c[0] for c in grid.values()} | {c[1] for c in grid.values()})
    ys = sorted({c[2] for c in grid.values()} | {c[3] for c in grid.values()})
    used = set(); stats = {'empty': 0, 'cell': 0}
    def leaf(i, j):
        a1, a2, b1, b2 = xs[i], xs[i+1], ys[j], ys[j+1]
        poly = omega_poly(a1, a2, b1, b2)
        if not poly: stats['empty'] += 1; return ('empty',)
        for ci, c in sorted(certbox.items()):
            if all(c[0] <= P[0] <= c[1] and c[2] <= P[1] <= c[3] for P in poly):
                used.add(ci); stats['cell'] += 1; return ('cell', ci)
        raise ValueError(('uncovered', a1, a2, b1, b2))
    def tx(lo, hi):
        if hi - lo == 1: return ty(lo, 0, len(ys) - 1)
        mid = (lo + hi)//2
        return [f'rcases le_total (A.card : ℝ) ({L(xs[mid])} * R) with hx{mid} | hx{mid}'] + bul(tx(lo, mid)) + bul(tx(mid, hi))
    def ty(i, lo, hi):
        if hi - lo == 1:
            lf = leaf(i, lo)
            if lf[0] == 'empty': return ['exfalso', 'linarith']
            return [f'exact cell{lf[1]}_false h hab hbc R hRdef ⟨by linarith, by linarith, by linarith, by linarith⟩ hR hp1 hp2']
        mid = (lo + hi)//2
        return [f'rcases le_total (B.card : ℝ) ({L(ys[mid])} * R) with hy{i}_{mid} | hy{i}_{mid}'] + bul(ty(i, lo, mid)) + bul(ty(i, mid, hi))
    def bul(st): return ['· ' + st[0]] + ['  ' + s for s in st[1:]]
    # the outermost range: lam in [xs[0], xs[-1]] and mu in [ys[0], ys[-1]] must follow from Omega
    assert xs[0] == 1 and ys[0] == 1 and ys[-1] == 3, (xs[0], ys[0], ys[-1])
    lines = tx(0, len(xs) - 1)
    return lines, xs, ys, used, stats

HEAD = '''/-
(T63) with an explicit threshold: Conjecture 1.2 of arXiv:2402.15028v1 (both tentative corrections, as
formalised in `Statement.lean`) holds for every prime `p ≥ 690000` whenever `4p ≥ 63 (r + 3)`.

The proof does not use the triangle removal lemma. Its main step is Theorem E of
`largeprime/EFFECTIVE.md`: an extremal failure with `R = r + 3 ≥ 3000` and `a ≤ b ≤ c` has
`p < (63/4) R` or `p > 230 R`. Theorem E is the case analysis below over the scaled sizes
`(λ, μ) = (a/R, b/R)`, which lie in `Ω = {1 ≤ λ ≤ μ ≤ min(2λ, 3)}`; each of the 43 cells of
`Cells/C*.lean` (`cellN_false`) rules out its part of `Ω` by a certificate for `Extremal.adaptive_bound`
(`Cell.lean`), whose polynomial inequalities are discharged by exact Positivstellensatz identities
(`ring`, `positivity`, `nlinarith`) and by the kernel-checked Bernstein verifier `BernZ.lean`
(`decide +kernel`; no `native_decide`).
-/
'''

if __name__ == '__main__':
    Dj = json.load(open((ROOT + '/cover/cells.json')))
    grid = {i: tuple(Fr(x) for x in c['grid_cell']) for i, c in enumerate(Dj['cells'])}
    cert = {i: tuple(Fr(x) for x in c['cert']['cell']) for i, c in enumerate(Dj['cells'])}
    lines, xs, ys, used, stats = gen_cover(grid, cert)
    assert used == set(range(len(Dj['cells']))), sorted(set(range(len(Dj['cells']))) - used)
    imports = ''.join(f'import LowDensity.LargePrime.Cells.C{i}\n' for i in range(len(Dj['cells'])))
    body = '\n'.join('  ' + s for s in lines)
    out = (HEAD + 'import LowDensity.LargePrime.T63\n' + imports + '''
open Finset
open scoped Pointwise

namespace LowDensity

/-- The region facts `R ≤ a ≤ b ≤ min(2a, 3R)` for a sorted extremal failure. -/
theorem Extremal.region_facts {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) :
    (trioR A B C : ℝ) + 3 ≤ A.card ∧ (A.card : ℝ) ≤ B.card ∧ (B.card : ℝ) ≤ 2 * A.card ∧
      (B.card : ℝ) ≤ 3 * ((trioR A B C : ℝ) + 3) := by
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  obtain ⟨_, _, _, _, cA, _, _⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  refine ⟨?_, by exact_mod_cast hab, by exact_mod_cast h.card_le_two_mul P hr0 hab hbc, ?_⟩
  · have h1 : trioR A B C + 3 ≤ (A.card : ℤ) := by linarith
    have h2 : ((trioR A B C + 3 : ℤ) : ℝ) ≤ ((A.card : ℤ) : ℝ) := Int.cast_le.2 h1
    push_cast at h2
    exact h2
  · have h1 := h.card_lt_three_mul P hr0 hab hbc
    have h2 : ((B.card : ℤ) : ℝ) < ((3 * (trioR A B C + 3) : ℤ) : ℝ) := Int.cast_lt.2 h1
    push_cast at h2
    linarith

set_option maxHeartbeats 4000000 in
/-- Theorem E (`largeprime/EFFECTIVE.md`): a sorted extremal failure with `R = r + 3 ≥ 3000` does
not have `63 R ≤ 4p ≤ 920 R`. -/
theorem Extremal.theoremE {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hR3000 : 3000 ≤ trioR A B C + 3)
    (h63 : 63 * (trioR A B C + 3) ≤ 4 * (p : ℤ)) (h230 : (p : ℤ) ≤ 230 * (trioR A B C + 3)) :
    False := by
  obtain ⟨hRa, hab', hb2a, hb3⟩ := h.region_facts hab hbc
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (trioR A B C : ℝ) + 3 := ⟨_, rfl⟩
  rw [← hRdef] at hRa hb3
  have hR : 1 ≤ (1/3000 : ℝ) * R := by
    have h1 : ((3000 : ℤ) : ℝ) ≤ ((trioR A B C + 3 : ℤ) : ℝ) := Int.cast_le.2 hR3000
    push_cast at h1
    rw [hRdef]
    linarith
  have hp1 : 63 * R ≤ 4 * (p : ℝ) := by
    have h1 : ((63 * (trioR A B C + 3) : ℤ) : ℝ) ≤ ((4 * (p : ℤ) : ℤ) : ℝ) := Int.cast_le.2 h63
    push_cast at h1
    rw [hRdef]
    exact h1
  have hp2 : (p : ℝ) ≤ 230 * R := by
    have h1 : ((p : ℤ) : ℝ) ≤ ((230 * (trioR A B C + 3) : ℤ) : ℝ) := Int.cast_le.2 h230
    push_cast at h1
    rw [hRdef]
    exact h1
''' + body + '''

/-- (T63) with the explicit threshold `690000`, trio form. -/
theorem trio_T63_eff {p : ℕ} [Fact p.Prime] (hp : 690000 ≤ p) (A B C : Finset (ZMod p))
    (hadm : Admissible A B C) (h63 : 63 * (trioR A B C + 3) ≤ 4 * (p : ℤ)) :
    Solved (trioR A B C) A B C := by
  by_contra hns
  obtain ⟨A', B', C', hext, hle⟩ := exists_extremal (⟨hadm, hns⟩ : Bad A B C)
  obtain ⟨A'', B'', C'', hext', hr, h1, h2⟩ := hext.exists_sorted
  -- every failure has `p < 230 (r + 3)` (the Lean theorem `trio_lowDensity_unconditional`)
  have h230 : (p : ℤ) < 230 * (trioR A'' B'' C'' + 3) := by
    by_contra hc
    push Not at hc
    exact hext'.bad.2 (trio_lowDensity_unconditional A'' B'' C'' hext'.bad.1 hc)
  have hR3000 : 3000 ≤ trioR A'' B'' C'' + 3 := by
    have : (690000 : ℤ) ≤ p := by exact_mod_cast hp
    omega
  have h63'' : 63 * (trioR A'' B'' C'' + 3) ≤ 4 * (p : ℤ) := by
    rw [hr]
    linarith
  exact hext'.theoremE h1 h2 hR3000 h63'' h230.le

/-- (T63) with the explicit threshold `690000`: Conjecture 1.2 of arXiv:2402.15028v1 for every prime
`p ≥ 690000` with `4p ≥ 63 (r + 3)`, `r = |A + B| - |A| - |B|`. -/
theorem conjecture12_T63_eff (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hyp : Hyp A B)
    (hp : 690000 ≤ p) (h63 : 63 * (excess A B + 3) ≤ 4 * (p : ℤ)) : Concl A B :=
  concl_of_trio_cond (fun p r => 690000 ≤ p ∧ 63 * (r + 3) ≤ 4 * (p : ℤ))
    (fun _ _ A B C hadm hq => trio_T63_eff hq.1 A B C hadm hq.2) p A B hyp ⟨hp, h63⟩

end LowDensity

#print axioms LowDensity.Extremal.theoremE
#print axioms LowDensity.trio_T63_eff
#print axioms LowDensity.conjecture12_T63_eff
''')
    open(sys.argv[1], 'w').write(out)
    print('lines', out.count('\n'), 'breakpoints', len(xs), len(ys), stats)
