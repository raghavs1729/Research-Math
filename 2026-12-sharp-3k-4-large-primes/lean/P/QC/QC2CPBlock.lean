import P.QC.QC2CPDense
import P.QC.QC2CPStep4

/-!
# QC/QC2CPBlock — the block-`SL` step of `lem:w3-cp` without hypotheses, and the last steps from `StabSU`

Proved here (compiles, standard axioms): `cpStep4 : CPStep4 hk` (from `suDense` and `cpStep4_of_dense`) and
`cp_final_stab` (`N, D ≠ 0` homogeneous of degrees `a`, `e` with `StabSU N D` have `a = e`).
-/

namespace Circle.QC2.CP

variable {β : Type} [Fintype β] {k b : β → ℕ}

/-- **the block-`SL` step** (w3-orbit.tex l.243–253) -/
theorem cpStep4 (hk : ∀ B, k B < b B) : CPStep4 (k := k) (b := b) hk := cpStep4_of_dense hk suDense

/-- `lem:w3-cp`, l.243–263, from the closed condition on `∏ SU` -/
theorem cp_final_stab (hk : ∀ B, k B < b B) (N D : MvPolynomial (Var k b) ℂ) (hN : N ≠ 0) (hD : D ≠ 0) (a e : ℕ)
    (hNh : ∀ (c : ℂ) (x : Var k b → ℂ), MvPolynomial.eval (c • x) N = c ^ a * MvPolynomial.eval x N)
    (hDh : ∀ (c : ℂ) (x : Var k b → ℂ), MvPolynomial.eval (c • x) D = c ^ e * MvPolynomial.eval x D)
    (hS : StabSU N D) : a = e :=
  cp_final_SU hk (cpStep4 hk) N D hN hD a e hNh hDh hS

end Circle.QC2.CP

#print axioms Circle.QC2.CP.cpStep4
#print axioms Circle.QC2.CP.cp_final_stab
