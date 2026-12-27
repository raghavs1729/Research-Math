import Mathlib

/-!
# M12: the quarter reflection `R_p`

MISSING M12; BLUEPRINT-QUARTER C4 (quarter/unitary.md l.21–136). In the diagonal basis of the monodromy
`U` at zero (eigenvalues the phases of the starts, pairwise distinct), the inverse monodromy at
infinity is `V = U R_p` with `R_p = I + (i − 1) p p*`, `p` a unit vector with all entries nonzero.
The source proves that the compact closure of `⟨U, V⟩` contains `SU(D)`, using: the graph of
non-orthogonal orbit lines is connected (else `U`, `V` would both be similar to themselves times a
root of unity `e^{2πi/r}`, `r ≥ 2`, making the list periodic); finite rotation groups (only the
octahedral group contains quarter turns about distinct axes; excluded by `b ≥ 3`); the closed
subgroup theorem; and Lie algebra generation of `su`.

Hypotheses made explicit here (all from the source): `b ≥ 3` (l.101: "contrary to connectivity and
`b ≥ 3`"), distinct eigenvalues of `U`, all `p_i ≠ 0`, and aperiodicity in the form used at
l.42–48: for no `r ≥ 2` are the spectra of both `U` and `V` invariant under multiplication by
`e^{2πi/r}`.

This file defines `R_p` only. The theorem `specialUnitaryGroup_subset_closure` is stated and PROVED in
`M12Final.lean` (it needs the whole `P/Poly` development, which imports this file). The downstream uses
(C4: invariant vectors, lines, subspaces of `D_i ⊗ D_j` or `Sym^b D_i`) and the block dichotomy (C5,
Goursat for `su`) are not stated.
-/

open Matrix

namespace CirclePlan.Poly

/-- `R_p = I + (i − 1) p p*` -/
noncomputable def reflQuarter {b : ℕ} (p : Fin b → ℂ) : Matrix (Fin b) (Fin b) ℂ :=
  1 + (Complex.I - 1) • vecMulVec p (star p)

end CirclePlan.Poly
