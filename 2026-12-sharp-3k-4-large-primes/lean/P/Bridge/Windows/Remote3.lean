import P.Bridge.Windows.Remote2

/-!
# Remote points, finite part 3: the linear inequalities (w5 4.7, (ei), (tw2)–(tw5), the three cases)

Variables per side: effective starts and ends `sA, fA` (first part), `sB, fB` (second part), middle
holes `hA, hB`, remote count `g`, size `n`. Hypotheses: sizes (w5 (ei)), the six contacts
(`𝖺, 𝖻 ≥ 0`), the remote contacts (w5 (tw3)), the hole counts (w5 (tw4)) and admissibility
`n ≥ r + 3`, `r = p - Σ n`. `arith_three`: three remote parts are impossible. `arith_one`,
`arith_two`: with one or two remote parts every inequality used is an equality (w5: "all the
inequalities used are equalities"). Proofs by `linarith`.
-/

namespace BridgePlan.Windows.Remote

set_option linter.unusedVariables false

theorem arith_three (p Q sAi fAi hAi sBi fBi hBi gi ni sAj fAj hAj sBj fBj hBj gj nj
    sAk fAk hAk sBk fBk hBk gk nk ρli ρhi ρlj ρhj ρlk ρhk : Int)
    (zi : ni = fAi - sAi + 1 - hAi + (fBi - sBi + 1 - hBi) + gi)
    (zj : nj = fAj - sAj + 1 - hAj + (fBj - sBj + 1 - hBj) + gj)
    (zk : nk = fAk - sAk + 1 - hAk + (fBk - sBk + 1 - hBk) + gk)
    (h1 : 0 ≤ hAi) (h2 : 0 ≤ hBi) (h3 : 0 ≤ hAj) (h4 : 0 ≤ hBj) (h5 : 0 ≤ hAk) (h6 : 0 ≤ hBk)
    (ai : Q + 1 ≤ sAi + sBj + sBk) (aj : Q + 1 ≤ sAj + sBi + sBk) (ak : Q + 1 ≤ sAk + sBi + sBj)
    (bi : fAj + fAk + fBi ≤ Q - 1) (bj : fAi + fAk + fBj ≤ Q - 1) (bk : fAi + fAj + fBk ≤ Q - 1)
    (ri : Q + 1 ≤ ρli + sAj + sAk ∧ ρhi + fBj + fBk ≤ Q + p - 1 ∧ gi - 1 ≤ ρhi - ρli)
    (rj : Q + 1 ≤ ρlj + sAi + sAk ∧ ρhj + fBi + fBk ≤ Q + p - 1 ∧ gj - 1 ≤ ρhj - ρlj)
    (rk : Q + 1 ≤ ρlk + sAi + sAj ∧ ρhk + fBi + fBj ≤ Q + p - 1 ∧ gk - 1 ≤ ρhk - ρlk)
    (gi0 : 0 < gi) (gj0 : 0 < gj) (gk0 : 0 < gk)
    (wk : gi + gj - 1 ≤ hAk) (wj : gi + gk - 1 ≤ hAj) (wi : gj + gk - 1 ≤ hAi)
    (di : p - (ni + nj + nk) + 3 ≤ ni) (dj : p - (ni + nj + nk) + 3 ≤ nj) (dk : p - (ni + nj + nk) + 3 ≤ nk) :
    False := by
  have : (1:Int) ≤ gi := gi0
  have : (1:Int) ≤ gj := gj0
  have : (1:Int) ≤ gk := gk0
  linarith

theorem arith_one (p Q sAi fAi hAi sBi fBi hBi gi ni sAj fAj hAj sBj fBj hBj gj nj
    sAk fAk hAk sBk fBk hBk gk nk ρli ρhi : Int)
    (zi : ni = fAi - sAi + 1 - hAi + (fBi - sBi + 1 - hBi) + gi)
    (zj : nj = fAj - sAj + 1 - hAj + (fBj - sBj + 1 - hBj) + gj)
    (zk : nk = fAk - sAk + 1 - hAk + (fBk - sBk + 1 - hBk) + gk)
    (h1 : 0 ≤ hAi) (h2 : 0 ≤ hBi) (h3 : 0 ≤ hAj) (h4 : 0 ≤ hBj) (h5 : 0 ≤ hAk) (h6 : 0 ≤ hBk)
    (ai : Q + 1 ≤ sAi + sBj + sBk) (aj : Q + 1 ≤ sAj + sBi + sBk) (ak : Q + 1 ≤ sAk + sBi + sBj)
    (bi : fAj + fAk + fBi ≤ Q - 1) (bj : fAi + fAk + fBj ≤ Q - 1) (bk : fAi + fAj + fBk ≤ Q - 1)
    (ri : Q + 1 ≤ ρli + sAj + sAk ∧ ρhi + fBj + fBk ≤ Q + p - 1 ∧ gi - 1 ≤ ρhi - ρli)
    (gi0 : 0 < gi) (gj0 : gj = 0) (gk0 : gk = 0)
    (dj : p - (ni + nj + nk) + 3 ≤ nj) (dk : p - (ni + nj + nk) + 3 ≤ nk) (di : p - (ni + nj + nk) + 3 ≤ ni) :
    Q + 1 = sAi + sBj + sBk ∧ Q + 1 = sAj + sBi + sBk ∧ Q + 1 = sAk + sBi + sBj ∧
    fAj + fAk + fBi = Q - 1 ∧ fAi + fAk + fBj = Q - 1 ∧ fAi + fAj + fBk = Q - 1 ∧
    hAj = 0 ∧ hBj = 0 ∧ hAk = 0 ∧ hBk = 0 ∧ nj = p - (ni + nj + nk) + 3 ∧
    sAj - fBj = sAk - fBk := by
  have : (1:Int) ≤ gi := gi0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply le_antisymm <;> linarith

theorem arith_two (p Q sAi fAi hAi sBi fBi hBi gi ni sAj fAj hAj sBj fBj hBj gj nj
    sAk fAk hAk sBk fBk hBk gk nk ρli ρhi ρlj ρhj : Int)
    (zi : ni = fAi - sAi + 1 - hAi + (fBi - sBi + 1 - hBi) + gi)
    (zj : nj = fAj - sAj + 1 - hAj + (fBj - sBj + 1 - hBj) + gj)
    (zk : nk = fAk - sAk + 1 - hAk + (fBk - sBk + 1 - hBk) + gk)
    (h1 : 0 ≤ hAi) (h2 : 0 ≤ hBi) (h3 : 0 ≤ hAj) (h4 : 0 ≤ hBj) (h5 : 0 ≤ hAk) (h6 : 0 ≤ hBk)
    (ai : Q + 1 ≤ sAi + sBj + sBk) (aj : Q + 1 ≤ sAj + sBi + sBk) (ak : Q + 1 ≤ sAk + sBi + sBj)
    (bi : fAj + fAk + fBi ≤ Q - 1) (bj : fAi + fAk + fBj ≤ Q - 1) (bk : fAi + fAj + fBk ≤ Q - 1)
    (ri : Q + 1 ≤ ρli + sAj + sAk ∧ ρhi + fBj + fBk ≤ Q + p - 1 ∧ gi - 1 ≤ ρhi - ρli)
    (rj : Q + 1 ≤ ρlj + sAi + sAk ∧ ρhj + fBi + fBk ≤ Q + p - 1 ∧ gj - 1 ≤ ρhj - ρlj)
    (gi0 : 0 < gi) (gj0 : 0 < gj) (gk0 : gk = 0)
    (wk : gi + gj - 1 ≤ hAk)
    (di : p - (ni + nj + nk) + 3 ≤ ni) (dj : p - (ni + nj + nk) + 3 ≤ nj) (dk : p - (ni + nj + nk) + 3 ≤ nk) :
    Q + 1 = sAi + sBj + sBk ∧ Q + 1 = sAj + sBi + sBk ∧ Q + 1 = sAk + sBi + sBj ∧
    fAj + fAk + fBi = Q - 1 ∧ fAi + fAk + fBj = Q - 1 ∧ fAi + fAj + fBk = Q - 1 ∧
    hAi = 0 ∧ hBi = 0 ∧ hAj = 0 ∧ hBj = 0 ∧ gi = 1 ∧ gj = 1 ∧ ni = p - (ni + nj + nk) + 3 ∧
    sAi - fBi = sAj - fBj ∧ Q + 1 = ρli + sAj + sAk ∧ Q + 1 = ρlj + sAi + sAk := by
  have : (1:Int) ≤ gi := gi0
  have : (1:Int) ≤ gj := gj0
  have hgi : gi ≤ 1 := by linarith
  have hgj : gj ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply le_antisymm <;> linarith

end BridgePlan.Windows.Remote
