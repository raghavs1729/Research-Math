import P.QC.QC2CPFinal
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# QC/QC2CPSteps — frozen statement of the block-`SL` step of `lem:w3-cp` (w3-orbit.tex l.243–253)

In the coordinates and notation of `QC2CPFinal.lean` (`F = N / D`):

* `SUDense m` (statement, NOT proved here): a polynomial in the entries of `g` that vanishes on `SU(m)` vanishes on
  `SL(m, ℂ)` (Zariski density; the source's "complexification of the Lie algebra");
* `StabSU N D` (hypothesis produced by the earlier steps): every `g ∈ ∏_B SU(b B)` satisfies the closed condition
  `F(g x) F(x') = F(g x') F(x)`;
* `CPStep4 hk` (statement, NOT proved here): `StabSU N D` implies the invariance hypothesis of `cp_final` on
  `∏_B SL(b B, ℂ)` (the character `χ(g) = F(g x)/F(x)` of `∏ SU` is trivial, then `SUDense`).

Proved here (compiles, standard axioms): `cp_final_SU : CPStep4 hk → … → StabSU N D → a = e`.
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle.QC2.CP

variable {β : Type} [Fintype β] {k b : β → ℕ}

/-- the block action of matrices -/
def actM (g : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ) (x : Var k b → ℂ) : Var k b → ℂ :=
  fun v => ((g v.1) *ᵥ fun s => x ⟨v.1, v.2.1, s⟩) v.2.2

/-- **Zariski density of `SU(m)` in `SL(m, ℂ)`** (statement) -/
def SUDense (m : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin m × Fin m) ℂ,
    (∀ g ∈ Matrix.specialUnitaryGroup (Fin m) ℂ, eval (fun ij : Fin m × Fin m => g ij.1 ij.2) p = 0) →
    ∀ g : Matrix.SpecialLinearGroup (Fin m) ℂ,
      eval (fun ij : Fin m × Fin m => (g : Matrix (Fin m) (Fin m) ℂ) ij.1 ij.2) p = 0

/-- the closed condition `F(g x) F(x') = F(g x') F(x)` on `∏_B SU(b B)`, `F = N / D` -/
def StabSU (N D : MvPolynomial (Var k b) ℂ) : Prop :=
  ∀ g : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ, (∀ B, g B ∈ Matrix.specialUnitaryGroup (Fin (b B)) ℂ) →
    ∀ x x' : Var k b → ℂ,
      eval (actM g x) N * eval x' N * (eval (actM g x') D * eval x D) =
        eval (actM g x') N * eval x N * (eval (actM g x) D * eval x' D)

/-- **the block-`SL` step** (statement): the closed condition on `∏ SU` gives invariance under `∏ SL` -/
def CPStep4 (_hk : ∀ B, k B < b B) : Prop :=
  ∀ N D : MvPolynomial (Var k b) ℂ, N ≠ 0 → D ≠ 0 → StabSU N D →
    ∀ (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x : Var k b → ℂ),
      eval (act g x) N * eval x D = eval x N * eval (act g x) D

/-- `lem:w3-cp`, l.243–263, from the block-`SL` step -/
theorem cp_final_SU (hk : ∀ B, k B < b B) (h4 : CPStep4 hk) (N D : MvPolynomial (Var k b) ℂ) (hN : N ≠ 0)
    (hD : D ≠ 0) (a e : ℕ) (hNh : ∀ (c : ℂ) (x : Var k b → ℂ), eval (c • x) N = c ^ a * eval x N)
    (hDh : ∀ (c : ℂ) (x : Var k b → ℂ), eval (c • x) D = c ^ e * eval x D) (hS : StabSU N D) : a = e :=
  cp_final hk N D hN hD a e hNh hDh (h4 N D hN hD hS)

end Circle.QC2.CP

#print axioms Circle.QC2.CP.cp_final_SU
