import P.Circle.S5Defs
import P.Circle.S45Statements
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import P.Circle.Pf

/-!
# Circle/S5Statements — the intermediate steps of PROOF.md §5 (BLUEPRINT-35 B5.3–B5.8)

Combined output: `upper_width` (S45Statements).

* B5.6 (exponent window of the dual multivector `Ψ = ω^r / (r!(z−1)^{r−1})`) is stated in terms of
  Pfaffians using `Matrix.pf`.
* B5.7 and B5.8 are stated in **existential, local-onto** form: the source's "smooth manifold with
  submersive projections" and "at a generic point of the neighbourhood" are replaced by the existence of
  one good solution point and local surjectivity of the projections, which is what graphroots.md l.176–217
  uses.
-/

open Polynomial Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- hypotheses of focalroots.md on one projected equation `f` of list `l` -/
def RootHyp (T : Trio m₁ m₂ m₃) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  OnlyList l f ∧ LaurentPrimitive f ∧ Irreducible f ∧ HomogX f ∧ 0 < f.totalDegree ∧
    ∃ B, atOne f = uPoly l * B ∧ ¬ (uPoly l ∣ B)

/-- a window `[lo a, hi a]` within `c₀` of `[Q b_a, Q e_a]` on list `l` -/
def WindowNear (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (c₀ : ℝ) (lo hi : Idx m₁ m₂ m₃ → ℤ) : Prop :=
  ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a ∧ |(lo a : ℝ) - Q * T.startOf a| ≤ c₀ ∧
    |(hi a : ℝ) - Q * T.endOf a| ≤ c₀

/-- the system (3) of graphroots.md: `f_j(t_s^Q, X_j(t_s)) = 0` for all lists `j` and marked indices `s` -/
def MarkedSystem (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Q m : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) : Prop :=
  ∀ j s, evalZX ((t s) ^ Q, evalFamily (digitFamily lo hi ξ) (t s)) (f j) = 0

/-- the closed-digit windows `L_a = ⌈Q b_a⌉`, `U_a = ⌊Q e_a⌋` -/
def loW (T : Trio m₁ m₂ m₃) (Q : ℕ) (a : Idx m₁ m₂ m₃) : ℤ := ⌈(Q : ℝ) * T.startOf a⌉
def hiW (T : Trio m₁ m₂ m₃) (Q : ℕ) (a : Idx m₁ m₂ m₃) : ℤ := ⌊(Q : ℝ) * T.endOf a⌋

/-- `Ψ_I = Pf(ω_{I^c}) / (z − 1)^{r−1}` (coordinate `I` of the `p`-vector dual to
`ω^r / (r! (z−1)^{r−1})`, up to the sign of `I`; the bounds below do not see the sign) -/
def psiCoord (T : Trio m₁ m₂ m₃) (r : ℕ) (I : Finset (Idx m₁ m₂ m₃)) (hI : Iᶜ.card = 2 * r) :
    Kzx m₁ m₂ m₃ :=
  pfDef r (fun k l => omegaGen T (Iᶜ.equivFin.symm (k.cast hI.symm)) (Iᶜ.equivFin.symm (l.cast hI.symm))) /
    (genPt (none : ZX m₁ m₂ m₃) - 1) ^ (r - 1)

end Circle
