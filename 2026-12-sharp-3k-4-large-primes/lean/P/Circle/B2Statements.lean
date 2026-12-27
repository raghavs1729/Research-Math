import P.Circle.Tensor
import P.Circle.Second
import P.Circle.Generic
import P.Circle.Grid
import P.Circle.B1Statements
import Mathlib.Data.Complex.Basic

/-!
# Circle/B2Statements — statements of BLUEPRINT B2.* (PROOF.md §2)

Inputs:
* `UnitaryRankBound` — the scalar consequence of the unitary test (B2.3), `lean/P/Fuchs/`;
Conventions: `Circle/Generic.lean` (U8, U9), `Circle/Tensor.lean` (U10, U11), `Circle/Grid.lean`.
All generic quantities are computed over `GenField` at the generic point. Throughout, `MM` is a
`MatchedMinimum` from `B1Statements.lean`, and `F = ℂ`.
-/

open Matrix Module

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- variables: `none` is `z`, `some v` is `x_v` -/
abbrev ZX (m₁ m₂ m₃ : ℕ) := Option (Idx m₁ m₂ m₃)

/-- the field `ℂ(z, x)` -/
abbrev Kzx (m₁ m₂ m₃ : ℕ) := GenField (ZX m₁ m₂ m₃) ℂ

/-- the field `ℂ(x)` -/
abbrev Kx (m₁ m₂ m₃ : ℕ) := GenField (Idx m₁ m₂ m₃) ℂ

/-- **2r**: the generic rank of `ω(z,x) = ι_x τ_z` (PROOF.md l.111) -/
def twoR (T : Trio m₁ m₂ m₃) : ℕ :=
  (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃))
    (fun v => genPt (some v))).rank

/-- the generic point of `E`: subtract list means -/
def genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃ := fun v =>
  genPt v - (∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf v), genPt w) /
    ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card : Kx m₁ m₂ m₃)

/-- **`b_D`** (U11): `bMax` of `ξ ↦ ι_ξ τ_z` on `D`, base point `x`, pairs in one list `D_i` -/
def bDs (T : Trio m₁ m₂ m₃) : ℕ :=
  bMax (formsOn (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃)) ⊤) (fun v => genPt (some v))
    (pairsIn ⊤)

/-- **`b_E`** (U11): `bMax` of `ξ ↦ ι_ξ S|_{E×E}` on the space `E`, base point `genE`, pairs in one
zero-sum list `E_i` -/
def bEs (T : Trio m₁ m₂ m₃) : ℕ :=
  bMax (formsOn (T.Sexp (F := Kx m₁ m₂ m₃)) zeroSum) genE (pairsIn zeroSum)

/-- **2k**: the generic rank on `E` of `ι_v S` for `v ∈ E` (PROOF.md l.111–112) -/
def twoK (T : Trio m₁ m₂ m₃) : ℕ :=
  restrictRank (contract (T.Sexp (F := Kx m₁ m₂ m₃)) genE) zeroSum

/-- `j(v)`: rank of `S(v, H_v, ·)` on `D/E`, with `H_v` the radical of `ι_v S` on `E` -/
def jOf {F : Type*} [Field F] [Algebra ℝ F] (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → F) : ℕ :=
  finrank F (Submodule.map (contract T.Sexp v)ᵀ.mulVecLin (restrictRad (contract T.Sexp v) zeroSum))

/-- **B2.3** scalar consequence of the unitary test, owned by `lean/P/Fuchs/`: `r ≤ k + 1` for every
trio with the interlacing and avoidance of a matched minimum (unitarytest.md l.169–189). -/
def UnitaryRankBound : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoR MM.T ≤ twoK MM.T + 2

/-- **B2.4 = claim (1)** (PROOF.md l.111–141): `r = k + 1` and, generically on `E`, `j = 0`. -/
abbrev claim1Statement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hU : UnitaryRankBound) (MM : MatchedMinimum m₁ m₂ m₃),
    twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0

/-- the digit sets of a matched minimum on the grid of order `Q` (closed on `A, B`, open on `C`) -/
def digits (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : Fin 3 → Finset (ZMod Q) :=
  ![listDigits Q MM.T.A true, listDigits Q MM.T.B true, listDigits Q MM.T.C false]

/-- admissible grid orders: positive multiples of a common denominator `q₀`. Every statement of the
form `∃ q₀, ∀ Q, Admissible q₀ Q → …` must also assert `0 < q₀`: `Admissible 0 Q` is never true, so
without it the statement is vacuous (argument grid). -/
def Admissible (q₀ Q : ℕ) : Prop := 0 < Q ∧ q₀ ∣ Q

/-- inputs `x_X ∈ W_X` given by coefficient vectors in a basis of each `W_X` -/
def inputsOf (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q))
    (c : (Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (X0 l) R))) → ℂ) : Fin 3 → ZMod Q → ℂ :=
  fun l => ((Module.finBasis ℂ (Wspace Q (X0 l) R)).equivFun.symm (fun i => c ⟨l, i⟩) :
    Wspace Q (X0 l) R)

/-- **B2.15 = claim (3)** (PROOF.md l.143–157): `2 dim P ≤ R + C`, generically, for every large `L`. -/
abbrev claim3Statement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hU : UnitaryRankBound) (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (q₀ : ℕ) (C : ℝ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      Generically (fun c =>
        2 * (finrank ℂ (multipliers Q R (digits MM Q) (inputsOf Q R (digits MM Q) c)) : ℝ) ≤
          R + C)

/-- consequence of claims (2) and (3): `a ≤ 2/7` (PROOF.md l.155–157) -/
abbrev mass_le_two_seventhsStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃),
    MM.T.A.mass ≤ 2 / 7

end Circle
