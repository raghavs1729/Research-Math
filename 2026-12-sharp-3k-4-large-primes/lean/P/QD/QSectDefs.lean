import P.QC.QSMain
import P.QC.QBStep2
import P.QC.ShortTest2
import P.QD.QSectAlg2

/-!
# QD/QSectDefs — frozen statements S5 (grid), S8 (bridge), KBC (kernel base change)

* `GridStmt` (S5, `QSectGrid.lean`): for a subspace `𝒱 ⊆ H` all of whose regular sections have list sums reducing to
  `0`, a Laurent vector of the substituted `𝒱` whose coordinate `a` is supported in `[B_a, E_a + k]`, `k ≤ ηQ`, is a
  multiple `g · x(T)` (`w3-norm.tex` l.93–98: sums vanish on `𝒮` (`QSums.sums_vanish`), `c = G^{-t}Y₀` is a polynomial
  of degree `≤ k` (`QBun.full_lattice`, `full_frames`), the kernel equation at the points of `Ω` and Q22).
* `BridgeStmt` (S8, `QSectBridge.lean`): the field homomorphism `θ : ℂ(T,x) → ℂ(p)(T)`, `T ↦ T`, `x ↦ G(T)ᵗp`.
* `KerBaseChangeStmt` (KBC, `QSectBC.lean`): the kernel of finitely many linear forms commutes with extension of scalars.
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

namespace Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

/-- **S5** -/
def GridStmt : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QC.QuarterGroupInput QM →
    ∃ (η : ℝ) (q₀ Q₀ : ℕ), 0 < η ∧ 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∀ hG : (∀ l, QC.ListGrid QM Q l),
      ∀ 𝒱 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃), 𝒱 ≤ Hgen QM.T →
      (∀ Y', RegSecE 𝒱 Y' → ∀ l, RegRed (usumE Y' l) 0) →
      ∀ k : ℕ, (k : ℝ) ≤ η * Q →
      ∀ y : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃),
        (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (y a)) ∈
          QC2.substSpan (QC2.psiK QM Q hG) 𝒱 →
        (∀ a, ∀ e ∈ (y a).coeff.support,
          ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ e ∧ e ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ + k) →
        ∃ g : LaurentPolynomial (Fp m₁ m₂ m₃), ∀ a, y a = g * QC2.gvec QM Q QC2.pvec a

/-- **S8** -/
def BridgeStmt : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q], (∀ l, QC.ListGrid QM Q l) →
    ∃ θ : Trio.KT m₁ m₂ m₃ →+* FT m₁ m₂ m₃,
      θ Trio.varT = algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T 1) ∧
      ∀ a, θ (Trio.varX a) =
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (QC2.gvec QM Q QC2.pvec a)

end Circle.QSect
