import P.QD.QSectDefs
import P.QD.QD3D1
import P.QC.QC2Polar
import P.QC.QC2Orbit

/-!
# QD/QSectDefs2 — the corrected item `QuarterSectionY0P` and two frozen intermediate statements

**Statement finding.** `QD3.QuarterSectionY0D1` quantifies over every `Δ` with `IsQuarterActive`; `lem:w3-section` (a)
rests on `lem:w3-degU` (`QBun.QuarterDegU0`), which holds for the orbit of the polar eigenform only. Exact difference
of `QuarterSectionY0P`: `Δ` is `QC2.galOrbit ED i₀` with the two extra premises `ED.d i₀ = 1`,
`QC2.IsPolarOn ED (Hgen QM.T) i₀`.

* `TransferStmt` (F1, `QSectBridge.lean`): the field homomorphism `θ : ℂ(T,x) → ℂ(p)(T)` (`T ↦ T`, `x ↦ G(T)ᵗp`) sends
  the substituted polynomial `f(T^Q, x)` to `σ(f)` and the field of a section to its Laurent vector.
* `SiegelSectionStmt` (F2, `QSectCount.lean`): the count of `lem:w3-section` (a): if the system `Σ_a σ(n_i a) y_a = 0`
  has a nonzero Laurent solution in the windows `[B_a, E_a]`, it has a nonzero solution in the windows
  `[B_a, E_a + ⌊εQ⌋]` whose coefficients are polynomials in `p` of degree `≤ C(ε, n)`.
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

namespace Circle.QSect

/-- the corrected item: `lem:w3-section` (a), (b) at the orbit of the polar eigenform -/
def QuarterSectionY0P : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∃ c₀ : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c₀ a u).totalDegree ≤ C) ∧
        fieldXRange QM.T Q lo hi c₀ ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q ∧
        ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
          ∃ s ∈ QC2.galOrbit ED i₀, QD2.lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c₀)) ≠ 0

/-- **F1** -/
def TransferStmt : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q], (∀ l, QC.ListGrid QM Q l) →
    ∃ θ : Trio.KT m₁ m₂ m₃ →+* FT m₁ m₂ m₃,
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        θ (algebraMap _ (Trio.KT m₁ m₂ m₃) (substTQ Q f)) =
          algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (QC.sigmaH QM.T Q f)) ∧
      ∀ (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃),
        θ (fieldXRange QM.T Q lo hi c a) =
          algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
            (∑ u ∈ Finset.Icc (lo a) (hi a),
              LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * LaurentPolynomial.T u)

/-- **F2** -/
def SiegelSectionStmt : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (t : ℕ)
    (n : Fin t → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (ε : ℝ), 0 < ε →
    ∃ C Q₀ : ℕ, ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q →
      (∃ y₀ : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃), y₀ ≠ 0 ∧
        (∀ i, ∑ a, QC.sigmaH QM.T Q (n i a) * y₀ a = 0) ∧
        ∀ a, ∀ e ∈ (y₀ a).coeff.support,
          ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ e ∧ e ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋) →
      ∃ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c a u).totalDegree ≤ C) ∧
        (∀ a u, ¬ (⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ u ∧ u ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋) → c a u = 0) ∧
        (∃ a u, c a u ≠ 0) ∧
        ∀ i, ∑ a, QC.sigmaH QM.T Q (n i a) *
          (∑ u ∈ Finset.Icc ⌈(Q : ℝ) * QM.T.startOf a⌉ (⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋),
            LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * LaurentPolynomial.T u) = 0

end Circle.QSect
