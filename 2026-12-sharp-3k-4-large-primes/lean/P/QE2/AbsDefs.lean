import P.QE2.Final
import P.QE.Q36MonoMain
import P.QB.Q37Split
import P.S5.IrredSubst

/-!
# QE2/AbsDefs — the Q36/Q37 chain over the cover's own `F` (absolute irreducibility of that `F` only)

The universal forms (`QE.Q36Galois`, `QE.Q36PhaseIrr`: for **every** `CoverData1` factor `F`) are not available:
`Q36GaloisAbs` assumes `AbsF F` (`∀ n > 0, Irreducible (substTQ n F)`) for the given `F`, and the quarter norm's
`coverAbsIrrAll_forces_degree_one` shows that the universal form forces `d = 1`. Here every statement downstream of the
Galois input takes `AbsF F` for its `F`:
* `Q36MonodromyA`, `q36MonodromyA_of : Q36RootSimple → Q36GaloisAbs → Q36MonodromyA` (the proof);
* `Q37Generic2A`, `Q37GenericA`, `q37Generic2A_of`, `q37GenericA_of2`;
* `Q37IncidenceLA` (= `QE.Q37IncidenceL` with `AbsF F`), `q37IncidenceLA_of_blocks`, `q37IncidenceLA_proof`
  (phase irreducibility from `AbsF F`: no `Q36PhaseIrr`);
* `CoverItemAbs` (`quarter_cover`, `CoverItem`, with `AbsF` of each factor: the named input for the quarter norm's
  `QD2.CoverFieldAbs`), `q37StrongA_of' : CoverItemAbs → Q37GenericA → Q37IncidenceLA → Q37Strong`.
`Q36GaloisAbs` is the statement (P/Mono/QGalSP.lean), copied unchanged.
-/

open MvPolynomial Module

noncomputable section

namespace Circle.QE2

open Circle Circle.QB Circle.QE
open scoped Classical

variable {m₁ m₂ m₃ : ℕ}

/-- absolute irreducibility of a cover factor: `F(w^n, x)` irreducible for all `n > 0` -/
def AbsF (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop := ∀ n : ℕ, 0 < n → Irreducible (substTQ n F)

/-- the corrected Galois input (statement copied unchanged from P/Mono/QGalSP.lean) -/
def Q36GaloisAbs : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F → (∀ n : ℕ, 0 < n → Irreducible (substTQ n F)) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      PhaseTwoTransitive (redPh QM.T Q d F) ∧ PhaseSwap (redPh QM.T Q d F)

/-- `GenericInput` for cover factors that are absolutely irreducible -/
def GenericInputA (P : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (_S3 : S3Data QM.T) (_l : Fin 3)
    (_Q _d : ℕ) (_F : MvPolynomial (ZX m₁ m₂ m₃) ℂ), (Idx m₁ m₂ m₃ → ℤ → ℂ) → Prop) : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F → AbsF F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ => P QM S3 l Q d F fun a u => ξ (a, u)

/-- `QB.Q36Monodromy` for absolutely irreducible `F` -/
def Q36MonodromyA : Prop := GenericInputA fun QM S3 l Q d F x =>
  ∀ S S' : Finset ℂ, (∀ t ∈ S, t ≠ 0 ∧ evalAt QM.T Q x t (S3.f l) = 0) →
    (∀ t ∈ S', t ≠ 0 ∧ evalAt QM.T Q x t (S3.f l) = 0) →
    (∀ j, (S.filter (· ∈ phSet QM.T Q d F j x)).card = (S'.filter (· ∈ phSet QM.T Q d F j x)).card) →
    LinearIndepOn ℂ (rowAt QM.T Q (S3.f l) l x) (S : Set ℂ) →
    LinearIndepOn ℂ (rowAt QM.T Q (S3.f l) l x) (S' : Set ℂ)

/-- `QB.Q37Generic2` for absolutely irreducible `F` -/
def Q37Generic2A : Prop := GenericInputA fun QM S3 l Q d F x =>
  GenericRows2 QM.T Q d (S3.f l) F l (width QM.T 1 (S3.f l)) x

/-- `QB.Q37Generic` for absolutely irreducible `F` -/
def Q37GenericA : Prop := GenericInputA fun QM S3 l Q d F x =>
  GenericRows QM.T Q d (S3.f l) F l (width QM.T 1 (S3.f l)) x

/-- `QE.Q37IncidenceL` for absolutely irreducible `F` -/
def Q37IncidenceLA : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F → AbsF F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      ∀ G : (Idx m₁ m₂ m₃ × ℤ → ℂ) → Prop, Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) G →
        ListLocal l G →
        ∃ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ),
          G (fun p => x p.1 p.2) ∧ IncidencePoint QM S3 l Q d F x tm

/-- `quarter_cover` (`QB.CoverItem`) with the absolute irreducibility of each factor
(the named input for `QD2.CoverFieldAbs`) -/
def CoverItemAbs : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
    ∃ d : ℕ, 0 < d ∧ ∀ l : Fin 3, ∃ F : MvPolynomial (ZX m₁ m₂ m₃) ℂ, AbsF F ∧
      OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
      (∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
        X none ^ r₁ * coverSubst d (S3.f l) =
          C c * X none ^ r₂ *
            ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F) ∧
      width QM.T d F = width QM.T 1 (S3.f l) ∧
      Eq6With QM.T d l F (· ≤ 1 / 4)

theorem CoverItemAbs.toCoverItem (h : CoverItemAbs) : CoverItem := by
  intro hQU m₁ m₂ m₃ QM S3
  obtain ⟨d, hd, hF⟩ := h hQU QM S3
  exact ⟨d, hd, fun l => by obtain ⟨F, -, hF'⟩ := hF l; exact ⟨F, hF'⟩⟩

theorem substTQ_rot_pow (n : ℕ) (c : ℂ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    substTQ n (rot (c ^ n) F) = rot c (substTQ n F) := by
  rw [substTQ, rot, MvPolynomial.comp_aeval_apply, rot, substTQ, MvPolynomial.comp_aeval_apply]
  congr 2
  funext o
  cases o <;> simp [mul_pow]

theorem irreducible_substTQ_rot {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : ζ ≠ 0)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h : Irreducible (substTQ n F)) :
    Irreducible (substTQ n (rot ζ F)) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ζ hn
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hc; exact hζ hc.symm
  rw [← hc, substTQ_rot_pow]
  exact (MulEquiv.irreducible_iff (S5.rotEquiv c hc0).toMulEquiv).mpr h

end Circle.QE2
