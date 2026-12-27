import P.QF.GridInj
import P.QB.Q35Align
import P.QB.AtOne
import P.QC.GridDet

/-!
# QF/Q35Defs — `lem:w3-inj` in the corrected form: definitions

* `Fi1 S3 l`: (eq:fi1, `w3-orbit.tex` l.297, output of prop:w3-orbit) `f_l(1, x) = u_l(x) B(x)` with `u_l ∤ B`.
  **Statement finding**: the source's proof of `lem:w3-inj` uses (eq:fi1); the assembler's field
  `QB.Q35Generic` (a `GenericInput` over `CoverData1` only) does not contain it, and neither does
  `IsQuarterActive`. `Q35Fi` is `Q35Generic` with the extra hypothesis `Fi1 S3 l`.
* `LGrid QM Q l`: the closed grid of list `l` (runs `[B_a, E_a] = fullDigits`, increasing, inside one window).
* `Xt G p t`: the tuple `G(t)ᵗ p` (`p ↦ c(Z) = Σ_a p_a Z^{e a}`, coefficients `c(q^u)/D'(u)`), zero off list `l`.
* `SpanInput35 G f`: for `p ≠ 0`, `Σ_a ∂_a f(1, G(η)ᵗp) (G(η)ᵗc)_a = 0` at all `η = q^n`, `R ≤ n < Q`, forces
  `c = 0` — the consequence of the spanning claim of the source's proof (the values `h(η)` span the
  symmetric forms; "A recurrent kernel", "The kernel is constant", the group `SU(m)`).
-/

open MvPolynomial Circle.QC

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF

open Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- (eq:fi1): `f_l(1,x) = u_l(x) B(x)`, `u_l ∤ B` -/
def Fi1 {T : Trio m₁ m₂ m₃} (S3 : S3Data T) (l : Fin 3) : Prop :=
  ∃ Bp : MvPolynomial (Idx m₁ m₂ m₃) ℂ, atOne (S3.f l) = uPoly l * Bp ∧ ¬ uPoly l ∣ Bp

/-- the closed grid of one list -/
structure LGrid (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) where
  m : ℕ
  e : ListIdx m₁ m₂ m₃ l ≃ Fin m
  B : ListIdx m₁ m₂ m₃ l → ℤ
  E : ListIdx m₁ m₂ m₃ l → ℤ
  hBE : ∀ a, B a ≤ E a
  hord : ∀ a a', e a < e a' → E a < B a'
  hwrap : ∀ a a', E a' < B a + Q
  hdig : ∀ a : ListIdx m₁ m₂ m₃ l, fullDigits T Q a.1 = Finset.Icc (B a) (E a)
  hm : 3 ≤ m

/-- `q = e^{2πi/Q}` -/
def zq (Q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q)

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} {l : Fin 3}

/-- `R = Σ_a (E_a − B_a)` -/
def LGrid.R (G : LGrid T Q l) : ℕ := ∑ a, (G.E a - G.B a).toNat

/-- the tuple `G(t)ᵗ p`, zero off list `l` -/
def Xt (G : LGrid T Q l) (p : ListIdx m₁ m₂ m₃ l → ℂ) (t : ℂ) : Idx m₁ m₂ m₃ → ℂ := fun v =>
  if hv : listOf v = l then
    ∑ u ∈ Finset.Icc (G.B ⟨v, hv⟩) (G.E ⟨v, hv⟩),
      polVal (q := zq Q) G.e p u * t ^ u / dPr (q := zq Q) G.B G.E u
  else 0

/-- the consequence of the spanning claim -/
def SpanInput35 (G : LGrid T Q l) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∀ p c : ListIdx m₁ m₂ m₃ l → ℂ, p ≠ 0 →
    (∀ n : ℕ, G.R ≤ n → n < Q →
      ∑ a : ListIdx m₁ m₂ m₃ l, MvPolynomial.eval (Xt G p (zq Q ^ (n : ℤ))) (pderiv a.1 (atOne f)) *
        Xt G c (zq Q ^ (n : ℤ)) a.1 = 0) →
    c = 0

/-- **the named input**: the spanning claim of the source's proof of `lem:w3-inj`, for large admissible `Q` -/
def SpanInputQ35 : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3),
    1 / 2 < width QM.T 1 (S3.f l) → Fi1 S3 l →
    ∃ q₁ Q₁ : ℕ, 0 < q₁ ∧ ∀ Q, Admissible q₁ Q → Q₁ ≤ Q → ∀ G : LGrid QM.T Q l, SpanInput35 G (S3.f l)

/-- the property of `Q35Generic` -/
def P35 {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3) (Q : ℕ)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) : Prop :=
  ∀ y : Idx m₁ m₂ m₃ → ℤ → ℂ,
    (∀ t : ℂ, t ≠ 0 → ∑ v ∈ Finset.univ.filter (fun v => listOf v = l),
      evalAt QM.T Q x t (pderiv (some v) (S3.f l)) * evalArr QM.T Q y t v = 0) →
    ∀ v, listOf v = l → ∀ u ∈ fullDigits QM.T Q v, y v u = 0

/-- **Q35, corrected form** (`lem:w3-inj` with (eq:fi1)) -/
def Q35Fi : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → Fi1 S3 l → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ => P35 QM S3 l Q fun a u => ξ (a, u)

/-- with (eq:fi1) for every list of width `> 1/2`, `Q35Fi` is the assembler's field -/
theorem q35Generic_of_fi (hfi : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3),
    1 / 2 < width QM.T 1 (S3.f l) → Fi1 S3 l) (h : Q35Fi) : Q35Generic := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  exact h hQU QM S3 l hW (hfi QM S3 l hW) d F hCD

/-- (eq:fi1) in divisibility form, the form exported by the quarter orbit:
`u_l ∣ f_l(1,x)` and `u_l² ∤ f_l(1,x)` -/
def Fi1Div {T : Trio m₁ m₂ m₃} (S3 : S3Data T) (l : Fin 3) : Prop :=
  uPoly l ∣ atOne (S3.f l) ∧ ¬ uPoly l ^ 2 ∣ atOne (S3.f l)

theorem fi1_of_div {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {l : Fin 3} (h : Fi1Div S3 l) : Fi1 S3 l := by
  obtain ⟨⟨Bp, hB⟩, hnd⟩ := h
  refine ⟨Bp, hB, fun ⟨C, hC⟩ => hnd ⟨C, ?_⟩⟩
  rw [hB, hC]; ring

/-- the assembler's field from (eq:fi1) in divisibility form -/
theorem q35Generic_of_div (hfi : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3),
    1 / 2 < width QM.T 1 (S3.f l) → Fi1Div S3 l) (h : Q35Fi) : Q35Generic :=
  q35Generic_of_fi (fun QM S3 l hW => fi1_of_div (hfi QM S3 l hW)) h

end Circle.QF
