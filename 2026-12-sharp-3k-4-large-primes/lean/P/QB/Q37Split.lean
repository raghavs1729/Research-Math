import P.QB.Q37Generic2

/-!
# QB/Q37Split — `Q37Generic2` as three inputs, one per lemma of the source

* `Q35Generic` — Lemma `lem:w3-inj`: for generic full-digit coefficients `J_X` is injective on the full digits
  of list `l` (Laurent convention).
* `Q36Phases` — Lemma `lem:w3-phases`, first part: each phase `P_j` has finitely many nonzero roots, `Q·W/d` of
  them, and different phases have no common nonzero root.
* `Q36Monodromy` — Lemma `lem:w3-phases`, second part, as used in `lem:w3-unmarked`: independence of the root
  rows of `J_X` at a set of nonzero roots of `P` depends only on its phase counts (deck transformations of
  the root covering, whose monodromy is the product of the symmetric groups of the phases).
`q37Generic2_of : Q35Generic → Q36Phases → Q36Monodromy → Q37Generic2` (thresholds combined, `Generically.and`).
-/

open MvPolynomial Module

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the common shape of the three inputs: for the cover data of a list with `w(f_l) > 1/2` and admissible
`Q` with `4d ∣ Q`, a property of generic full-digit coefficients -/
def GenericInput (P : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (_S3 : S3Data QM.T) (_l : Fin 3)
    (_Q _d : ℕ) (_F : MvPolynomial (ZX m₁ m₂ m₃) ℂ), (Idx m₁ m₂ m₃ → ℤ → ℂ) → Prop) : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ => P QM S3 l Q d F fun a u => ξ (a, u)

/-- **Q35** (`lem:w3-inj`) -/
def Q35Generic : Prop := GenericInput fun QM S3 l Q _d _F x =>
  ∀ y : Idx _ _ _ → ℤ → ℂ,
    (∀ t : ℂ, t ≠ 0 → ∑ v ∈ Finset.univ.filter (fun v => listOf v = l),
      evalAt QM.T Q x t (pderiv (some v) (S3.f l)) * evalArr QM.T Q y t v = 0) →
    ∀ v, listOf v = l → ∀ u ∈ fullDigits QM.T Q v, y v u = 0

/-- **Q36, the phases** (`lem:w3-phases`, first part) -/
def Q36Phases : Prop := GenericInput fun QM S3 l Q d F x =>
  (∀ j, (phSet QM.T Q d F j x).Finite) ∧
  (∀ j, ((phSet QM.T Q d F j x).ncard : ℝ) = Q * width QM.T 1 (S3.f l) / d) ∧
  ∀ j j' t, j ≠ j' → t ∈ phSet QM.T Q d F j x → t ∉ phSet QM.T Q d F j' x

open Classical in
/-- **Q36, the monodromy** (`lem:w3-phases`, second part, as used in `lem:w3-unmarked`) -/
def Q36Monodromy : Prop := GenericInput fun QM S3 l Q d F x =>
  ∀ S S' : Finset ℂ, (∀ t ∈ S, t ≠ 0 ∧ evalAt QM.T Q x t (S3.f l) = 0) →
    (∀ t ∈ S', t ≠ 0 ∧ evalAt QM.T Q x t (S3.f l) = 0) →
    (∀ j, (S.filter (· ∈ phSet QM.T Q d F j x)).card = (S'.filter (· ∈ phSet QM.T Q d F j x)).card) →
    LinearIndepOn ℂ (rowAt QM.T Q (S3.f l) l x) (S : Set ℂ) →
    LinearIndepOn ℂ (rowAt QM.T Q (S3.f l) l x) (S' : Set ℂ)

lemma admissible_mul {q₀ q₀' Q : ℕ} (h : Admissible (q₀ * q₀') Q) : Admissible q₀ Q ∧ Admissible q₀' Q :=
  ⟨⟨h.1, dvd_trans (dvd_mul_right _ _) h.2⟩, ⟨h.1, dvd_trans (dvd_mul_left _ _) h.2⟩⟩

/-- **`Q37Generic2` from the three inputs** -/
theorem q37Generic2_of (h35 : Q35Generic) (hph : Q36Phases) (hmon : Q36Monodromy) : Q37Generic2 := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₁, Q₁, hq₁, h1⟩ := h35 hQU QM S3 l hW d F hCD
  obtain ⟨q₂, Q₂, hq₂, h2⟩ := hph hQU QM S3 l hW d F hCD
  obtain ⟨q₃, Q₃, hq₃, h3⟩ := hmon hQU QM S3 l hW d F hCD
  refine ⟨q₁ * q₂ * q₃, Q₁ + Q₂ + Q₃, by positivity, fun Q hQ h4d hQ0 => ?_⟩
  obtain ⟨hQ12, hQ3⟩ := admissible_mul hQ
  obtain ⟨hQ1, hQ2⟩ := admissible_mul hQ12
  exact (((h1 Q hQ1 h4d (by omega)).and (h2 Q hQ2 h4d (by omega))).and (h3 Q hQ3 h4d (by omega))).mono
    fun ξ ⟨⟨hi, hf, hc, hd⟩, hs⟩ => ⟨hf, hc, hd, hi, hs⟩

end Circle.QB
