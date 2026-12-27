import P.Circle.Q35Statements
import P.Circle.S5Defs

/-!
# QB/UpperWidth — `quarter_upper_width` (Q35–Q38) from Q37 (strengthened) and Q38

**Statement check (`quarter_markedPoints`, `Circle/Q35Statements.lean` l.60–80).** The degree-zero
contradiction (quarter/roots.md l.223–265, Q38) uses, about the data `(X, t_ξ)` produced by Q37, more than
(2) and (3):
* (a) the contraction rank **drops** at every moved point, and `t_ξ^Q ≠ 1` (roots.md l.250–252: "the
  numerator vanishes at the moved points by the rank drop since `t_ξ^Q ≠ 1`");
* (b) the contraction has full generic rank `2r` (l.226–227);
* (c) at each unmarked root of `P` the rank is `2r` and the kernel is tangent to the chosen list equation
  (l.227–243, 260–261);
* (d) the chosen list's input sum is nonzero at every `Q`-th root of unity (l.262–264).
existential form records only (2), (3) and distinct nonzero marked points; an arbitrary
`(X, t_ξ)` with those properties need not satisfy (a)–(d), so Q38 cannot be stated as "the conclusion of
`quarter_markedPoints` is contradictory". `QuarterMarkedData` adds (a)–(d) (as in the width argument's
`unmarkedTangency` (i), (ii), (iv), adapted to full digits and Laurent evaluation); `QuarterMarkedData.weak`
shows it implies conclusion, so `Q37Strong` strengthens `quarter_markedPoints`.

* `QuarterMarkedData` — the data of Q37 with (a)–(d).
* `Q37Strong` — Q37: for `w(f_l) > 1/2` and admissible large `Q`, such data exist.
* `Q38DegreeZero` — Q38: for admissible large `Q`, such data at `w(f_l) > 1/2` are contradictory.
* `quarter_upper_width'` — `quarter_upper_width` from `Q37Strong` and `Q38DegreeZero`.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace QB

variable {m₁ m₂ m₃ : ℕ}

/-- **the data of Q37 at one list**, with what Q38 uses: full-digit coefficients `x` on all lists and
`R = Q/4` moved points `tm` -/
structure QuarterMarkedData (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3) (Q : ℕ)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ) : Prop where
  inj : Function.Injective tm
  ne_zero : ∀ ξ, tm ξ ≠ 0
  /-- (2) -/
  eq2 : ∀ ξ i, evalAt QM.T Q x (tm ξ) (S3.f i) = 0
  /-- (a) rank drop at the moved points, which are off the grid -/
  off_grid : ∀ ξ, tm ξ ^ Q ≠ 1
  rank_drop : ∀ ξ, (omegaAt QM.T (tm ξ ^ Q) (evalArr QM.T Q x (tm ξ))).rank < twoR QM.T
  /-- (b) full generic rank, attained at some nonzero point -/
  generic_rank : ∃ t₀ : ℂ, t₀ ≠ 0 ∧ (omegaAt QM.T (t₀ ^ Q) (evalArr QM.T Q x t₀)).rank = twoR QM.T
  /-- (c) maximal rank and tangency at the unmarked roots of `P = f_l(T^Q, X(T))` -/
  unmarked : ∀ t : ℂ, t ≠ 0 → evalAt QM.T Q x t (S3.f l) = 0 → t ∉ Set.range tm →
    (omegaAt QM.T (t ^ Q) (evalArr QM.T Q x t)).rank = twoR QM.T ∧
    ∀ h : Idx m₁ m₂ m₃ → ℂ, omegaAt QM.T (t ^ Q) (evalArr QM.T Q x t) *ᵥ h = 0 →
      ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
        evalAt QM.T Q x t (pderiv (some v) (S3.f l)) * h v = 0
  /-- (d) the list's input sum is nonzero at every `Q`-th root of unity -/
  sum_ne : ∀ ζ : ℂ, ζ ^ Q = 1 → listSum l (evalArr QM.T Q x ζ) ≠ 0
  /-- (3) -/
  eq3 : ∀ y : Idx m₁ m₂ m₃ → ℤ → ℂ, (∀ v, listOf v ≠ l → ∀ u, y v u = 0) →
    (∀ t : ℂ, t ≠ 0 → evalAt QM.T Q x t (S3.f l) = 0 → t ∉ Set.range tm →
      ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
        evalAt QM.T Q x t (pderiv (some v) (S3.f l)) * evalArr QM.T Q y t v = 0) →
    ∃ c : ℂ, ∀ v, listOf v = l → ∀ u ∈ fullDigits QM.T Q v, y v u = c * x v u

/-- the strengthened data give `quarter_markedPoints` conclusion at `Q` -/
theorem QuarterMarkedData.weak {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {l : Fin 3} {Q : ℕ}
    {x : Idx m₁ m₂ m₃ → ℤ → ℂ} {tm : Fin (Q / 4) → ℂ} (h : QuarterMarkedData QM S3 l Q x tm) :
    Function.Injective tm ∧ (∀ ξ, tm ξ ≠ 0) ∧
        (∀ ξ i, evalAt QM.T Q x (tm ξ) (S3.f i) = 0) ∧
        ∀ y : Idx m₁ m₂ m₃ → ℤ → ℂ, (∀ v, listOf v ≠ l → ∀ u, y v u = 0) →
          (∀ t : ℂ, t ≠ 0 → evalAt QM.T Q x t (S3.f l) = 0 → t ∉ Set.range tm →
            ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
              evalAt QM.T Q x t (pderiv (some v) (S3.f l)) * evalArr QM.T Q y t v = 0) →
          ∃ c : ℂ, ∀ v, listOf v = l → ∀ u ∈ fullDigits QM.T Q v, y v u = c * x v u :=
  ⟨h.inj, h.ne_zero, h.eq2, h.eq3⟩

/-- **Q37, strengthened** (quarter/roots.md l.149–221 with l.223–243): for `w(f_l) > 1/2` and every
admissible large `Q`, data `QuarterMarkedData` exist. -/
def Q37Strong : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → Q₀ ≤ Q →
      ∃ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ), QuarterMarkedData QM S3 l Q x tm

/-- **Q38, the degree-zero contradiction** (quarter/roots.md l.244–265): for admissible large `Q`, data
`QuarterMarkedData` at a list with `w(f_l) > 1/2` are contradictory. -/
def Q38DegreeZero : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → Q₀ ≤ Q →
      ∀ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ), ¬ QuarterMarkedData QM S3 l Q x tm

/-- **Q35–Q38**: `quarter_upper_width` from `Q37Strong` and `Q38DegreeZero` -/
theorem quarter_upper_width' (h37 : Q37Strong) (h38 : Q38DegreeZero) (hQU : QuarterUnitaryRankBound)
    (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3) :
    width QM.T 1 (S3.f l) ≤ 1 / 2 := by
  by_contra hW'
  have hW := not_le.1 hW'
  obtain ⟨q₀, Q₀, hq₀, h1⟩ := h37 hQU QM S3 l hW
  obtain ⟨q₀', Q₀', hq₀', h2⟩ := h38 hQU QM S3 l hW
  set Q := q₀ * q₀' * (Q₀ + Q₀' + 1)
  have hQpos : 0 < Q := Nat.mul_pos (Nat.mul_pos hq₀ hq₀') (Nat.succ_pos _)
  have hle : Q₀ + Q₀' + 1 ≤ Q :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hq₀ hq₀')
  obtain ⟨x, tm, hd⟩ := h1 Q ⟨hQpos, (dvd_mul_right q₀ q₀').mul_right _⟩ (by omega)
  exact h2 Q ⟨hQpos, (dvd_mul_left q₀' q₀).mul_right _⟩ (by omega) x tm hd

end QB

end Circle
