import P.S45.CoverGen

/-!
# S45/CoverCore — the cover data without the width bound, for the main theorem and the quarter

`CoverCore T f` is `CoverData T a f` without its last field `D_width : 𝒲(∏_j D_j) < a`: everything
B4.13–B4.15 deliver except the norm count (B4.15 (v), which is B4.8 with `k = 1` and has a strict form
`< a` in the main theorem and a non-strict form `≤ 1/4` at the quarter). The width bound is supplied
separately:

* main theorem: `CoverCore.toData cc a hW` with `hW : 𝒲(∏ D_j) < a` (`a` the mass, `a ≤ 1/2`), then
  `cover_factorization_lt`; or directly `CoverCore.cover_lt`.
* quarter: `CoverCore.toData cc (1/2) _` with
  `𝒲(∏ D_j) ≤ 1/4 < 1/2`, which is exactly the quarter block's `QCoverData`:
  `⟨cc.toData (1/2) (cc.lt_half_of_le h), h⟩` for `h : width T cc.d (∏ j, cc.D j) ≤ 1/4`;
  or directly `CoverCore.cover_le` (`quarter_cover` conclusion with `· ≤ b`, any `b < 1/2`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **What B4.13–B4.15 deliver, except the reduced-width bound** (fields as in `CoverData`) -/
structure CoverCore (T : Trio m₁ m₂ m₃) (f : Fin 3 → Pwx m₁ m₂ m₃) where
  d : ℕ
  hd : 0 < d
  F : Fin 3 → Pwx m₁ m₂ m₃
  F_list : ∀ l, OnlyList l (F l)
  F_irr : ∀ l, Irreducible (F l)
  F_prim : ∀ l, LaurentPrimitive (F l)
  F_hom : ∀ l, HomogX (F l)
  F_dvd : ∀ l, F l ∣ coverSubst d (f l)
  F_conj : ∀ l, ∀ i < d, ∀ j < d, i ≠ j →
    ¬ Associated (rot (zetaPow d i) (F l)) (rot (zetaPow d j) (F l))
  F_graph : ∀ l, uPoly l ∣ atOne (F l)
  n : ℕ
  D : Fin n → Pwx m₁ m₂ m₃
  e : Fin n → ℤ
  e_ne : ∀ j, e j ≠ 0
  D_irr : ∀ j, Irreducible (D j)
  D_prim : ∀ j, LaurentPrimitive (D j)
  D_hom : ∀ j, HomogX (D j)
  D_ne : ∀ j j', j ≠ j' → ¬ Associated (D j) (D j')
  spec : ∃ c : ℂ, c ≠ 0 ∧ (∏ l, atOne (F l)) * ∏ j, atOne (D j) ^ (e j).toNat =
    C c * (∏ l, uPoly l) * ∏ j, atOne (D j) ^ (-e j).toNat

variable {T : Trio m₁ m₂ m₃} {f : Fin 3 → Pwx m₁ m₂ m₃}

/-- the cover data at any `a` above the reduced width -/
def CoverCore.toData (cc : CoverCore T f) (a : ℝ) (hW : width T cc.d (∏ j, cc.D j) < a) :
    CoverData T a f :=
  { cc with D_width := hW }

@[simp] theorem CoverCore.toData_d (cc : CoverCore T f) (a : ℝ) (hW) : (cc.toData a hW).d = cc.d := rfl
@[simp] theorem CoverCore.toData_D (cc : CoverCore T f) (a : ℝ) (hW) : (cc.toData a hW).D = cc.D := rfl
@[simp] theorem CoverCore.toData_F (cc : CoverCore T f) (a : ℝ) (hW) : (cc.toData a hW).F = cc.F := rfl

/-- forgetting the width bound -/
def CoverData.toCore {a : ℝ} (cd : CoverData T a f) : CoverCore T f :=
  { cd with }

theorem CoverCore.lt_half_of_le (cc : CoverCore T f) {b : ℝ} (hb : b < 1 / 2)
    (h : width T cc.d (∏ j, cc.D j) ≤ b) : width T cc.d (∏ j, cc.D j) < 1 / 2 :=
  lt_of_le_of_lt h hb

/-- **main theorem** (strict bound `< a`, `a ≤ 1/2`) -/
theorem CoverCore.cover_lt (cc : CoverCore T f) (hf : ∀ l, Irreducible (f l)) {a : ℝ}
    (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hW : width T cc.d (∏ j, cc.D j) < a) :
    0 < cc.d ∧ ∀ l : Fin 3, ∃ F : Pwx m₁ m₂ m₃,
      OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
      (∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
        X none ^ r₁ * coverSubst cc.d (f l) =
          C c * X none ^ r₂ *
            ∏ j : Fin cc.d, rot (Complex.exp (2 * Real.pi * Complex.I * j / cc.d)) F) ∧
      width T cc.d F = width T 1 (f l) ∧
      Eq6With T cc.d l F (· < a) :=
  cover_factorization_lt (cc.toData a hW) hf ha h₁ h₂ h₃

/-- **quarter** (non-strict bound `≤ b`, any `b < 1/2`; the quarter has `b = 1/4`) -/
theorem CoverCore.cover_le (cc : CoverCore T f) (hf : ∀ l, Irreducible (f l)) {b : ℝ}
    (hb : b < 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hW : width T cc.d (∏ j, cc.D j) ≤ b) :
    0 < cc.d ∧ ∀ l : Fin 3, ∃ F : Pwx m₁ m₂ m₃,
      OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
      (∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
        X none ^ r₁ * coverSubst cc.d (f l) =
          C c * X none ^ r₂ *
            ∏ j : Fin cc.d, rot (Complex.exp (2 * Real.pi * Complex.I * j / cc.d)) F) ∧
      width T cc.d F = width T 1 (f l) ∧
      Eq6With T cc.d l F (· ≤ b) :=
  cover_factorization_le (cc.toData (1 / 2) (cc.lt_half_of_le hb hW)) hf (le_refl _) h₁ h₂ h₃ hW

end S45

end Circle
