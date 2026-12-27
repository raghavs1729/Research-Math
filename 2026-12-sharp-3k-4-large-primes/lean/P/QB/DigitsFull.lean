import P.QB.FourierFull

/-!
# QB/DigitsFull — full digits of one list are distinct modulo `Q` (any `Q > 0`)

quarter/roots.md l.264 ("Within each list the digits are distinct modulo `Q`"), the hypothesis `hdist` of
`section_zero_of_sums` (`QB/FourierFull.lean`). For an `ArcList` (`b_i < e_i < b_j` for `i < j`,
`e_j < b_i + 1`) all closed digits `[⌈Q b_i⌉, ⌊Q e_i⌋]` lie in a window of length `< Q`, and digits of
different arcs differ. No largeness of `Q` is needed (`digits_distinct` treats approximate windows
and needs `Q ≥ Q₀`).

`section_zero_of_sums'` is Q38's last step for a trio, with no hypothesis on the digits.
-/

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

lemma digit_bounds {Q : ℕ} {b e : ℝ} {u : ℤ} (hu : u ∈ Finset.Icc ⌈(Q : ℝ) * b⌉ ⌊(Q : ℝ) * e⌋) :
    (Q : ℝ) * b ≤ u ∧ (u : ℝ) ≤ Q * e := by
  rw [Finset.mem_Icc] at hu
  exact ⟨Int.ceil_le.1 hu.1, Int.le_floor.1 hu.2⟩

lemma eq_of_dvd_of_lt {Q : ℕ} {u u' : ℤ} (h : (u : ZMod Q) = u') (h1 : (u' : ℝ) - u < Q)
    (h2 : (u : ℝ) - u' < Q) : u = u' := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  have habs : |u' - u| < (Q : ℤ) := by
    rw [abs_lt]; constructor
    · have : ((u : ℝ) - u' : ℝ) < Q := h2
      have h3 : u - u' < (Q : ℤ) := by exact_mod_cast this
      linarith
    · exact_mod_cast h1
  have := Int.eq_zero_of_abs_lt_dvd hd habs
  linarith

/-- **digits of one arc list are distinct modulo `Q`** -/
theorem arcList_digits (X : ArcList m₁) {Q : ℕ} (hQ : 0 < Q) {i j : Fin m₁} {u u' : ℤ}
    (hu : u ∈ Finset.Icc ⌈(Q : ℝ) * X.b i⌉ ⌊(Q : ℝ) * X.e i⌋)
    (hu' : u' ∈ Finset.Icc ⌈(Q : ℝ) * X.b j⌉ ⌊(Q : ℝ) * X.e j⌋)
    (h : (u : ZMod Q) = u') : i = j ∧ u = u' := by
  obtain ⟨h1, h2⟩ := digit_bounds hu
  obtain ⟨h3, h4⟩ := digit_bounds hu'
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  rcases lt_trichotomy i j with hij | rfl | hij
  · exfalso
    have a1 : (Q : ℝ) * X.e i < Q * X.b j := mul_lt_mul_of_pos_left (X.ordered i j hij) hQ'
    have a2 : (Q : ℝ) * X.e j < Q * (X.b i + 1) := mul_lt_mul_of_pos_left (X.wrap i j) hQ'
    have := eq_of_dvd_of_lt h (by nlinarith) (by nlinarith)
    subst this
    linarith
  · have a2 : (Q : ℝ) * X.e i < Q * (X.b i + 1) := mul_lt_mul_of_pos_left (X.wrap i i) hQ'
    exact ⟨rfl, eq_of_dvd_of_lt h (by nlinarith) (by nlinarith)⟩
  · exfalso
    have a1 : (Q : ℝ) * X.e j < Q * X.b i := mul_lt_mul_of_pos_left (X.ordered j i hij) hQ'
    have a2 : (Q : ℝ) * X.e i < Q * (X.b j + 1) := mul_lt_mul_of_pos_left (X.wrap j i) hQ'
    have := eq_of_dvd_of_lt h (by nlinarith) (by nlinarith)
    subst this
    linarith

/-- **the full digits of one list of a trio are distinct modulo `Q`** (`hdist` of
`section_zero_of_sums`) -/
theorem fullDigits_distinct (T : Trio m₁ m₂ m₃) {Q : ℕ} (hQ : 0 < Q) (l : Fin 3) :
    ∀ v w : Idx m₁ m₂ m₃, listOf v = l → listOf w = l →
      ∀ u ∈ fullDigits T Q v, ∀ u' ∈ fullDigits T Q w, (u : ZMod Q) = u' → v = w ∧ u = u' := by
  intro v w hv hw u hu u' hu' h
  rcases v with i | i | i <;> rcases w with j | j | j <;>
    simp only [listOf] at hv hw <;> subst hv <;> (try exact absurd hw (by decide)) <;>
    simp only [fullDigits, Trio.startOf, Trio.endOf] at hu hu'
  · obtain ⟨rfl, rfl⟩ := arcList_digits T.A hQ hu hu' h; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := arcList_digits T.B hQ hu hu' h; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := arcList_digits T.C hQ hu hu' h; exact ⟨rfl, rfl⟩

/-- **Q38, last step, for a trio**: a family on the full digits of list `l` whose list sum vanishes at
every `Q`-th root of unity is zero on the list (`section_zero_of_sums` with `fullDigits_distinct`) -/
theorem section_zero_of_sums' (T : Trio m₁ m₂ m₃) {Q : ℕ} (hQ : 0 < Q) (l : Fin 3)
    (y : Idx m₁ m₂ m₃ → ℤ → ℂ) (h : ∀ ζ : ℂ, ζ ^ Q = 1 → listSum l (evalArr T Q y ζ) = 0) :
    ∀ v, listOf v = l → ∀ u ∈ fullDigits T Q v, y v u = 0 :=
  section_zero_of_sums T hQ l y (fullDigits_distinct T hQ l) h

end Circle.QB
