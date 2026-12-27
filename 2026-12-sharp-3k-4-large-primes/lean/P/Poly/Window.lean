import P.Width
import P.Poly.Euler

/-!
# Weight windows of polynomials

For real weights `lo, hi : σ → ℝ` (in B5.1: `lo = (1, d·b)`, `hi = (1, d·e)` on the variables
`(w, x)`), a polynomial lies in the window `[l, h]` if every monomial `s` of its support has
`l ≤ weight lo s` and `weight hi s ≤ h`. Windows are stable under sums, constant multiples and the
Euler operators `θ_i`, and add under products. The extreme window of a nonzero polynomial is
`[-topWeight (-lo) P, topWeight hi P]` (`topWeight` from `P/Width.lean`).
-/

open MvPolynomial Finsupp

namespace CirclePlan.Poly.Window

variable {σ R : Type*} [CommRing R] {lo hi : σ → ℝ} {l h l' h' : ℝ}

/-- every monomial of `P` has weight interval inside `[l, h]` -/
def InWin (lo hi : σ → ℝ) (l h : ℝ) (P : MvPolynomial σ R) : Prop :=
  ∀ s ∈ P.support, l ≤ weight lo s ∧ weight hi s ≤ h

theorem InWin.of_subset {P Q : MvPolynomial σ R} (hs : P.support ⊆ Q.support)
    (hQ : InWin lo hi l h Q) : InWin lo hi l h P := fun s h => hQ s (hs h)

theorem InWin.mono {P : MvPolynomial σ R} (hP : InWin lo hi l h P) (hl : l' ≤ l) (hh : h ≤ h') :
    InWin lo hi l' h' P := fun s hs => ⟨hl.trans (hP s hs).1, (hP s hs).2.trans hh⟩

theorem inWin_zero : InWin lo hi l h (0 : MvPolynomial σ R) := by
  intro s hs; simp at hs

theorem InWin.add [DecidableEq σ] {P Q : MvPolynomial σ R} (hP : InWin lo hi l h P)
    (hQ : InWin lo hi l h Q) : InWin lo hi l h (P + Q) := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h1
  · exact hP s h1
  · exact hQ s h1

theorem InWin.neg {P : MvPolynomial σ R} (hP : InWin lo hi l h P) : InWin lo hi l h (-P) :=
  hP.of_subset (by rw [support_neg])

theorem InWin.sub [DecidableEq σ] {P Q : MvPolynomial σ R} (hP : InWin lo hi l h P)
    (hQ : InWin lo hi l h Q) : InWin lo hi l h (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

theorem InWin.C_mul {P : MvPolynomial σ R} (hP : InWin lo hi l h P) (c : R) :
    InWin lo hi l h (C c * P) := by
  classical
  refine hP.of_subset fun s hs => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C_mul] at hs
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hs)

theorem inWin_sum [DecidableEq σ] {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ R)
    (hf : ∀ i ∈ t, InWin lo hi l h (f i)) : InWin lo hi l h (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using inWin_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem InWin.mul [DecidableEq σ] {P Q : MvPolynomial σ R} {l₂ h₂ : ℝ} (hP : InWin lo hi l h P)
    (hQ : InWin lo hi l₂ h₂ Q) : InWin lo hi (l + l₂) (h + h₂) (P * Q) := by
  intro s hs
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hs)
  rw [map_add, map_add]
  exact ⟨add_le_add (hP x hx).1 (hQ y hy).1, add_le_add (hP x hx).2 (hQ y hy).2⟩

theorem InWin.X_mul_pderiv {P : MvPolynomial σ R} (hP : InWin lo hi l h P) (i : σ) :
    InWin lo hi l h (X i * pderiv i P) :=
  hP.of_subset (support_X_mul_pderiv_subset i P)

theorem weight_neg (w : σ → ℝ) (s : σ →₀ ℕ) : weight (-w) s = -weight w s := by
  simp only [weight_apply, Pi.neg_apply, smul_neg, Finsupp.sum_neg]

theorem weight_mono {w w' : σ → ℝ} (hw : ∀ i, w i ≤ w' i) (s : σ →₀ ℕ) :
    weight w s ≤ weight w' s := by
  simp only [weight_apply, Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (hw i) (Nat.zero_le _)

/-- the least left end of the window of a nonzero polynomial -/
noncomputable def lowW (lo : σ → ℝ) (P : MvPolynomial σ R) (hP : P ≠ 0) : ℝ :=
  -topWeight (-lo) P hP

theorem inWin_self {P : MvPolynomial σ R} (hP : P ≠ 0) :
    InWin lo hi (lowW lo P hP) (topWeight hi P hP) P := by
  intro s hs
  refine ⟨?_, weight_le_topWeight hi hP hs⟩
  have := weight_le_topWeight (-lo) hP hs
  rw [weight_neg] at this
  unfold lowW
  linarith

theorem InWin.topWeight_le {P : MvPolynomial σ R} (hP : P ≠ 0) (hw : InWin lo hi l h P) :
    topWeight hi P hP ≤ h := by
  obtain ⟨s, hs, hst⟩ := exists_topWeight hi hP
  rw [← hst]; exact (hw s hs).2

theorem InWin.le_lowW {P : MvPolynomial σ R} (hP : P ≠ 0) (hw : InWin lo hi l h P) :
    l ≤ lowW lo P hP := by
  obtain ⟨s, hs, hst⟩ := exists_topWeight (-lo) hP
  unfold lowW
  rw [← hst, weight_neg, neg_neg]; exact (hw s hs).1

theorem lowW_mul [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    lowW lo (P * Q) (mul_ne_zero hP hQ) = lowW lo P hP + lowW lo Q hQ := by
  unfold lowW; rw [topWeight_mul (-lo) hP hQ]; ring

/-- width of a nonzero polynomial -/
theorem lowW_le_topWeight {P : MvPolynomial σ R} (hP : P ≠ 0) (hlh : ∀ i, lo i ≤ hi i) :
    lowW lo P hP ≤ topWeight hi P hP := by
  obtain ⟨s, hs⟩ := support_nonempty.mpr hP
  exact ((inWin_self (hi := hi) hP s hs).1.trans (weight_mono hlh s)).trans
    ((inWin_self (lo := lo) hP s hs).2)

end CirclePlan.Poly.Window
