import P.S45.Separate
import P.Circle.ValStatements

/-!
# S45/MixedZero — B4.11, the numerator must vanish (mixednorm.md l.170–227)

`mixed_zero_of`: let `M = ∏_{s∈Δ} m_s`. Suppose `L·M = A` with `L, A ∈ ℂ[z, x]`, `w(L) < 1`, `A(1, x) = 0`, and
`x_u x_v m_s` is regular for an extension of each of the two monomial valuations `x = z^b X` at `z = 0` and
`x = z^e X` at `z = ∞` (B4.10 (b)). Then `M = 0`. The inputs come from: B4.9 with B4.8, `k = 2` (the width of `L`),
B4.10 (a) (no vertical poles, so `A` is a polynomial), and the distinguished branch at `z = 1` (`A(1, x) = 0`).
-/

open MvPolynomial Finsupp
open CirclePlan.Poly CirclePlan.Poly.Window CirclePlan.Poly.ReducedWidth

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem expNegR_le {q q' : ℝ} : expNegR q ≤ expNegR q' ↔ q' ≤ q := by
  rw [expNegR, expNegR, WithZero.coe_le_coe, Multiplicative.ofAdd_le, neg_le_neg_iff]

theorem polyBar_mul (f g : Pwx m₁ m₂ m₃) : polyBar (f * g) = polyBar f * polyBar g := by
  simp only [polyBar, map_mul]

theorem polyBar_pow (f : Pwx m₁ m₂ m₃) (n : ℕ) : polyBar (f ^ n) = polyBar f ^ n := by
  simp only [polyBar, map_pow]

theorem polyBar_ne_zero {f : Pwx m₁ m₂ m₃} (hf : f ≠ 0) : polyBar f ≠ 0 := by
  intro h
  have h1 := (map_eq_zero (algebraMap (Kzx m₁ m₂ m₃) 𝕂)).1 h
  exact hf (IsFractionRing.injective _ (Kzx m₁ m₂ m₃) (by rw [h1, map_zero]))

/-- the valuation at `z = 0` compares the lowest weights -/
theorem lowW_le_of_val (T : Trio m₁ m₂ m₃) {v : Valuation 𝕂 Γr} (hv : IsMonomialExt 1 T.startOf v)
    {P L : Pwx m₁ m₂ m₃} (hP : P ≠ 0) (hL : L ≠ 0) (h : v (polyBar P) ≤ v (polyBar L)) :
    ∀ s ∈ P.support, lowW (lo T 1) L hL ≤ weight (lo T 1) s := by
  have hw : ∀ s : ZX m₁ m₂ m₃ →₀ ℕ, (1 : ℝ) * (s none : ℝ) + ∑ a, T.startOf a * (s (some a) : ℝ) =
      weight (lo T 1) s := fun s => by
    rw [lo, weight_wt]
    simp only [Nat.cast_one, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hv P (support_nonempty.2 hP), hv L (support_nonempty.2 hL), expNegR_le] at h
  intro s hs
  have h1 := h.trans (Finset.inf'_le _ hs)
  refine le_trans ?_ (h1.trans (hw s).le)
  refine Finset.le_inf' _ _ fun t ht => ?_
  rw [hw]
  exact (inWin_self (lo := lo T 1) (hi := hi T 1) hL t ht).1

/-- the valuation at `z = ∞` compares the highest weights -/
theorem topW_le_of_val (T : Trio m₁ m₂ m₃) {v : Valuation 𝕂 Γr}
    (hv : IsMonomialExt (-1) (fun a => -T.endOf a) v)
    {P L : Pwx m₁ m₂ m₃} (hP : P ≠ 0) (hL : L ≠ 0) (h : v (polyBar P) ≤ v (polyBar L)) :
    ∀ s ∈ P.support, weight (hi T 1) s ≤ topWeight (hi T 1) L hL := by
  have hw : ∀ s : ZX m₁ m₂ m₃ →₀ ℕ, (-1 : ℝ) * (s none : ℝ) + ∑ a, -T.endOf a * (s (some a) : ℝ) =
      -weight (hi T 1) s := fun s => by
    rw [hi, weight_wt]
    simp only [Nat.cast_one, one_mul, neg_mul, neg_add, Finset.sum_neg_distrib]
    congr 2
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hv P (support_nonempty.2 hP), hv L (support_nonempty.2 hL), expNegR_le] at h
  intro s hs
  have h1 := h.trans (Finset.inf'_le _ hs)
  have h2 : -topWeight (hi T 1) L hL ≤ -weight (hi T 1) s := by
    refine le_trans ?_ (h1.trans (hw s).le)
    refine Finset.le_inf' _ _ fun t ht => ?_
    rw [hw]
    exact neg_le_neg (weight_le_topWeight _ hL ht)
  linarith

/-- **B4.11**, last step -/
theorem mixed_zero_of (T : Trio m₁ m₂ m₃) {ι : Type*} (Δ : Finset ι) (m : ι → 𝕂)
    (u w : Idx m₁ m₂ m₃) {L A : Pwx m₁ m₂ m₃} (hL : L ≠ 0)
    (hA : polyBar L * ∏ s ∈ Δ, m s = polyBar A) (hwL : width T 1 L < 1) (hA1 : atOne A = 0)
    {v₀ v₁ : Valuation 𝕂 Γr} (hv₀ : IsMonomialExt 1 T.startOf v₀)
    (hv₁ : IsMonomialExt (-1) (fun a => -T.endOf a) v₁)
    (h₀ : ∀ s ∈ Δ, v₀ (xBar u * xBar w * m s) ≤ 1) (h₁ : ∀ s ∈ Δ, v₁ (xBar u * xBar w * m s) ≤ 1) :
    ∏ s ∈ Δ, m s = 0 := by
  classical
  by_cases hA0 : A = 0
  · rw [hA0] at hA
    have : polyBar (0 : Pwx m₁ m₂ m₃) = 0 := by simp [polyBar]
    rw [this] at hA
    exact (mul_eq_zero.1 hA).resolve_left (polyBar_ne_zero hL)
  exfalso
  set P : Pwx m₁ m₂ m₃ := (X (some u) * X (some w)) ^ Δ.card * A
  have hX : (X (some u) * X (some w) : Pwx m₁ m₂ m₃) ^ Δ.card ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  have hP : P ≠ 0 := mul_ne_zero hX hA0
  have hPL : polyBar P = polyBar L * ∏ s ∈ Δ, (xBar u * xBar w * m s) := by
    have hx : polyBar (X (some u) * X (some w) : Pwx m₁ m₂ m₃) = xBar u * xBar w := polyBar_mul _ _
    rw [polyBar_mul, polyBar_pow, hx, ← hA, Finset.prod_mul_distrib, Finset.prod_const]; ring
  have hval : ∀ v : Valuation 𝕂 Γr, (∀ s ∈ Δ, v (xBar u * xBar w * m s) ≤ 1) →
      v (polyBar P) ≤ v (polyBar L) := by
    intro v hv
    rw [hPL, map_mul, map_prod]
    exact mul_le_of_le_one_right' (Finset.prod_le_one hv)
  have hwin : InWin (lo T 1) (hi T 1) (lowW (lo T 1) L hL) (topWeight (hi T 1) L hL) P := fun s hs =>
    ⟨lowW_le_of_val T hv₀ hP hL (hval v₀ h₀) s hs, topW_le_of_val T hv₁ hP hL (hval v₁ h₁) s hs⟩
  apply hP
  refine eq_zero_of_inWin T 1 hwin ?_ ?_
  · rw [← width_eq T 1 hL]; exact hwL
  · rw [atOne_eq, map_mul, ← atOne_eq A, hA1, mul_zero]

end S45

end Circle
