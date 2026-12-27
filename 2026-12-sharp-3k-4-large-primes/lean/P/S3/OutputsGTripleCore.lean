import P.S3.OutputsGIdxData
import P.S3.OutputsGWindow
import P.Linalg.TensorFacts

/-!
# Circle.OGrid — Grid/TripleCore — the row identities behind B2.9 (gradientoverlap.md l.100–119)

For digit-coefficient families `g, h : Fin 3 → ZMod Q → ℂ` and a base point `z`, the arc
evaluations are `Vz g z u = Σ_{d ∈ reps u} g(d) z^d` and the derivative data
`Pz g z u = Σ_d (d/Q − b_u) g(d) z^d`. For a fixed row `v`, the terms
`J(u,v,w) g(d₁) h(d₂) T^{d₁ + d₂ − Q·Ks(u,v,w)}` form a Laurent polynomial in `T` (the row `v` of the
skew matrix of kernelvariation.md applied to the output arc polynomials, divided by `T^{B_v}`).
* `row_at_root`: at `z` with `z^Q = 1` it equals `(ι_{Vz g z} J · Vz h z)_v`;
* `row_window`: its exponents lie in `[⌈−Q b_v⌉, ⌈−Q b_v⌉ + Q)` (carries, `LiftAvoid`);
* `row_linear`: the weighted sum `Σ c (E/Q) z^E` equals
  `((ι_V S + ι_P J) Vz h)_v + (ι_V J · Pz h)_v − b_v (ι_V J · Vz h)_v`.
-/

open Finset Matrix

noncomputable section

namespace Circle.OGrid

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- arc evaluations at `z` -/
def Vz (g : Fin 3 → ZMod Q → ℂ) (z : ℂ) (u : Idx m₁ m₂ m₃) : ℂ :=
  ∑ d ∈ repsOf T Q u, g (listOf u) (d : ZMod Q) * z ^ d

/-- derivative data at `z` -/
def Pz (g : Fin 3 → ZMod Q → ℂ) (z : ℂ) (u : Idx m₁ m₂ m₃) : ℂ :=
  ∑ d ∈ repsOf T Q u, (((d : ℂ) / Q) - (T.startOf u : ℂ)) * g (listOf u) (d : ZMod Q) * z ^ d

/-- the terms of row `v` -/
abbrev rowTerms : Finset (Σ _ : Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃, ℤ × ℤ) :=
  (univ : Finset (Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃)).sigma fun uw => repsOf T Q uw.1 ×ˢ repsOf T Q uw.2

/-- coefficients of row `v` -/
def rowCoef (g h : Fin 3 → ZMod Q → ℂ) (v : Idx m₁ m₂ m₃)
    (j : Σ _ : Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃, ℤ × ℤ) : ℂ :=
  (Jform j.1.1 v j.1.2 : ℂ) * g (listOf j.1.1) (j.2.1 : ZMod Q) * h (listOf j.1.2) (j.2.2 : ZMod Q)

/-- exponents of row `v` -/
def rowExp (v : Idx m₁ m₂ m₃) (j : Σ _ : Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃, ℤ × ℤ) : ℤ :=
  j.2.1 + j.2.2 - Q * Ks T j.1.1 v j.1.2

theorem contract_mulVec_apply (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (p y : Idx m₁ m₂ m₃ → ℂ) (v : Idx m₁ m₂ m₃) :
    (contract τ p *ᵥ y) v = ∑ uw : Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃, τ uw.1 v uw.2 * p uw.1 * y uw.2 := by
  simp only [mulVec, dotProduct, contract, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring

/-- the row at a `Q`-th root of unity -/
theorem row_at_root (g h : Fin 3 → ZMod Q → ℂ) (v : Idx m₁ m₂ m₃) {z : ℂ} (hz0 : z ≠ 0)
    (hz : z ^ Q = 1) :
    ∑ j ∈ rowTerms T Q, rowCoef Q g h v j * z ^ rowExp T Q v j =
      (contract Jform (Vz T Q g z) *ᵥ Vz T Q h z) v := by
  rw [contract_mulVec_apply, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun uw _ => ?_
  rw [Finset.sum_product, Vz, Vz, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  have hQK : z ^ ((Q : ℤ) * Ks T uw.1 v uw.2) = 1 := by
    rw [_root_.zpow_mul, zpow_natCast, hz, _root_.one_zpow]
  simp only [rowCoef, rowExp]
  rw [zpow_sub₀ hz0, zpow_add₀ hz0, hQK, div_one]
  ring

/-- the exponents of nonzero terms lie in a window of length `< Q` -/
theorem row_window (hL : T.LiftAvoid) (g h : Fin 3 → ZMod Q → ℂ) (v : Idx m₁ m₂ m₃) :
    ∀ j ∈ rowTerms T Q, rowCoef Q g h v j ≠ 0 →
      ⌈-(Q : ℝ) * T.startOf v⌉ ≤ rowExp T Q v j ∧
        rowExp T Q v j < ⌈-(Q : ℝ) * T.startOf v⌉ + Q := by
  rintro ⟨⟨u, w⟩, d₁, d₂⟩ hj hc
  rw [Finset.mem_sigma, Finset.mem_product] at hj
  obtain ⟨-, hd₁, hd₂⟩ := hj
  have hJ : (Jform u v w : ℂ) ≠ 0 := by
    intro h0; apply hc; simp [rowCoef, h0]
  obtain ⟨k1, k2⟩ := carry_of_ne T hL hJ
  obtain ⟨a1, a2⟩ := reps_bounds T Q hd₁
  obtain ⟨b1, b2⟩ := reps_bounds T Q hd₂
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hv := start_lt_end T v
  have hE : (rowExp T Q v ⟨(u, w), d₁, d₂⟩ : ℝ) = d₁ + d₂ - Q * Ks T u v w := by
    simp [rowExp]
  have lo : -(Q : ℝ) * T.startOf v ≤ rowExp T Q v ⟨(u, w), d₁, d₂⟩ := by
    rw [hE]; nlinarith
  have hi : (rowExp T Q v ⟨(u, w), d₁, d₂⟩ : ℝ) ≤ Q - Q * endOf T v := by
    rw [hE]; nlinarith
  refine ⟨Int.ceil_le.2 lo, ?_⟩
  have hc' := Int.le_ceil (-(Q : ℝ) * T.startOf v)
  have : (rowExp T Q v ⟨(u, w), d₁, d₂⟩ : ℝ) < ⌈-(Q : ℝ) * T.startOf v⌉ + Q := by nlinarith
  exact_mod_cast this

theorem prod_eq (c : ℂ) (A B : Finset ℤ) (F G : ℤ → ℂ) :
    c * (∑ a ∈ A, F a) * (∑ b ∈ B, G b) = ∑ a ∈ A, ∑ b ∈ B, c * F a * G b := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- the weighted row sum (the linear term at `T = z e^{t/Q}`) -/
theorem row_linear (g h : Fin 3 → ZMod Q → ℂ) (v : Idx m₁ m₂ m₃) {z : ℂ} (hz0 : z ≠ 0)
    (hz : z ^ Q = 1) :
    ∑ j ∈ rowTerms T Q, rowCoef Q g h v j * (((rowExp T Q v j : ℂ) / Q) * z ^ rowExp T Q v j) =
      ((contract (T.Sexp (F := ℂ)) (Vz T Q g z) + contract Jform (Pz T Q g z)) *ᵥ Vz T Q h z) v +
      (contract Jform (Vz T Q g z) *ᵥ Pz T Q h z) v -
      (T.startOf v : ℂ) * (contract Jform (Vz T Q g z) *ᵥ Vz T Q h z) v := by
  have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  rw [Matrix.add_mulVec, Pi.add_apply, contract_mulVec_apply, contract_mulVec_apply,
    contract_mulVec_apply, contract_mulVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun uw _ => ?_
  rw [Finset.sum_product]
  simp only [Vz, Pz]
  rw [prod_eq, prod_eq, prod_eq, prod_eq, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  have hQK : z ^ ((Q : ℤ) * Ks T uw.1 v uw.2) = 1 := by
    rw [_root_.zpow_mul, zpow_natCast, hz, _root_.one_zpow]
  simp only [rowCoef, rowExp]
  rw [zpow_sub₀ hz0, zpow_add₀ hz0, hQK, div_one, Sexp_eq]
  push_cast
  field_simp
  ring

end Circle.OGrid
