import P.Grid.GridRun

/-!
# Grid/GridDeriv — the first-order coefficient of `𝖬_y` at a run root is the local test

w1-second.tex (O2) and the proof of Lemma `lem:kerneleq`: at a `Q`-th root of unity `ξ` where the arc
values `V = v(ξ)` of the input have list sums zero (a run frequency), `𝖬_y(ξ) = 0` and
`ξ · 𝖬_y'(ξ) = Q · Δ (ι_V S + ι_P J) Δ` with `P = p(ξ)` the derivative data and `Δ = diag(ξ^{⌈Q b_v⌉})`
(`gridMat_deriv_root`). So the first-order coefficient `𝓛₁(ξ, δ)` of the grid matrix is, up to `Δ` and
the factor `Q/ξ`, `B(v, p) ⊗ I + δ Σ_j (B(v_{j,1}, p_{j,1}) ⊗ P_j + B(v_{j,2}, p_{j,2}) ⊗ Q_j)`: the matrix of
the simultaneous test. Proof: the exponent of the term `(u, d)` is
`Q(b_u + b_v + b_w − K) + (d − Q b_u) + (⌈Q b_v⌉ − Q b_v) + (⌈Q b_w⌉ − Q b_w)`; the first two parts give
`ι_V S + ι_P J` (`Sexp_eq`), the last two multiply `ι_V J = 0` (`contract_Jform_of_mem`).
-/

open Matrix Polynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

theorem xi_mul_deriv_monomial (ξ a : ℂ) (n : ℕ) :
    ξ * (derivative (Polynomial.C a * X ^ n)).eval ξ = a * (n : ℂ) * ξ ^ n := by
  rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- **the first-order coefficient of `𝖬_y` at a run root**: `ξ 𝖬_y'(ξ) = Q Δ (ι_V S + ι_P J) Δ` -/
theorem gridMat_deriv_root (hL : T.LiftAvoid) (c : Fin 3 → ZMod Q → ℂ) {ξ : ℂ} (hξ0 : ξ ≠ 0)
    (hξ : ξ ^ Q = 1) (hV : Vz T Q c ξ ∈ zeroSum) (v w : Idx m₁ m₂ m₃) :
    ξ * (derivative (gridMat T Q c v w)).eval ξ =
      Q * (ξ ^ liftStart T Q v * ((contract (T.Sexp (F := ℂ)) (Vz T Q c ξ) +
        contract Jform (Pz T Q c ξ)) v w * ξ ^ liftStart T Q w)) := by
  set βv : ℂ := (liftStart T Q v : ℂ) - Q * (T.startOf v : ℂ)
  set βw : ℂ := (liftStart T Q w : ℂ) - Q * (T.startOf w : ℂ)
  have hJ0 : contract (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (Vz T Q c ξ) v w = 0 := by
    rw [contract_Jform_of_mem hV]; rfl
  have hQ : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  -- each term
  have hterm : ∀ u, ∀ d ∈ repsOf T Q u,
      ξ * (derivative (Polynomial.C ((Jform u v w : ℂ) * c (listOf u) (d : ZMod Q)) *
        X ^ (gridExp T Q u v w d).toNat)).eval ξ =
      ξ ^ liftStart T Q v * ξ ^ liftStart T Q w *
        (Q * (c (listOf u) (d : ZMod Q) * ξ ^ d * T.Sexp (F := ℂ) u v w) +
          Q * ((((d : ℂ) / Q) - (T.startOf u : ℂ)) * c (listOf u) (d : ZMod Q) * ξ ^ d *
            (Jform u v w : ℂ)) +
          (βv + βw) * (c (listOf u) (d : ZMod Q) * ξ ^ d * (Jform u v w : ℂ))) := by
    intro u d hd
    rw [xi_mul_deriv_monomial]
    by_cases hJ : (Jform u v w : ℂ) = 0
    · have hS : T.Sexp (F := ℂ) u v w = 0 := by rw [Sexp_eq, hJ, zero_mul]
      rw [hJ, hS]; ring
    have h0 := gridExp_nonneg T Q hL hJ hd
    rw [pow_toNat_eq T Q hξ0 hξ h0]
    have hcast : ((gridExp T Q u v w d).toNat : ℂ) = (gridExp T Q u v w d : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [hcast, Sexp_eq]
    simp only [gridExp, βv, βw]
    push_cast
    field_simp
    ring
  simp only [gridMat, derivative_sum, eval_finsetSum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun d hd => hterm u d hd]
  have hsplit : ∀ u, ∑ d ∈ repsOf T Q u, ξ ^ liftStart T Q v * ξ ^ liftStart T Q w *
        (Q * (c (listOf u) (d : ZMod Q) * ξ ^ d * T.Sexp (F := ℂ) u v w) +
          Q * ((((d : ℂ) / Q) - (T.startOf u : ℂ)) * c (listOf u) (d : ZMod Q) * ξ ^ d *
            (Jform u v w : ℂ)) +
          (βv + βw) * (c (listOf u) (d : ZMod Q) * ξ ^ d * (Jform u v w : ℂ))) =
      ξ ^ liftStart T Q v * ξ ^ liftStart T Q w *
        (Q * (Vz T Q c ξ u * T.Sexp (F := ℂ) u v w) + Q * (Pz T Q c ξ u * (Jform u v w : ℂ)) +
          (βv + βw) * (Vz T Q c ξ u * (Jform u v w : ℂ))) := by
    intro u
    simp only [Vz, Pz, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun u _ => hsplit u]
  have hJ0' : ∑ u, Vz T Q c ξ u * (Jform u v w : ℂ) = 0 := by
    rw [← hJ0]; simp only [contract]
  simp only [contract, Matrix.add_apply]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hJ0']
  ring

end Circle.Grid
