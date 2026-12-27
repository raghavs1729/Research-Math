import P.QC.ShortApp1
import P.QA.Companion
import P.QA.ListsTwin
import P.QA.MonoFrame
import P.QA.Unitary

/-!
# QC/AlgBranchCompanion — the companion pair of an arc list is conjugate to its unitary pair (`lem:w3-companion`)

Port to this tree of `companion_model` (proved in `lean-plan/lean/P/S45/AlgBranchGroup.lean`, branch
): one invertible `S` with `C_B S = S U`, `C_E S = S V` for `U = Dm b`, `V = Dm b · Rm b e`.
-/

open MvPolynomial Matrix Fuchs

noncomputable section

namespace Circle

namespace QC

namespace AlgBranchQG

variable {m : ℕ}

/-- a companion matrix is diagonalized by the transposed Vandermonde matrix of its roots -/
theorem compan_eigen (ω : Fin m → ℂ) (hω : Function.Injective ω) :
    IsUnit ((vandermonde ω)ᵀ).det ∧
      compan m (∏ i, (Polynomial.X - Polynomial.C (ω i))) * (vandermonde ω)ᵀ = (vandermonde ω)ᵀ * diagonal ω := by
  refine ⟨by rw [det_transpose]; exact (det_vandermonde_ne_zero_iff.2 hω).isUnit, ?_⟩
  set p := ∏ i, (Polynomial.X - Polynomial.C (ω i))
  have hpm : p.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
  have hpd : p.natDegree = m := by
    rw [Polynomial.natDegree_prod _ _ fun a _ => Polynomial.X_sub_C_ne_zero _]
    simp
  have hroot : ∀ i, p.eval (ω i) = 0 := fun i => by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  ext j i
  simp only [Matrix.mul_apply, compan, transpose_apply, vandermonde_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
    · simp [pow_succ]
    · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]
    · simp
  · have hjm : (j : ℕ) + 1 = m := by have := j.2; omega
    have h1 := hroot i
    rw [Polynomial.eval_eq_sum_range, hpd, Finset.sum_range_succ, show p.coeff m = 1 by
      rw [← hpd]; exact hpm.leadingCoeff] at h1
    rw [← pow_succ, hjm]
    have h2 := Fin.sum_univ_eq_sum_range (fun k => p.coeff k * ω i ^ k) m
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [h2]
    linear_combination -h1

/-- the values of the characteristic polynomial of a companion matrix -/
theorem det_smul_sub_compan (ω : Fin m → ℂ) (hω : Function.Injective ω) (c : ℂ) :
    (c • (1 : Matrix (Fin m) (Fin m) ℂ) - compan m (∏ i, (Polynomial.X - Polynomial.C (ω i)))).det =
      ∏ i, (c - ω i) := by
  obtain ⟨hV, h⟩ := compan_eigen ω hω
  have h1 : (c • (1 : Matrix (Fin m) (Fin m) ℂ) - compan m (∏ i, (Polynomial.X - Polynomial.C (ω i)))) *
      (vandermonde ω)ᵀ = (vandermonde ω)ᵀ * diagonal fun i => c - ω i := by
    rw [Matrix.sub_mul, h, show (diagonal fun i => c - ω i) = c • (1 : Matrix (Fin m) (Fin m) ℂ) - diagonal ω from ?_,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h2 := congrArg Matrix.det h1
  rw [det_mul, det_mul, det_diagonal, mul_comm] at h2
  exact mul_left_cancel₀ hV.ne_zero h2

/-- two companion matrices differ by a rank-one factor -/
theorem compan_rank_one {p p' : Polynomial ℂ} (hu : IsUnit (compan m p).det) :
    ∃ u v : Fin m → ℂ, compan m p' = (1 + vecMulVec u v) * compan m p := by
  let r : Fin m → ℂ := fun k => p.coeff k - p'.coeff k
  let u : Fin m → ℂ := fun j => if (j : ℕ) + 1 < m then 0 else 1
  refine ⟨u, r ᵥ* (compan m p)⁻¹, ?_⟩
  rw [Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  ext j k
  simp only [Matrix.add_apply, vecMulVec_apply, compan, u, r]
  split_ifs <;> ring

/-- no start of an arc is an end modulo one -/
theorem ee_b_ne_ee_e (X : ArcList m) (l i : Fin m) : ee (X.b l) ≠ ee (X.e i) := by
  intro h
  obtain ⟨n, hn⟩ := (ee_eq_ee_iff _ _).mp h
  have hl := X.pos l
  have hi := X.pos i
  have w1 := X.wrap l i
  have w2 := X.wrap i l
  rcases lt_trichotomy l i with h1 | h1 | h1
  · have h2 := X.ordered l i h1
    have a1 : (n : ℝ) < 0 := by linarith
    have a2 : (-1 : ℝ) < n := by linarith
    have : n < 0 := by exact_mod_cast a1
    have : -1 < n := by exact_mod_cast a2
    omega
  · subst h1
    have a1 : (n : ℝ) < 0 := by linarith
    have a2 : (-1 : ℝ) < n := by linarith
    have : n < 0 := by exact_mod_cast a1
    have : -1 < n := by exact_mod_cast a2
    omega
  · have h2 := X.ordered i l h1
    have a1 : (0 : ℝ) < n := by linarith
    have a2 : (n : ℝ) < 1 := by linarith
    have : 0 < n := by exact_mod_cast a1
    have : n < 1 := by exact_mod_cast a2
    omega

/-- **`lem:w3-companion`**: the companion pair of an arc list is conjugate to its unitary pair -/
theorem companion_model (X : ArcList m) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ, IsUnit S.det ∧
      compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.b i)))) * S = S * Dm X.b ∧
      compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.e i)))) * S = S * (Dm X.b * Rm X.b X.e) := by
  have hI := QA.interlacing X
  have hb := hI.ee_injective
  have he : Function.Injective fun i => ee (X.e i) := QA.ee_e_injective X
  obtain ⟨hV, hA⟩ := compan_eigen _ hb
  have hu : IsUnit (compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.b i))))).det := by
    have h := congrArg Matrix.det hA
    rw [det_mul, det_mul, det_diagonal, mul_comm] at h
    rw [mul_left_cancel₀ hV.ne_zero h]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => ee_ne_zero _).isUnit
  obtain ⟨u, v, huv⟩ := compan_rank_one (p' := ∏ i, (Polynomial.X - Polynomial.C (ee (X.e i)))) hu
  have hmodel : Dm X.b * Rm X.b X.e = (1 + vecMulVec (fun i => (ee (mass X.b X.e) - 1) * (ee (X.b i) * sv X.b X.e i))
      (fun i => sv X.b X.e i * (ee (X.b i))⁻¹)) * Dm X.b := by
    ext i j
    have h0 := ee_ne_zero (X.b j)
    simp only [Dm, Rm, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq]; field_simp
    · simp only [Matrix.one_apply_ne hij]; field_simp; ring
  have hchar : ∀ c : ℂ, (c • (1 : Matrix (Fin m) (Fin m) ℂ) - Dm X.b * Rm X.b X.e).det = ∏ i, (c - ee (X.e i)) :=
    fun c => by
      have h := Matrix.eval_charpoly (Dm X.b * Rm X.b X.e) c
      rw [← model_eq, charpoly_model hI, Polynomial.eval_prod] at h
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
      rw [h, model_eq, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  refine QA.companion_conj hb (fun _ => ee_ne_zero _) hV (P₂ := 1) (by simp) hA (by simp [Dm]) huv hmodel
    (fun l => ?_) (fun l => ?_)
  · rw [det_smul_sub_compan _ he, hchar]
  · rw [det_smul_sub_compan _ he]
    exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (ee_b_ne_ee_e X l i)


end AlgBranchQG

end QC

end Circle
