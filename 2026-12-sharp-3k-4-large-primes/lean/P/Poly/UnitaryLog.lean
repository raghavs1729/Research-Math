import Mathlib

/-!
# Every unitary matrix is the exponential of a skew-Hermitian matrix

With the `L²`-operator norm (a C⋆-norm; scoped instance) and the continuous functional calculus:
`X = cfc (z ↦ i·arg z) W`. The spectrum of a matrix is finite, so every function is continuous on it.
-/

open Matrix

namespace CirclePlan.Poly

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_skew_exp_eq (W : Matrix n n ℂ) (hW : W ∈ unitary (Matrix n n ℂ)) :
    ∃ X : Matrix n n ℂ, star X = -X ∧ NormedSpace.exp X = W := by
  have hn : IsStarNormal W := isStarNormal_of_mem_unitary hW
  have hfin := Matrix.finite_spectrum W
  set f : ℂ → ℂ := fun z => Complex.I * (Complex.arg z : ℂ)
  refine ⟨cfc f W, ?_, ?_⟩
  · rw [← cfc_star, ← cfc_neg]
    refine cfc_congr fun z _ => ?_
    simp [f, Complex.conj_ofReal]
  · have hcirc := Unitary.spectrum_subset_circle (𝕜 := ℂ) (⟨W, hW⟩ : unitary (Matrix n n ℂ))
    rw [← CFC.complex_exp_eq_normedSpace_exp (a := cfc f W),
      ← cfc_comp Complex.exp f W (hg := (hfin.image f).continuousOn _) (hf := hfin.continuousOn _)]
    conv_rhs => rw [← cfc_id' ℂ W]
    refine cfc_congr fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by simpa using hcirc hz
    simp only [Function.comp_apply, f]
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1, Complex.ofReal_one, one_mul] at this
    rw [mul_comm]
    exact this

/-- the unit of a unitary matrix -/
def unitOfUnitary (U : Matrix n n ℂ) (hU : U ∈ unitary (Matrix n n ℂ)) : (Matrix n n ℂ)ˣ :=
  ⟨U, star U, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff'.mp hU⟩

/-- **`SU(n) = exp(su(n))`**: every special unitary matrix is `exp X` with `X` traceless
skew-Hermitian (fact (M4) of the paper part `w3-mono.tex`). -/
theorem exists_traceless_skew_exp_eq (W : Matrix n n ℂ) (hW : W ∈ specialUnitaryGroup n ℂ) :
    ∃ X : Matrix n n ℂ, Xᴴ = -X ∧ X.trace = 0 ∧ NormedSpace.exp X = W := by
  rw [mem_specialUnitaryGroup_iff] at hW
  obtain ⟨X₀, hX₀s, hX₀e⟩ := exists_skew_exp_eq W hW.1
  set H : Matrix n n ℂ := (-Complex.I) • X₀
  have hH : H.IsHermitian := by
    show Hᴴ = H
    rw [← star_eq_conjTranspose, star_smul, hX₀s, star_neg, Complex.star_def, Complex.conj_I,
      neg_neg, smul_neg]
    exact (neg_smul _ _).symm
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ unitary (Matrix n n ℂ) := hH.eigenvectorUnitary.2
  set u := unitOfUnitary U hU
  have hu : (u : Matrix n n ℂ) = U := rfl
  have hu' : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star U := rfl
  set lam := hH.eigenvalues
  have hspec : H = U * diagonal (fun j => (lam j : ℂ)) * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hX₀ : X₀ = (u : Matrix n n ℂ) * diagonal (fun j => Complex.I * lam j) *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    have : X₀ = Complex.I • H := by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [this, hspec, hu, hu', ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    rfl
  have hexpdiag : ∀ v : n → ℂ, NormedSpace.exp (diagonal v) = diagonal fun j => Complex.exp (v j) := by
    intro v
    rw [Matrix.exp_diagonal]
    congr 1
    funext j
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hW' : W = (u : Matrix n n ℂ) * diagonal (fun j => Complex.exp (Complex.I * lam j)) *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    rw [← hX₀e, hX₀, Matrix.exp_units_conj, hexpdiag]
  -- `Σ λ_j ∈ 2π ℤ`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∑ j, Complex.I * (lam j : ℂ) = k * (2 * Real.pi * Complex.I) := by
    have hdet := hW.2
    rw [hW', det_units_conj, det_diagonal, ← Complex.exp_sum] at hdet
    exact Complex.exp_eq_one_iff.mp hdet
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · refine ⟨0, by simp, by simp, ?_⟩
    rw [NormedSpace.exp_zero]
    exact Subsingleton.elim _ _
  set θ : n → ℝ := fun j => lam j - if j = j₀ then 2 * Real.pi * k else 0
  have hθsum : ∑ j, Complex.I * (θ j : ℂ) = 0 := by
    simp only [θ, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, hk]
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
    simp only [ite_true]
    push_cast
    ring
  have hexpθ : ∀ j, Complex.exp (Complex.I * θ j) = Complex.exp (Complex.I * lam j) := by
    intro j
    simp only [θ]
    split_ifs
    · have : Complex.I * ((lam j - 2 * Real.pi * k : ℝ) : ℂ) =
          Complex.I * lam j + (-k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · simp
  refine ⟨(u : Matrix n n ℂ) * diagonal (fun j => Complex.I * θ j) *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ), ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, hu, hu', diagonal_conjTranspose,
      ← star_eq_conjTranspose, ← star_eq_conjTranspose, star_star]
    have hd : diagonal (star fun j => Complex.I * (θ j : ℂ)) =
        -diagonal (fun j => Complex.I * (θ j : ℂ)) := by
      rw [diagonal_neg]
      congr 1
      funext j
      simp [Complex.conj_ofReal]
    rw [hd]
    simp only [neg_mul, mul_neg, mul_assoc]
  · rw [trace_units_conj, trace_diagonal, hθsum]
  · rw [Matrix.exp_units_conj, hexpdiag, hW']
    simp only [hexpθ]

end CirclePlan.Poly
