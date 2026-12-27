import P.Claim4.LeadBlock

/-!
# Lemma leadminor in the original basis

If `𝓛(δ) = E 𝓛'(δ) F` with constant `E, F` and `𝓛'` the adapted pencil of LeadBlock.lean (`rank Γ ≤ β`,
`q = r + β`), then every order-`q` minor of `𝓛` is `δ^{2β} u` with `u(0)` the corresponding minor of
`𝓛_* = E diag(A, Γ) F` (`lead_minor`). (Cauchy–Binet over an arbitrary middle index: `det_mul_mul_eq_sum'`.)
For `E = Gᵀ`, `F = G` with `G` the constant change of basis this is the statement of the paper (`𝓛_* = Gᵀ
diag(A₀ ⊗ I, Γ) G`); its rank is `q` when `rank Γ = β`.
-/

open Matrix Polynomial

noncomputable section

namespace Claim4

section CB

variable {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]

theorem det_mul_eq_sum_fun' {q : ℕ} (A : Matrix (Fin q) m R) (B : Matrix m (Fin q) R) :
    (A * B).det = ∑ f : Fin q → m, (∏ j, B (f j) j) * (A.submatrix id f).det := by
  rw [← det_transpose]
  have hrow : (A * B)ᵀ = Matrix.of fun j => ∑ k, B k j • (Aᵀ k) := by
    ext j i; simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [hrow]
  have e1 := (detRowAlternating (R := R) (n := Fin q)).toMultilinearMap.map_sum
    (fun (j : Fin q) (k : m) => B k j • Aᵀ k)
  change detRowAlternating (fun j => ∑ k, B k j • Aᵀ k) = _
  refine e1.trans (Finset.sum_congr rfl fun f _ => ?_)
  rw [(detRowAlternating (R := R) (n := Fin q)).toMultilinearMap.map_smul_univ
    (fun j => B (f j) j) (fun j => Aᵀ (f j)), smul_eq_mul]
  congr 1
  rw [← det_transpose]; rfl

theorem det_mul_mul_eq_sum' {q : ℕ} (P : Matrix (Fin q) m R) (N : Matrix m m R) (Q : Matrix m (Fin q) R) :
    (P * N * Q).det = ∑ f : Fin q → m, ∑ g : Fin q → m,
      (∏ j, P j (f j)) * (∏ j, Q (g j) j) * (N.submatrix f g).det := by
  rw [det_mul_eq_sum_fun']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h1 : (P * N).submatrix id g = P * N.submatrix id g := by ext i j; simp [Matrix.mul_apply]
  rw [h1, ← det_transpose, transpose_mul, det_mul_eq_sum_fun', Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h2 : ((N.submatrix id g)ᵀ.submatrix id f) = (N.submatrix f g)ᵀ := by ext i j; rfl
  rw [h2, det_transpose]
  simp only [transpose_apply]
  ring

theorem submatrix_mul_mul {ι : Type*} {q : ℕ} (P : Matrix ι m R) (N : Matrix m m R) (Q : Matrix m ι R)
    (I J : Fin q → ι) : (P * N * Q).submatrix I J = P.submatrix I id * N * Q.submatrix id J := by
  ext a b; simp [Matrix.mul_apply]

end CB

variable {K : Type*} [Field K] {r s q β : ℕ}
variable (A a : Matrix (Fin r) (Fin r) K) (b : Matrix (Fin r) (Fin s) K) (c : Matrix (Fin s) (Fin r) K)

/-- **Lemma leadminor** (original basis) -/
theorem lead_minor {ι : Type*} (E : Matrix ι (Fin r ⊕ Fin s) K) (F : Matrix (Fin r ⊕ Fin s) ι K)
    (hA : IsUnit A.det) (hq : q = r + β) (hΓ : (gam A b c).rank ≤ β) (I J : Fin q → ι) :
    ∃ u : K[X], ((E.map C * pencil A a b c * F.map C).submatrix I J).det = X ^ (2 * β) * u ∧
      u.eval 0 = ((E * dstar A b c * F).submatrix I J).det := by
  classical
  choose u hu hu0 using fun f g : Fin q → Fin r ⊕ Fin s => lead_block (β := β) A a b c hA hq hΓ f g
  refine ⟨∑ f, ∑ g, (∏ j, C (E (I j) (f j))) * (∏ j, C (F (g j) (J j))) * u f g, ?_, ?_⟩
  · rw [submatrix_mul_mul, det_mul_mul_eq_sum', Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hu f g]
    simp only [Matrix.submatrix_apply, Matrix.map_apply, id]
    ring
  · rw [submatrix_mul_mul, det_mul_mul_eq_sum', eval_finsetSum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [eval_mul, eval_mul, eval_prod, eval_prod, hu0 f g]
    simp [Matrix.submatrix_apply]

end Claim4
