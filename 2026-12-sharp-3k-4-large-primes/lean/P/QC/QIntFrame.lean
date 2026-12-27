import P.QC.QIntJac
import P.QC.QIntEigen

/-!
# QC/QIntFrame — the frame lemma of `lem:w3-integral`

If `G · (diag(T^{-n}) A) = d · 1` with `A` integral and `d` a unit at the place `v`, and the section `h` of the
substituted `H` has `T^{-n_a} h_a` integral, then every eigenvalue `λ_s(h)` is `v`-integral: it is an eigenvalue of
`d_x h = d_P h · G^{-t}` (`jacIdentity`, `eigenRoot`), which is conjugate to the integral matrix
`d_P(T^{-n} h) · Aᵗ / d` (`IsPDer.int`); conclude by `QC2.eigen_val_le`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QInt

open QC2

/-- `T^k` in `F` -/
def tF {m₁ m₂ m₃ : ℕ} (k : ℤ) : FT m₁ m₂ m₃ :=
  algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T k)

theorem tF_mul {m₁ m₂ m₃ : ℕ} (a b : ℤ) : (tF a : FT m₁ m₂ m₃) * tF b = tF (a + b) := by
  rw [tF, tF, tF, ← map_mul, ← LaurentPolynomial.T_add]

theorem tF_zero {m₁ m₂ m₃ : ℕ} : (tF 0 : FT m₁ m₂ m₃) = 1 := by
  rw [tF, LaurentPolynomial.T_zero, map_one]

theorem tF_ne_zero {m₁ m₂ m₃ : ℕ} (a : ℤ) : (tF a : FT m₁ m₂ m₃) ≠ 0 := by
  intro h
  have := tF_mul (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) a (-a)
  rw [h, zero_mul, add_neg_cancel, tF_zero] at this
  exact zero_ne_one this

/-- **the frame lemma** -/
theorem integral_frame (hD : PDerExists) {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (ψb : Kbar m₁ m₂ m₃ →+* AlgebraicClosure (FT m₁ m₂ m₃))
    (hψb : ∀ y : Kzx m₁ m₂ m₃, ψb (algebraMap _ (Kbar m₁ m₂ m₃) y) =
      algebraMap (FT m₁ m₂ m₃) _ (psiK QM Q hG y))
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ)
    (hv : ∀ c : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF c)) ≤ 1)
    (n : Idx m₁ m₂ m₃ → ℤ) (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FT m₁ m₂ m₃)) (d : FT m₁ m₂ m₃)
    (hGA : GF QM Q * (Matrix.of fun a b => tF (-n a) * A a b) = d • (1 : Matrix _ _ (FT m₁ m₂ m₃)))
    (hA : ∀ a b, v (algebraMap (FT m₁ m₂ m₃) _ (A a b)) ≤ 1)
    (hd1 : v (algebraMap (FT m₁ m₂ m₃) _ d) = 1)
    (h : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) (hh : h ∈ substSpan (psiK QM Q hG) (Hgen QM.T))
    (hint : ∀ a, v (algebraMap (FT m₁ m₂ m₃) _ (tF (-n a) * h a)) ≤ 1) (s : Fin ED.n) :
    v (lamL ED ψb s (fun a => algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) (h a))) ≤ 1 := by
  classical
  obtain ⟨δ, hδ⟩ := hD m₁ m₂ m₃
  set alg := algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) with halgdef
  let w : Valuation (FT m₁ m₂ m₃) Γ := v.comap alg
  have hw : ∀ k, w (cF k) ≤ 1 := hv
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at hd1; exact zero_ne_one hd1
  haveI : CharZero (AlgebraicClosure (FT m₁ m₂ m₃)) :=
    charZero_of_injective_ringHom (RingHom.injective ((alg.comp
      (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃))).comp
        ((LaurentPolynomial.C : Fp m₁ m₂ m₃ →+* _).comp (algebraMap ℂ (Fp m₁ m₂ m₃)))))
  letI : Algebra (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) := (alg.comp (psiK QM Q hG)).toAlgebra
  have halg : ∀ y, algebraMap (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) y = alg (psiK QM Q hG y) :=
    fun y => rfl
  set Φ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FT m₁ m₂ m₃) := Matrix.diagonal fun a => tF (-n a) with hΦ
  set DP : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FT m₁ m₂ m₃) := Matrix.of fun a c => δ c (h a) with hDP
  set W : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FT m₁ m₂ m₃) :=
    Matrix.of fun v w => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (Wl QM Q v w) with hW
  set Th : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FT m₁ m₂ m₃) :=
    Matrix.of fun u v => ∑ w, h w * QM.T.tauZ
      (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T (Q : ℤ))) w u v with hTh
  have hJ : W * DP = Th * (GF QM Q).transpose := jacIdentity QM Q hG δ hδ h hh
  have hΦA : (Matrix.of fun a b => tF (-n a) * A a b) = Φ * A := by
    ext a b; simp [Φ, Matrix.diagonal_mul]
  have hinv : (GF QM Q).transpose * (d⁻¹ • (A.transpose * Φ)) = 1 := by
    have h1 : (d⁻¹ • (A.transpose * Φ)) * (GF QM Q).transpose = 1 := by
      have := congrArg Matrix.transpose hGA
      rw [hΦA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one,
        hΦ, Matrix.diagonal_transpose, ← hΦ] at this
      rw [Matrix.smul_mul, this, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    exact mul_eq_one_comm.1 h1
  set M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FT m₁ m₂ m₃) := DP * (d⁻¹ • (A.transpose * Φ)) with hM
  have hWM : W * M = Th := by
    rw [hM, ← Matrix.mul_assoc, hJ, Matrix.mul_assoc, hinv, Matrix.mul_one]
  -- over the algebraic closure
  have hker : (fun a => alg (h a)) ∈ kerF (AlgebraicClosure (FT m₁ m₂ m₃)) QM.T := by
    rw [kerF, LinearMap.mem_ker, Matrix.mulVecLin_apply, S45.omega_eq_map]
    funext v
    have := congrArg alg (ker_substSpan QM Q hG hh v)
    simpa [Matrix.mulVec, dotProduct, map_sum, halg, psiK_omega] using this
  have hWA : contract (QM.T.tauZ (zF (AlgebraicClosure (FT m₁ m₂ m₃)) QM.T))
      (xF (AlgebraicClosure (FT m₁ m₂ m₃)) QM.T) = W.map alg := by
    rw [S45.omega_eq_map]
    ext v w
    simp [halg, psiK_omega, W]
  have hz : zF (AlgebraicClosure (FT m₁ m₂ m₃)) QM.T = alg (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃))
      (FT m₁ m₂ m₃) (LaurentPolynomial.T (Q : ℤ))) := by
    rw [zF, halg, psiK_genPt, sigmaH_none]
  have hThA : contract (QM.T.tauZ (zF (AlgebraicClosure (FT m₁ m₂ m₃)) QM.T)) (fun a => alg (h a)) =
      Th.map alg := by
    ext u v
    simp only [contract, Th, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, tauZ_map, hz]
  have hroot := eigenRoot QM.T ED (AlgebraicClosure (FT m₁ m₂ m₃)) ψb (fun y => by rw [hψb, halg]) _ hker
    (M.map alg) (by rw [hWA, hThA, ← Matrix.map_mul, hWM]) s (by have := hd s; omega)
  set lam := lamL ED ψb s (fun a => alg (h a)) with hlam
  -- the conjugate integral matrix
  set N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FT m₁ m₂ m₃) := d⁻¹ • ((Φ * DP) * A.transpose) with hN
  have hconj : N * Φ = Φ * M := by
    simp only [hN, hM, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  have hΦdet : (Φ.map alg).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hΦ, Matrix.det_diagonal]
    exact (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun a _ => tF_ne_zero _)
  have hdetN : (N.map alg - lam • (1 : Matrix _ _ (AlgebraicClosure (FT m₁ m₂ m₃)))).det = 0 := by
    have e : (N.map alg - lam • (1 : Matrix _ _ (AlgebraicClosure (FT m₁ m₂ m₃)))) * Φ.map alg =
        Φ.map alg * (M.map alg - lam • (1 : Matrix _ _ (AlgebraicClosure (FT m₁ m₂ m₃)))) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.map_mul, ← Matrix.map_mul, hconj, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have e2 := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_mul, hroot, mul_zero] at e2
    exact (mul_eq_zero.1 e2).resolve_right hΦdet
  have hNint : ∀ a b, v ((N.map alg) a b) ≤ 1 := by
    intro a b
    have hentry : ∀ c, (Φ * DP) a c = δ c (tF (-n a) * h a) := by
      intro c
      rw [hΦ, Matrix.diagonal_mul, hDP, Matrix.of_apply, hδ.mul, tF, hδ.T, mul_zero, add_zero]
    have hval : ∀ c, v (alg ((Φ * DP) a c)) ≤ 1 := fun c => by
      rw [hentry]; exact hδ.int Γ w hw c _ (hint a)
    have hdinv : v (alg d⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hd1, inv_one]
    have hNab : (N.map alg) a b = alg d⁻¹ * ∑ c, alg ((Φ * DP) a c) * alg (A b c) := by
      rw [Matrix.map_apply, hN, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.mul_apply, map_sum]
      simp only [map_mul, Matrix.transpose_apply]
    rw [hNab, map_mul, hdinv, one_mul]
    refine Valuation.map_sum_le v fun c _ => ?_
    rw [map_mul]
    exact mul_le_one' (hval c) (hA b c)
  refine eigen_val_le v (N.map alg) hNint ?_
  have e : Matrix.scalar (Idx m₁ m₂ m₃) lam - N.map alg =
      -(N.map alg - lam • (1 : Matrix _ _ (AlgebraicClosure (FT m₁ m₂ m₃)))) := by
    rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
  rw [e, Matrix.det_neg, hdetN, mul_zero]

end Circle.QInt

#print axioms Circle.QInt.integral_frame
