import P.S45.PIntS0

/-!
# S45/PIntH — blocks I and S0 for an arbitrary substituted kernel vector (toward the T-form)

The proofs of `PInt.integral_frame`, `integral_frame_mul`, `integralOffS0_of`, `simplePoleS0_of` (the valuation argument)
use the polynomial kernel field `Y` only through `h = Y(T^Q, Gᵗp)`: its kernel equation after the substitution
(`KerA`), the Jacobian identity (`JacA`, a consequence of the kernel equation) and `ψb(λ_s(Y)) = Σ_a h_a ψb(λ_s(e_a))`
(`lamHat_eq`). Here they are restated for any vector `h` over `F = FTA` with `ω(T^Q, Gᵗp) h = 0` and
`h_a = Σ_u c_{a,u}(p) T^u`; the conclusion is about `lamL ED ψb s (ι ∘ h)`. The proofs are the old ones with
`substA (Y a)` replaced by `h a` (generated mechanically from the old files). This is what the section's field over
`ℂ(T,x)` gives after substitution (`PIntT.lean`).
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false
set_option linter.ambiguousOpen false
set_option linter.deprecated false

namespace Circle

namespace S45

namespace PInt

open Sep LaurentPolynomial

variable {m₁ m₂ m₃ : ℕ}

/-- the Jacobian identity `ω · d_p h = τ(h) · Gᵗ` for any substituted kernel vector `h` -/
theorem jacA_gen (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (δ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ → FTA m₁ m₂ m₃) (hδ : IsPDer δ)
    (hv : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃) (hK0 : (contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA T Q cl)).mulVec hv = 0) :
    contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA T Q cl) * (Matrix.of fun a c => δ c (hv a)) =
      contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) hv * (GA T Q cl).transpose := by
  classical
  ext v c
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have hk := congrFun hK0 v
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
  have hd := congrArg (δ c) hk
  rw [hδ.zero, hδ.sum] at hd
  simp only [hδ.mul] at hd
  rw [Finset.sum_add_distrib] at hd
  -- the derivative of `ω`
  have hW : ∀ w, δ c (contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA T Q cl) v w) =
      ∑ u, GA T Q cl c u * T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q) u v w := by
    intro w
    rw [contract, hδ.sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hδ.mul, hδ.tau, mul_zero, zero_add, hδ.xA, mul_comm]
  simp only [hW] at hd
  have h13 : ∀ u w, T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q) w v u = -T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q) u v w := by
    intro u w
    rw [Trio.tauZ, altExtend_swap12, altExtend_swap23, altExtend_swap12, neg_neg]
  have hA := eq_neg_of_add_eq_zero_left hd
  rw [hA]
  simp only [contract, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h13 u w]; ring


theorem integral_frame_gen (hD : PDerExists) (hE : EigenRoot)
    (T : Trio m₁ m₂ m₃) (ED : EigenData T) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (hv : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃)
    (hK0 : (contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA T Q cl)).mulVec hv = 0)
    (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (hψ : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f))
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
    (hw : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (φ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃) (hφ0 : ∀ a, φ a ≠ 0)
    (hφδ : ∀ δ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ → FTA m₁ m₂ m₃, IsPDer δ → ∀ c a, δ c (φ a) = 0)
    (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃)) (d : FTA m₁ m₂ m₃)
    (hGA : GA T Q cl * (Matrix.of fun a b => φ a * A a b) = d • (1 : Matrix _ _ (FTA m₁ m₂ m₃)))
    (hA : ∀ a b, w (ι (A a b)) ≤ 1) (hd1 : w (ι d) = 1)
    (hint : ∀ a, w (ι (φ a * hv a)) ≤ 1) (s : Fin ED.n) (hs : ED.d s ≠ 0) :
    w (lamL ED ψb s (fun a => ι (hv a))) ≤ 1 := by
  classical
  obtain ⟨δ, hδ⟩ := hD m₁ m₂ m₃
  let wF : Valuation (FTA m₁ m₂ m₃) Γ := w.comap ι
  have hwF : ∀ k : Fp m₁ m₂ m₃, wF (cF k) ≤ 1 := by
    intro k
    by_cases hk : k = 0
    · rw [hk, map_zero, map_zero]; exact zero_le_one
    · exact (hw k hk).le
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at hd1; exact zero_ne_one hd1
  haveI : CharZero Ω := charZero_of_injective_ringHom (RingHom.injective (ι.comp (cC : ℂ →+* FTA m₁ m₂ m₃)))
  letI : Algebra (Kzx m₁ m₂ m₃) Ω := (ψb.comp (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃))).toAlgebra
  have halg : ∀ y, algebraMap (Kzx m₁ m₂ m₃) Ω y = ψb (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) y) :=
    fun y => rfl
  set h : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ := fun a => hv a with hh
  set τ := T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q) with hτ
  set Φ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := Matrix.diagonal φ with hΦ
  set DP : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := Matrix.of fun a c => δ c (h a) with hDP
  set W : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := contract τ (xA T Q cl) with hW
  set Th : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := contract τ h with hTh
  have hJ' : W * DP = Th * (GA T Q cl).transpose := jacA_gen T Q cl δ hδ hv hK0
  have hΦA : (Matrix.of fun a b => φ a * A a b) = Φ * A := by
    ext a b; simp [Φ, Matrix.diagonal_mul]
  have hinv : (GA T Q cl).transpose * (d⁻¹ • (A.transpose * Φ)) = 1 := by
    have h1 : (d⁻¹ • (A.transpose * Φ)) * (GA T Q cl).transpose = 1 := by
      have := congrArg Matrix.transpose hGA
      rw [hΦA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one,
        hΦ, Matrix.diagonal_transpose, ← hΦ] at this
      rw [Matrix.smul_mul, this, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    exact mul_eq_one_comm.1 h1
  set M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := DP * (d⁻¹ • (A.transpose * Φ)) with hM
  have hWM : W * M = Th := by
    rw [hM, ← Matrix.mul_assoc, hJ', Matrix.mul_assoc, hinv, Matrix.mul_one]
  -- over `Ω`
  have hz : zF Ω T = ι ((TF : FTA m₁ m₂ m₃) ^ Q) := by
    have := hψ (X none)
    rw [substA, eval₂Hom_X'] at this
    rw [zF, halg]
    exact this
  have hx : ∀ a, xF Ω T a = ι (xA T Q cl a) := by
    intro a
    have := hψ (X (some a))
    rw [substA, eval₂Hom_X'] at this
    rw [xF, halg]
    exact this
  have hWA : contract (T.tauZ (zF Ω T)) (xF Ω T) = W.map ι := by
    ext v u
    rw [Matrix.map_apply]
    show ∑ x, xF Ω T x * T.tauZ (zF Ω T) x v u = ι (∑ x, xA T Q cl x * τ x v u)
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, hx, hz, hτ, tauZ_map]
  have hThA : contract (T.tauZ (zF Ω T)) (fun a => ι (h a)) = Th.map ι := by
    ext v u
    rw [Matrix.map_apply]
    show ∑ x, ι (h x) * T.tauZ (zF Ω T) x v u = ι (∑ x, h x * τ x v u)
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, hz, hτ, tauZ_map]
  have hker : (fun a => ι (h a)) ∈ kerF Ω T := by
    rw [kerF, LinearMap.mem_ker, Matrix.mulVecLin_apply, hWA]
    funext v
    have h0 := congrFun hK0 v
    have h1 := RingHom.map_mulVec ι W h v
    rw [show W.mulVec h v = 0 from h0, map_zero] at h1
    exact h1.symm
  have hroot := hE T ED Ω ψb (fun y => (halg y).symm ▸ rfl) _ hker
    (M.map ι) (by rw [hWA, hThA, ← Matrix.map_mul, hWM]) s hs
  set lam := lamL ED ψb s (fun a => ι (h a)) with hlam
  -- the conjugate integral matrix
  set N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := d⁻¹ • ((Φ * DP) * A.transpose) with hN
  have hconj : N * Φ = Φ * M := by
    simp only [hN, hM, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  have hΦdet : (Φ.map ι).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hΦ, Matrix.det_diagonal]
    exact (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun a _ => hφ0 a)
  have hdetN : (N.map ι - lam • (1 : Matrix _ _ Ω)).det = 0 := by
    have e : (N.map ι - lam • (1 : Matrix _ _ Ω)) * Φ.map ι =
        Φ.map ι * (M.map ι - lam • (1 : Matrix _ _ Ω)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.map_mul, ← Matrix.map_mul, hconj, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have e2 := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_mul, hroot, mul_zero] at e2
    exact (mul_eq_zero.1 e2).resolve_right hΦdet
  have hNint : ∀ a b, w ((N.map ι) a b) ≤ 1 := by
    intro a b
    have hentry : ∀ c, (Φ * DP) a c = δ c (φ a * h a) := by
      intro c
      rw [hΦ, Matrix.diagonal_mul, hDP, Matrix.of_apply, hδ.mul, hφδ δ hδ, mul_zero, add_zero]
    have hval : ∀ c, w (ι ((Φ * DP) a c)) ≤ 1 := fun c => by
      rw [hentry]; exact hδ.int Γ wF hwF c _ (hint a)
    have hdinv : w (ι d⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hd1, inv_one]
    have hNab : (N.map ι) a b = ι d⁻¹ * ∑ c, ι ((Φ * DP) a c) * ι (A b c) := by
      rw [Matrix.map_apply, hN, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.mul_apply, map_sum]
      simp only [map_mul, Matrix.transpose_apply]
    rw [hNab, map_mul, hdinv, one_mul]
    refine Valuation.map_sum_le w fun c _ => ?_
    rw [map_mul]
    exact mul_le_one' (hval c) (hA b c)
  refine eigen_val_le w (N.map ι) hNint ?_
  have e : Matrix.scalar (Idx m₁ m₂ m₃) lam - N.map ι = -(N.map ι - lam • (1 : Matrix _ _ Ω)) := by
    rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
  rw [e, Matrix.det_neg, hdetN, mul_zero]

theorem integral_frame_mul_gen (hD : PDerExists) (hE : EigenRoot)
    (T : Trio m₁ m₂ m₃) (ED : EigenData T) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (hv : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃)
    (hK0 : (contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA T Q cl)).mulVec hv = 0)
    (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (hψ : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f))
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
    (hw : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (φ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃) (hφ0 : ∀ a, φ a ≠ 0)
    (hφδ : ∀ δ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ → FTA m₁ m₂ m₃, IsPDer δ → ∀ c a, δ c (φ a) = 0)
    (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃)) (d : FTA m₁ m₂ m₃)
    (hGA : GA T Q cl * (Matrix.of fun a b => φ a * A a b) = d • (1 : Matrix _ _ (FTA m₁ m₂ m₃)))
    (hA : ∀ a b, w (ι (A a b)) ≤ 1) (hd0 : d ≠ 0)
    (hint : ∀ a, w (ι (φ a * hv a)) ≤ 1) (s : Fin ED.n) (hs : ED.d s ≠ 0) :
    w (ι d * lamL ED ψb s (fun a => ι (hv a))) ≤ 1 := by
  classical
  obtain ⟨δ, hδ⟩ := hD m₁ m₂ m₃
  let wF : Valuation (FTA m₁ m₂ m₃) Γ := w.comap ι
  have hwF : ∀ k : Fp m₁ m₂ m₃, wF (cF k) ≤ 1 := by
    intro k
    by_cases hk : k = 0
    · rw [hk, map_zero, map_zero]; exact zero_le_one
    · exact (hw k hk).le
  haveI : CharZero Ω := charZero_of_injective_ringHom (RingHom.injective (ι.comp (cC : ℂ →+* FTA m₁ m₂ m₃)))
  letI : Algebra (Kzx m₁ m₂ m₃) Ω := (ψb.comp (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃))).toAlgebra
  have halg : ∀ y, algebraMap (Kzx m₁ m₂ m₃) Ω y = ψb (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) y) :=
    fun y => rfl
  set h : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ := fun a => hv a with hh
  set τ := T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q) with hτ
  set Φ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := Matrix.diagonal φ with hΦ
  set DP : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := Matrix.of fun a c => δ c (h a) with hDP
  set W : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := contract τ (xA T Q cl) with hW
  set Th : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := contract τ h with hTh
  have hJ' : W * DP = Th * (GA T Q cl).transpose := jacA_gen T Q cl δ hδ hv hK0
  have hΦA : (Matrix.of fun a b => φ a * A a b) = Φ * A := by
    ext a b; simp [Φ, Matrix.diagonal_mul]
  have hinv : (GA T Q cl).transpose * (d⁻¹ • (A.transpose * Φ)) = 1 := by
    have h1 : (d⁻¹ • (A.transpose * Φ)) * (GA T Q cl).transpose = 1 := by
      have := congrArg Matrix.transpose hGA
      rw [hΦA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one,
        hΦ, Matrix.diagonal_transpose, ← hΦ] at this
      rw [Matrix.smul_mul, this, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    exact mul_eq_one_comm.1 h1
  set M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := DP * (d⁻¹ • (A.transpose * Φ)) with hM
  have hWM : W * M = Th := by
    rw [hM, ← Matrix.mul_assoc, hJ', Matrix.mul_assoc, hinv, Matrix.mul_one]
  -- over `Ω`
  have hz : zF Ω T = ι ((TF : FTA m₁ m₂ m₃) ^ Q) := by
    have := hψ (X none)
    rw [substA, eval₂Hom_X'] at this
    rw [zF, halg]
    exact this
  have hx : ∀ a, xF Ω T a = ι (xA T Q cl a) := by
    intro a
    have := hψ (X (some a))
    rw [substA, eval₂Hom_X'] at this
    rw [xF, halg]
    exact this
  have hWA : contract (T.tauZ (zF Ω T)) (xF Ω T) = W.map ι := by
    ext v u
    rw [Matrix.map_apply]
    show ∑ x, xF Ω T x * T.tauZ (zF Ω T) x v u = ι (∑ x, xA T Q cl x * τ x v u)
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, hx, hz, hτ, tauZ_map]
  have hThA : contract (T.tauZ (zF Ω T)) (fun a => ι (h a)) = Th.map ι := by
    ext v u
    rw [Matrix.map_apply]
    show ∑ x, ι (h x) * T.tauZ (zF Ω T) x v u = ι (∑ x, h x * τ x v u)
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, hz, hτ, tauZ_map]
  have hker : (fun a => ι (h a)) ∈ kerF Ω T := by
    rw [kerF, LinearMap.mem_ker, Matrix.mulVecLin_apply, hWA]
    funext v
    have h0 := congrFun hK0 v
    have h1 := RingHom.map_mulVec ι W h v
    rw [show W.mulVec h v = 0 from h0, map_zero] at h1
    exact h1.symm
  have hroot := hE T ED Ω ψb (fun y => (halg y).symm ▸ rfl) _ hker
    (M.map ι) (by rw [hWA, hThA, ← Matrix.map_mul, hWM]) s hs
  set lam := lamL ED ψb s (fun a => ι (h a)) with hlam
  -- the conjugate integral matrix
  set N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := d⁻¹ • ((Φ * DP) * A.transpose) with hN
  have hconj : N * Φ = Φ * M := by
    simp only [hN, hM, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  have hΦdet : (Φ.map ι).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hΦ, Matrix.det_diagonal]
    exact (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun a _ => hφ0 a)
  have hdetN : (N.map ι - lam • (1 : Matrix _ _ Ω)).det = 0 := by
    have e : (N.map ι - lam • (1 : Matrix _ _ Ω)) * Φ.map ι =
        Φ.map ι * (M.map ι - lam • (1 : Matrix _ _ Ω)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.map_mul, ← Matrix.map_mul, hconj, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have e2 := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_mul, hroot, mul_zero] at e2
    exact (mul_eq_zero.1 e2).resolve_right hΦdet
  set N' : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := (Φ * DP) * A.transpose with hN'
  have hNN : N'.map ι = ι d • N.map ι := by
    ext a b
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, hN, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd0, map_one, one_mul]
  have hdetN' : (N'.map ι - (ι d * lam) • (1 : Matrix _ _ Ω)).det = 0 := by
    have e : N'.map ι - (ι d * lam) • (1 : Matrix _ _ Ω) = ι d • (N.map ι - lam • (1 : Matrix _ _ Ω)) := by
      rw [hNN, smul_sub, smul_smul]
    rw [e, Matrix.det_smul, hdetN, mul_zero]
  have hNint : ∀ a b, w ((N'.map ι) a b) ≤ 1 := by
    intro a b
    have hentry : ∀ c, (Φ * DP) a c = δ c (φ a * h a) := by
      intro c
      rw [hΦ, Matrix.diagonal_mul, hDP, Matrix.of_apply, hδ.mul, hφδ δ hδ, mul_zero, add_zero]
    have hval : ∀ c, w (ι ((Φ * DP) a c)) ≤ 1 := fun c => by
      rw [hentry]; exact hδ.int Γ wF hwF c _ (hint a)
    have hNab : (N'.map ι) a b = ∑ c, ι ((Φ * DP) a c) * ι (A b c) := by
      rw [Matrix.map_apply, hN', Matrix.mul_apply, map_sum]
      simp only [map_mul, Matrix.transpose_apply]
    rw [hNab]
    refine Valuation.map_sum_le w fun c _ => ?_
    rw [map_mul]
    exact mul_le_one' (hval c) (hA b c)
  refine eigen_val_le w (N'.map ι) hNint ?_
  have e : Matrix.scalar (Idx m₁ m₂ m₃) (ι d * lam) - N'.map ι = -(N'.map ι - (ι d * lam) • (1 : Matrix _ _ Ω)) := by
    rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
  rw [e, Matrix.det_neg, hdetN', mul_zero]

/-- **block I, vector form** (`IntegralOffS0` with the substituted field `h` of the section in place of a
polynomial kernel field; the kernel equation is asked after the substitution) -/
def IntegralOffS0H : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (L dF : ℕ),
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∀ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
      (h : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k → BandVanish MM.T Q clA L c → (contract (MM.T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA MM.T Q clA)).mulVec h = 0 →
      (∀ a, h a = ∑ u ∈ MM.T.digitsOfArc Q clA a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * TF ^ u) →
    ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f)) →
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      (w (ι TF) ≠ 1 ∨ ∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) = 1) →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (lamL ED ψb s (fun a => ι (h a))) ≤ 1

/-- **block S0, vector form** -/
def SimplePoleS0H : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (L dF : ℕ),
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∀ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
      (h : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k → BandVanish MM.T Q clA L c → (contract (MM.T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA MM.T Q clA)).mulVec h = 0 →
      (∀ a, h a = ∑ u ∈ MM.T.digitsOfArc Q clA a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * TF ^ u) →
    ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f)) →
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1 →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (ι (TF - cC (zeta Q ^ n)) * lamL ED ψb s (fun a => ι (h a))) ≤ 1

/-- **block I**: integrality off `𝒮 ∪ {T = 1}` from the pieces -/
theorem integralOffS0H_of (hG : GridData) (hD : PDerExists) (hE : EigenRoot) :
    IntegralOffS0H := by
  classical
  intro m₁ m₂ m₃ MM S3 ED L dF
  obtain ⟨q₀, Q₀, hq₀, H⟩ := hG MM
  refine ⟨q₀, Q₀, hq₀, fun Q _ hQ hadm k c hv hc hband hK0 hsec Ω _ ι ψb hψ Γ _ w hw hcase s hs => ?_⟩
  obtain ⟨Bz, Ez, hdig, ⟨A0, d0, h0G, h0A, h0d, h0c⟩, ⟨Ai, di, hiG, hiA, hid, hic⟩, hn⟩ := H Q hQ hadm
  let wF : Valuation ((FTA m₁ m₂ m₃)) Γ := w.comap ι
  have hwF : ∀ x : Fp m₁ m₂ m₃, wF (cF x) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero]; exact zero_le_one
    · exact (hw x hx).le
  have hwv : ∀ f : (FTA m₁ m₂ m₃), w (ι f) = wF f := fun f => rfl
  have hT0 : (TF : (FTA m₁ m₂ m₃)) ≠ 0 := TF_ne_zero
  have hsecT : ∀ a, hv a =
      ∑ u ∈ MM.T.digitsOfArc Q clA a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * (TF : (FTA m₁ m₂ m₃)) ^ u :=
    fun a => hsec a
  have hδT : ∀ (n : Idx m₁ m₂ m₃ → ℤ) (δ : Idx m₁ m₂ m₃ → (FTA m₁ m₂ m₃) → (FTA m₁ m₂ m₃)), IsPDer δ →
      ∀ c' a, δ c' ((TF : (FTA m₁ m₂ m₃)) ^ (-n a)) = 0 := fun n δ hδ c' a => hδ.TFz c' _
  -- `φ_a h_a` for `φ_a = T^{-n_a}`
  have hshift : ∀ (n : Idx m₁ m₂ m₃ → ℤ) a, (TF : (FTA m₁ m₂ m₃)) ^ (-n a) * hv a =
      ∑ u ∈ MM.T.digitsOfArc Q clA a,
        cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * (TF : (FTA m₁ m₂ m₃)) ^ (u - n a) := by
    intro n a
    rw [hsecT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sub_eq_add_neg, zpow_add₀ hT0]; ring
  rcases lt_trichotomy (w (ι TF)) 1 with hlt | heq | hgt
  · -- the point `0`
    have hlt' : wF TF < 1 := hlt
    refine integral_frame_gen hD hE MM.T ED Q clA hv hK0 Ω ι ψb hψ Γ w hw
      (fun a => (TF : (FTA m₁ m₂ m₃)) ^ (-Bz a)) (fun a => zpow_ne_zero _ hT0) (hδT Bz)
      (A0.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) d0) ?_ ?_ ?_ ?_ s hs
    · have := frame_map MM.T Q clA _ d0 h0G
      rw [← this]
      congr 1
      ext a b
      simp only [Matrix.map_apply, Matrix.of_apply, map_mul, TF_zpow]
    · intro a b
      rw [hwv, Matrix.map_apply]
      exact val_alg_le wF hwF _ fun k hk => by
        rw [map_zpow₀]; exact zp_le hlt'.le (h0A a b k hk)
    · rw [hwv]
      refine val_alg_unit wF hwF d0 (Finsupp.mem_support_iff.2 h0c) fun k hk hk0 => ?_
      rw [map_zpow₀]
      exact zp_lt hlt' (lt_of_le_of_ne (h0d k hk) (Ne.symm hk0))
    · intro a
      rw [hwv, hshift Bz a]
      refine sum_dig_le wF hwF _ _ _ fun u hu => ?_
      rw [hdig a, Finset.mem_Icc] at hu
      rw [map_zpow₀]
      exact zp_le hlt'.le (by omega)
  · -- `w(T) = 1`
    have heq' : wF TF = 1 := heq
    have hTk : ∀ k : ℤ, wF ((TF : (FTA m₁ m₂ m₃)) ^ k) = 1 := fun k => by rw [map_zpow₀, heq', one_zpow]
    have hall : ∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) = 1 :=
      hcase.resolve_left (fun h => h heq)
    set N := ⌊MM.T.A.mass * Q⌋₊ with hN
    have hNQ : N ≤ Q := by
      refine Nat.floor_le_of_le ?_
      have h3 := MM.le_third
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
      nlinarith
    have hprim : IsPrimitiveRoot (zeta Q) Q := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
    have hcC : ∀ z : ℂ, z ≠ 0 → wF (cC z) = 1 := fun z hz =>
      val_cF wF hwF ((map_ne_zero (algebraMap ℂ (Fp m₁ m₂ m₃))).2 hz)
    have hζ0 : zeta Q ≠ 0 := hprim.ne_zero (NeZero.ne Q)
    have hlinle : ∀ n : ℕ, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) ≤ 1 := fun n => by
      refine le_trans (Valuation.map_sub wF _ _) (max_le heq'.le ?_)
      exact (hcC _ (pow_ne_zero _ hζ0)).le
    have hsub1 : ∀ a, wF (hv a) ≤ 1 := fun a => by
      rw [hsecT]
      exact sum_dig_le wF hwF _ _ _ fun u _ => (hTk u).le
    -- the unit part of the determinants
    have hdd : ∀ (n₀ : ℕ) (c' : Fp m₁ m₂ m₃) (k' : ℤ) (e : ℕ → ℕ), c' ≠ 0 →
        (∀ n ∈ (Finset.range N).erase n₀, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1) →
        wF ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.C c' * LaurentPolynomial.T k' *
          ∏ n ∈ (Finset.range N).erase n₀, linF m₁ m₂ m₃ Q n ^ e n)) = 1 := by
      intro n₀ c' k' e hc' hunit
      rw [map_mul, map_mul, map_mul, map_mul, ← cF_eq, val_cF wF hwF hc', ← TF_zpow, hTk, one_mul, one_mul,
        map_prod, map_prod]
      refine Finset.prod_eq_one fun n hn' => ?_
      rw [map_pow, map_pow, alg_linF, hunit n hn', one_pow]
    by_cases hex : ∃ n₀, n₀ < N ∧ wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n₀)) ≠ 1
    · -- a band point
      obtain ⟨n₀, hn₀, hne⟩ := hex
      have hlt0 : wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n₀)) < 1 := lt_of_le_of_ne (hlinle n₀) hne
      set lin : (FTA m₁ m₂ m₃) := TF - cC (zeta Q ^ n₀) with hlin
      have hlin0 : lin ≠ 0 := linA_ne_zero _
      have hband0 : N - L < n₀ := by
        by_contra hcon
        exact hne (hall n₀ (Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩))
      have hunit : ∀ n ∈ (Finset.range N).erase n₀, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1 := by
        intro n hn'
        obtain ⟨hnn, hnN⟩ := Finset.mem_erase.1 hn'
        rw [Finset.mem_range] at hnN
        have hzz : zeta Q ^ n₀ - zeta Q ^ n ≠ 0 := by
          intro h0
          exact hnn (hprim.pow_inj (by omega) (by omega) (sub_eq_zero.1 h0).symm)
        have e : (TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n) = cC (zeta Q ^ n₀ - zeta Q ^ n) + lin := by
          rw [hlin, map_sub]; ring
        rw [e, Valuation.map_add_eq_of_lt_left wF (by rw [hcC _ hzz]; exact hlt0), hcC _ hzz]
      obtain ⟨A, π, c', k', e, hGA, hc', hπ⟩ := hn n₀
      set dd : (LaurentPolynomial (Fp m₁ m₂ m₃)) := LaurentPolynomial.C c' * LaurentPolynomial.T k' *
        ∏ n ∈ (Finset.range N).erase n₀, linF m₁ m₂ m₃ Q n ^ e n with hddef
      have hπ0 : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π ≠ 0 := by
        rcases hπ with h1 | ⟨_, h1⟩
        · rw [h1, map_one]; exact one_ne_zero
        · rw [h1, alg_linF]; exact hlin0
      have hπle : wF (lin * ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)⁻¹) ≤ 1 := by
        rcases hπ with h1 | ⟨_, h1⟩
        · rw [h1, map_one, inv_one, mul_one]; exact hlt0.le
        · rw [h1, alg_linF, ← hlin, mul_inv_cancel₀ hlin0, map_one]
      have hbv : ∀ a, ∑ u ∈ MM.T.digitsOfArc Q clA a,
          cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * (cC (zeta Q ^ n₀) : (FTA m₁ m₂ m₃)) ^ u = 0 := by
        intro a
        have h0 := hband n₀ (Finset.mem_Ioc.2 ⟨hband0, hn₀.le⟩) a
        have h1 := congrArg (fun f => (cF (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) f) :
          (FTA m₁ m₂ m₃))) h0
        simp only [map_sum, map_mul, map_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        rw [zpow_natCast, ← map_zpow₀]
        show _ = cF (algebraMap ℂ (Fp m₁ m₂ m₃) _)
        rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃)]
        rfl
      refine integral_frame_gen hD hE MM.T ED Q clA hv hK0 Ω ι ψb hψ Γ w hw
        (fun _ => lin⁻¹) (fun _ => inv_ne_zero hlin0)
        (fun δ hδ c' _ => hδ.inv c' hlin0 (hδ.lin c' _))
        ((lin * ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)⁻¹) • A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd) ?_ ?_ ?_ ?_ s hs
      · have h1 := frame_map MM.T Q clA A _ hGA
        rw [map_mul] at h1
        have e2 : (Matrix.of fun a b => lin⁻¹ * ((lin * ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)⁻¹) • A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) a b) =
            ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)⁻¹ • A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp
        rw [e2, Matrix.mul_smul, h1, smul_smul, inv_mul_cancel_left₀ hπ0]
      · intro a b
        rw [hwv, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.map_apply]
        exact mul_le_one' hπle (val_alg_le wF hwF _ fun k' _ => (hTk k').le)
      · rw [hwv]; exact hdd n₀ c' k' e hc' hunit
      · intro a
        rw [hwv]
        have e3 : hv a = ∑ u ∈ MM.T.digitsOfArc Q clA a,
            cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) *
              ((TF : (FTA m₁ m₂ m₃)) ^ u - (cC (zeta Q ^ n₀) : (FTA m₁ m₂ m₃)) ^ u) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [hbv a, sub_zero, hsecT]
        rw [e3, Finset.mul_sum]
        refine Valuation.map_sum_le wF fun u _ => ?_
        rw [show lin⁻¹ * (cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) *
            ((TF : (FTA m₁ m₂ m₃)) ^ u - (cC (zeta Q ^ n₀) : (FTA m₁ m₂ m₃)) ^ u)) =
          cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) *
            (lin⁻¹ * ((TF : (FTA m₁ m₂ m₃)) ^ u - (cC (zeta Q ^ n₀) : (FTA m₁ m₂ m₃)) ^ u)) by ring, map_mul]
        refine mul_le_one' (hwF _) ?_
        rw [map_mul, map_inv₀]
        have hlv : wF lin ≠ 0 := (Valuation.ne_zero_iff wF).2 hlin0
        rw [inv_mul_le_iff₀ (zero_lt_iff.2 hlv), mul_one]
        exact val_zpow_sub wF heq' (hcC _ (pow_ne_zero _ hζ0)) u
    · -- all determinants are units
      have hunit : ∀ n ∈ (Finset.range N).erase N, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1 := by
        intro n hn'
        by_contra hcon
        exact hex ⟨n, Finset.mem_range.1 (Finset.mem_erase.1 hn').2, hcon⟩
      obtain ⟨A, π, c', k', e, hGA, hc', hπ⟩ := hn N
      have hπ1 : π = 1 := hπ.resolve_right (fun h => lt_irrefl _ h.1)
      rw [hπ1, one_mul] at hGA
      refine integral_frame_gen hD hE MM.T ED Q clA hv hK0 Ω ι ψb hψ Γ w hw
        (fun _ => 1) (fun _ => one_ne_zero) (fun δ hδ c' _ => hδ.one c')
        (A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.C c' * LaurentPolynomial.T k' *
          ∏ n ∈ (Finset.range N).erase N, linF m₁ m₂ m₃ Q n ^ e n)) ?_ ?_ ?_ ?_ s hs
      · have h1 := frame_map MM.T Q clA A _ hGA
        rw [← h1]
        congr 1
        ext a b
        simp only [Matrix.of_apply, one_mul]
      · intro a b
        rw [hwv, Matrix.map_apply]
        exact val_alg_le wF hwF _ fun k' _ => (hTk k').le
      · rw [hwv]; exact hdd N c' k' e hc' hunit
      · intro a
        rw [hwv, one_mul]
        exact hsub1 a
  · -- the point `∞`
    have hgt' : 1 < wF TF := hgt
    refine integral_frame_gen hD hE MM.T ED Q clA hv hK0 Ω ι ψb hψ Γ w hw
      (fun a => (TF : (FTA m₁ m₂ m₃)) ^ (-Ez a)) (fun a => zpow_ne_zero _ hT0) (hδT Ez)
      (Ai.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) di) ?_ ?_ ?_ ?_ s hs
    · have := frame_map MM.T Q clA _ di hiG
      rw [← this]
      congr 1
      ext a b
      simp only [Matrix.map_apply, Matrix.of_apply, map_mul, TF_zpow]
    · intro a b
      rw [hwv, Matrix.map_apply]
      exact val_alg_le wF hwF _ fun k hk => by
        rw [map_zpow₀]; exact zp_le' hgt'.le (hiA a b k hk)
    · rw [hwv]
      refine val_alg_unit wF hwF di (Finsupp.mem_support_iff.2 hic) fun k hk hk0 => ?_
      rw [map_zpow₀]
      exact zp_lt' hgt' (lt_of_le_of_ne (hid k hk) hk0)
    · intro a
      rw [hwv, hshift Ez a]
      refine sum_dig_le wF hwF _ _ _ fun u hu => ?_
      rw [hdig a, Finset.mem_Icc] at hu
      rw [map_zpow₀]
      exact zp_le' hgt'.le (by omega)

/-- **block S0 from its pieces** -/
theorem simplePoleS0H_of (hG : GridData) (hD : PDerExists) (hE : EigenRoot) :
    SimplePoleS0H := by
  classical
  intro m₁ m₂ m₃ MM S3 ED L dF
  obtain ⟨q₀, Q₀, hq₀, H⟩ := hG MM
  refine ⟨q₀, Q₀, hq₀, fun Q _ hQ hadm k c hv hc hband hK0 hsec Ω _ ι ψb hψ Γ _ w hw n₀ hn₀mem hlt s hs => ?_⟩
  obtain ⟨Bz, Ez, hdig, -, -, hn⟩ := H Q hQ hadm
  let wF : Valuation ((FTA m₁ m₂ m₃)) Γ := w.comap ι
  have hwF : ∀ x : Fp m₁ m₂ m₃, wF (cF x) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero]; exact zero_le_one
    · exact (hw x hx).le
  have hwv : ∀ f : (FTA m₁ m₂ m₃), w (ι f) = wF f := fun f => rfl
  have hT0 : (TF : (FTA m₁ m₂ m₃)) ≠ 0 := TF_ne_zero
  have hsecT : ∀ a, hv a =
      ∑ u ∈ MM.T.digitsOfArc Q clA a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * (TF : (FTA m₁ m₂ m₃)) ^ u :=
    fun a => hsec a
  have hlt0 : wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n₀)) < 1 := hlt
  have hprim0 : IsPrimitiveRoot (zeta Q) Q := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
  have hζ00 : zeta Q ≠ 0 := hprim0.ne_zero (NeZero.ne Q)
  have hcC0 : ∀ z : ℂ, z ≠ 0 → wF (cC z) = 1 := fun z hz =>
    val_cF wF hwF ((map_ne_zero (algebraMap ℂ (Fp m₁ m₂ m₃))).2 hz)
  have heq' : wF TF = 1 := by
    have e : (TF : (FTA m₁ m₂ m₃)) = cC (zeta Q ^ n₀) + (TF - cC (zeta Q ^ n₀)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left wF (by rw [hcC0 _ (pow_ne_zero _ hζ00)]; exact hlt0),
      hcC0 _ (pow_ne_zero _ hζ00)]
  have hTk : ∀ k : ℤ, wF ((TF : (FTA m₁ m₂ m₃)) ^ k) = 1 := fun k => by rw [map_zpow₀, heq', one_zpow]
  set N := ⌊MM.T.A.mass * Q⌋₊ with hN
  have hNQ : N ≤ Q := by
    refine Nat.floor_le_of_le ?_
    have h3 := MM.le_third
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    nlinarith
  have hprim : IsPrimitiveRoot (zeta Q) Q := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
  have hcC : ∀ z : ℂ, z ≠ 0 → wF (cC z) = 1 := fun z hz =>
    val_cF wF hwF ((map_ne_zero (algebraMap ℂ (Fp m₁ m₂ m₃))).2 hz)
  have hζ0 : zeta Q ≠ 0 := hprim.ne_zero (NeZero.ne Q)
  have hlinle : ∀ n : ℕ, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) ≤ 1 := fun n => by
    refine le_trans (Valuation.map_sub wF _ _) (max_le heq'.le ?_)
    exact (hcC _ (pow_ne_zero _ hζ0)).le
  have hsub1 : ∀ a, wF (hv a) ≤ 1 := fun a => by
    rw [hsecT]
    exact sum_dig_le wF hwF _ _ _ fun u _ => (hTk u).le
  -- the unit part of the determinants
  have hdd : ∀ (n₀ : ℕ) (c' : Fp m₁ m₂ m₃) (k' : ℤ) (e : ℕ → ℕ), c' ≠ 0 →
      (∀ n ∈ (Finset.range N).erase n₀, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1) →
      wF ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.C c' * LaurentPolynomial.T k' *
        ∏ n ∈ (Finset.range N).erase n₀, linF m₁ m₂ m₃ Q n ^ e n)) = 1 := by
    intro n₀ c' k' e hc' hunit
    rw [map_mul, map_mul, map_mul, map_mul, ← cF_eq, val_cF wF hwF hc', ← TF_zpow, hTk, one_mul, one_mul,
      map_prod, map_prod]
    refine Finset.prod_eq_one fun n hn' => ?_
    rw [map_pow, map_pow, alg_linF, hunit n hn', one_pow]
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hNltQ : N < Q := by
    have h3 := MM.le_third
    have h4 := MM.quarter_lt
    have h1 : (N : ℝ) ≤ MM.T.A.mass * Q := Nat.floor_le (by nlinarith)
    have : (N : ℝ) < Q := by nlinarith
    exact_mod_cast this
  have hn₀N : n₀ ≤ N := (Finset.mem_Icc.1 hn₀mem).2.trans (Nat.sub_le _ _)
  have hn₀Q : n₀ < Q := lt_of_le_of_lt hn₀N hNltQ
  set lin : (FTA m₁ m₂ m₃) := TF - cC (zeta Q ^ n₀) with hlin
  have hlin0 : lin ≠ 0 := linA_ne_zero _
  have hunit : ∀ n ∈ (Finset.range N).erase n₀, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1 := by
    intro n hn'
    obtain ⟨hnn, hnN⟩ := Finset.mem_erase.1 hn'
    rw [Finset.mem_range] at hnN
    have hzz : zeta Q ^ n₀ - zeta Q ^ n ≠ 0 := by
      intro h0
      exact hnn (hprim.pow_inj (by omega) (by omega) (sub_eq_zero.1 h0).symm)
    have e : (TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n) = cC (zeta Q ^ n₀ - zeta Q ^ n) + lin := by
      rw [hlin, map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left wF (by rw [hcC _ hzz]; exact hlt0), hcC _ hzz]
  obtain ⟨A, π, c', k', e, hGA, hc', hπ⟩ := hn n₀
  set dd : (LaurentPolynomial (Fp m₁ m₂ m₃)) := LaurentPolynomial.C c' * LaurentPolynomial.T k' *
    ∏ n ∈ (Finset.range N).erase n₀, linF m₁ m₂ m₃ Q n ^ e n with hddef
  have hπ0 : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π ≠ 0 := by
    rcases hπ with h1 | ⟨_, h1⟩
    · rw [h1, map_one]; exact one_ne_zero
    · rw [h1, alg_linF]; exact hlin0
  have hdd1 : wF ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd) = 1 := hdd n₀ c' k' e hc' hunit
  have hdd0 : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd ≠ 0 := fun h0 => by rw [h0, map_zero] at hdd1; exact zero_ne_one hdd1
  have hmain := integral_frame_mul_gen hD hE MM.T ED Q clA hv hK0 Ω ι ψb hψ Γ w hw
    (fun _ => 1) (fun _ => one_ne_zero) (fun δ hδ c' _ => hδ.one c')
    (A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (π * dd)) ?_ ?_ ?_ ?_ s hs
  · have h2 : w (ι ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)) * w (lamL ED ψb s (fun a => ι (hv a))) ≤ 1 := by
      have h3 := hmain
      rw [map_mul (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))), map_mul ι, map_mul w, map_mul w, hwv ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd), hdd1, mul_one] at h3
      exact h3
    rw [map_mul]
    rcases hπ with h1 | ⟨_, h1⟩
    · rw [h1, map_one, map_one, map_one, one_mul] at h2
      exact mul_le_one' hlt0.le h2
    · rw [h1, alg_linF] at h2
      exact h2
  · have h1 := frame_map MM.T Q clA A _ hGA
    rw [← h1]
    congr 1
    ext a b
    simp only [Matrix.of_apply, one_mul]
  · intro a b
    rw [hwv, Matrix.map_apply]
    exact val_alg_le wF hwF _ fun k _ => (hTk k).le
  · rw [map_mul]
    exact mul_ne_zero hπ0 hdd0
  · intro a
    rw [one_mul, hwv]
    exact hsub1 a


/-- **block I, vector form** -/
theorem integralOffS0H : IntegralOffS0H := integralOffS0H_of gridData pDerExists eigenRoot

/-- **block S0, vector form** -/
theorem simplePoleS0H : SimplePoleS0H := simplePoleS0H_of gridData pDerExists eigenRoot

end PInt

end S45

end Circle
