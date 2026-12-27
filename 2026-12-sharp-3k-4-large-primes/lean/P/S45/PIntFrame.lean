import P.S45.PIntDefs
import P.S45.GenericOps
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# S45/PIntFrame — the frame lemma of block I (port of `QInt.integral_frame`, `QC/QIntFrame.lean`)

If `G · (diag(φ) A) = d · 1` with `A` integral, `d` a unit and `φ_a h_a` integral for `h = Y(T^Q, Gᵗp)`, `Y` a
polynomial kernel field, where the `φ_a ≠ 0` are constants of the derivations `∂_{p_c}`, then every `λ_s(Y)` with
`d_s ≠ 0` is integral: `J = d_p h · G^{-t}` satisfies `ω J = τ(h)` (`JacA`), so `det(J − λ_s(h)) = 0`
(`EigenRoot`), and `diag(φ) J diag(φ)⁻¹ = d_p(φ h) · Aᵗ / d` is integral (`IsPDer.int`).

The source's frames are `φ_a = T^{-n_a}` (at `0`, `∞`) and, new for Theorem A, `φ_a = (T − ζ^n)⁻¹` at a band
point (`w2-a6.tex` l.868–872: simple poles at the band, removed by the vanishing of the section).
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

open Sep

variable {m₁ m₂ m₃ : ℕ}

/-- `τ` commutes with field maps -/
theorem tauZ_map {F F' : Type*} [Field F] [Field F'] (ρ : F →+* F') (T : Trio m₁ m₂ m₃) (z : F)
    (a b c : Idx m₁ m₂ m₃) : ρ (T.tauZ z a b c) = T.tauZ (ρ z) a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [Trio.tauZ, altExtend, map_zpow₀]

/-- eigenvalues of a `v`-integral matrix are `v`-integral -/
theorem eigen_val_le {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, v (M i j) ≤ 1) {μ : K}
    (hμ : (Matrix.scalar n μ - M).det = 0) : v μ ≤ 1 := by
  set A := v.valuationSubring
  let M' : Matrix n n A := Matrix.of fun i j => ⟨M i j, (Valuation.mem_valuationSubring_iff v _).2 (hM i j)⟩
  have hMM : M = M'.map (algebraMap A K) := by ext i j; rfl
  have hint : IsIntegral A μ := by
    refine ⟨M'.charpoly, M'.charpoly_monic, ?_⟩
    rw [← Polynomial.eval_map, ← Matrix.charpoly_map, ← hMM, Matrix.eval_charpoly]
    exact hμ
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := K)).1 hint
  rw [← hy]
  exact (Valuation.mem_valuationSubring_iff v _).1 y.2

/-- `λ_s(Y)` is `lamL` of the substituted field -/
theorem lamHat_eq {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) {L : Type} [Field L] (κ : Kbar m₁ m₂ m₃ →+* L) :
    κ (lamHat ED s Y) = lamL ED κ s (fun a => κ (polyBar (Y a))) := by
  classical
  have e : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) =
      ∑ a, polyBar (Y a) • (fun b => if a = b then (1 : Kbar m₁ m₂ m₃) else 0) := by
    funext b
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rfl
  rw [lamHat, e, map_sum, map_sum, lamL]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]

/-- **the frame lemma** -/
theorem integral_frame (hD : PDerExists) (hE : EigenRoot) (hK : KerA) (hJ : JacA)
    (T : Trio m₁ m₂ m₃) (ED : EigenData T) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : PolyKernelField T Y)
    (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (hψ : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f))
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
    (hw : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (φ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃) (hφ0 : ∀ a, φ a ≠ 0)
    (hφδ : ∀ δ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ → FTA m₁ m₂ m₃, IsPDer δ → ∀ c a, δ c (φ a) = 0)
    (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃)) (d : FTA m₁ m₂ m₃)
    (hGA : GA T Q cl * (Matrix.of fun a b => φ a * A a b) = d • (1 : Matrix _ _ (FTA m₁ m₂ m₃)))
    (hA : ∀ a b, w (ι (A a b)) ≤ 1) (hd1 : w (ι d) = 1)
    (hint : ∀ a, w (ι (φ a * substA T Q cl (Y a))) ≤ 1) (s : Fin ED.n) (hs : ED.d s ≠ 0) :
    w (ψb (lamHat ED s Y)) ≤ 1 := by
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
  set h : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ := fun a => substA T Q cl (Y a) with hh
  set τ := T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q) with hτ
  set Φ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := Matrix.diagonal φ with hΦ
  set DP : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := Matrix.of fun a c => δ c (h a) with hDP
  set W : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := contract τ (xA T Q cl) with hW
  set Th : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) := contract τ h with hTh
  have hJ' : W * DP = Th * (GA T Q cl).transpose := hJ T Q cl δ hδ Y hY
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
    have h0 := congrFun (hK T Q cl Y hY) v
    have h1 := RingHom.map_mulVec ι W h v
    rw [show W.mulVec h v = 0 from h0, map_zero] at h1
    exact h1.symm
  have hroot := hE T ED Ω ψb (fun y => (halg y).symm ▸ rfl) _ hker
    (M.map ι) (by rw [hWA, hThA, ← Matrix.map_mul, hWM]) s hs
  have hlamEq : ψb (lamHat ED s Y) = lamL ED ψb s (fun a => ι (h a)) := by
    rw [lamHat_eq]
    congr 1
    funext a
    exact hψ (Y a)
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
  rw [hlamEq]
  refine eigen_val_le w (N.map ι) hNint ?_
  have e : Matrix.scalar (Idx m₁ m₂ m₃) lam - N.map ι = -(N.map ι - lam • (1 : Matrix _ _ Ω)) := by
    rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
  rw [e, Matrix.det_neg, hdetN, mul_zero]

end PInt

end S45

end Circle
