import P.Commuting.Weights
import P.Pfaffian.Square

/-!
# B2.17, second half: the Pfaffian factorization (commuting.md l.67–83)

`F_J(h) = F_J(x) ∏_s λ_s(h)^{d_s}`, `dim E_s = 2 d_s`. Here `F_J(h)` is the Pfaffian of the Gram matrix of
`(u, v) ↦ ω(A_h u, v)` on `n = dim E` vectors `e` of `E` (the images of the coordinate vectors `J`); `e` is
not assumed to be a basis. Proof as in the text: `F_J(h)² = det A_h · F_J(x)²`, and the sign is fixed at `x` on
the line through `x` and `h`.
-/

open Module Module.End Matrix Polynomial

namespace CommutingOps

variable {K H E : Type*} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

/-- determinant of scalar plus nilpotent -/
theorem det_of_sub_nilpotent {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (B : End K U) (c : K) (hB : IsNilpotent (B - c • (1 : End K U))) :
    LinearMap.det B = c ^ finrank K U := by
  have hn : IsNilpotent (-(B - c • (1 : End K U))) := hB.neg
  have h1 := hn.charpoly_eq_X_pow_finrank
  let b := finBasis K U
  rw [← LinearMap.charpoly_toMatrix _ b] at h1
  have h2 := congrArg (Polynomial.eval c) h1
  rw [Matrix.eval_charpoly, eval_pow, eval_X] at h2
  rw [← h2, ← LinearMap.det_toMatrix b]
  congr 1
  rw [map_neg, map_sub, map_smul, LinearMap.toMatrix_one]
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem det_blockDiagonal'' {o : Type*} [Fintype o] [DecidableEq o] {κ : o → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (M : ∀ i, Matrix (κ i) (κ i) K) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by
  letI : LinearOrder o := LinearOrder.lift' (Fintype.equivFin o) (Fintype.equivFin o).injective
  have ht : (blockDiagonal' M).BlockTriangular Sigma.fst := fun a b hab =>
    blockDiagonal'_apply_ne _ _ _ (ne_of_gt hab)
  have h1 := ht.det_fintype
  refine (Eq.trans (by congr!) h1).trans (Finset.prod_congr rfl fun k _ => ?_)
  let e : {a : Σ i, κ i // a.1 = k} ≃ κ k := Equiv.sigmaSubtype k
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  congr 1
  ext i j
  exact blockDiagonal'_apply_eq M k i j

variable (A : H →ₗ[K] End K E) (hA : ∀ h k, Commute (A h) (A k))

include hA in
theorem det_eq_prod [IsAlgClosed K] [Fintype (JointWeight A)] (h : H) :
    LinearMap.det (A h) = ∏ χ : JointWeight A, χ.1 h ^ finrank K (jointSpace A χ.1) := by
  classical
  have hint := isInternal_jointSpace A hA
  let b := fun χ : JointWeight A => finBasis K (jointSpace A χ.1)
  rw [← LinearMap.det_toMatrix (hint.collectedBasis b),
    LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' hint hint b b
      (fun χ => mapsTo_jointSpace A hA χ.1 h), det_blockDiagonal'']
  refine Finset.prod_congr rfl fun χ _ => ?_
  rw [LinearMap.det_toMatrix]
  exact det_of_sub_nilpotent _ _ (isNilpotent_restrict A hA χ.1 h)

include hA in
theorem sum_finrank [IsAlgClosed K] [Fintype (JointWeight A)] :
    ∑ χ : JointWeight A, finrank K (jointSpace A χ.1) = finrank K E := by
  classical
  have hint := isInternal_jointSpace A hA
  rw [finrank_eq_card_basis (hint.collectedBasis fun χ : JointWeight A => finBasis K (jointSpace A χ.1))]
  simp

variable (ω : LinearMap.BilinForm K E) (hsa : ∀ h u v, ω (A h u) v = ω u (A h v))

omit [FiniteDimensional K E] in
theorem alt_swap {ω : LinearMap.BilinForm K E} (hω : ω.IsAlt) (u v : E) : ω v u = -ω u v := by
  have := hω (u + v)
  simp only [map_add, LinearMap.add_apply, hω u, hω v, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

omit [FiniteDimensional K E] in
include hsa in
theorem twisted_alt [CharZero K] (hω : ω.IsAlt) (h : H) (u : E) : (ω ∘ₗ A h) u u = 0 := by
  have h1 : ω (A h u) u = -ω (A h u) u := by
    conv_lhs => rw [hsa]
    exact alt_swap hω _ _
  exact self_eq_neg.1 h1

include hsa in
/-- `F(h)² = det A_h · F(x)²` for any `n = dim E` vectors -/
theorem pf_altGram_sq [CharZero K] (hω : ω.IsAlt) (h : H) (e : Fin (finrank K E) → E) :
    pf (altGram (ω ∘ₗ A h) e) ^ 2 = LinearMap.det (A h) * pf (altGram ω e) ^ 2 := by
  let b := finBasis K E
  have key : ∀ (B : E →ₗ[K] E →ₗ[K] K) (_ : ∀ u, B u u = 0), pf (altGram B e) = pf (altGram B b) * b.det e := by
    intro B hB
    have := congrArg (fun f => f e) ((pfForm hB (finrank K E)).eq_smul_basis_det b)
    simpa [pfForm_apply] using this
  have hG : altGram (ω ∘ₗ A h) b = (LinearMap.toMatrix b b (A h))ᵀ * altGram ω b := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [altGram, of_apply, LinearMap.comp_apply, transpose_apply, LinearMap.toMatrix_apply]
    conv_lhs => rw [← b.sum_repr (A h (b i)), map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]; rfl
  have haltω : (altGram ω b).IsAltMat := ⟨fun i => hω _, fun i j => alt_swap hω _ _⟩
  have haltA : (altGram (ω ∘ₗ A h) b).IsAltMat :=
    ⟨fun i => twisted_alt A ω hsa hω h _, fun i j => by
      show ω (A h (b j)) (b i) = -ω (A h (b i)) (b j)
      rw [hsa]; exact alt_swap hω _ _⟩
  rw [key _ (twisted_alt A ω hsa hω h), key ω hω, mul_pow, mul_pow, pf_sq haltA, pf_sq haltω, hG, det_mul,
    det_transpose, LinearMap.det_toMatrix]
  ring

include hA hsa in
/-- **B2.17**, identity (1): `F_J(h) = F_J(x) ∏ λ_s(h)^{d_s}` -/
theorem pf_factor [IsAlgClosed K] [CharZero K] [Fintype (JointWeight A)] (hω : ω.IsAlt)
    (hker : LinearMap.ker ω = ⊥) {x : H} (hx : A x = 1) (h : H) (e : Fin (finrank K E) → E) :
    pf (altGram (ω ∘ₗ A h) e) =
      pf (altGram (ω ∘ₗ A x) e) * ∏ χ : JointWeight A, χ.1 h ^ (finrank K (jointSpace A χ.1) / 2) := by
  have hGx : altGram (ω ∘ₗ A x) e = altGram ω e := by rw [hx]; rfl
  rw [hGx]
  let y : K → H := fun t => x + t • (h - x)
  let G : Matrix _ _ K[X] := of fun i j =>
    C (altGram ω e i j) + X * C (altGram (ω ∘ₗ A h) e i j - altGram ω e i j)
  let Q : K[X] := C (pf (altGram ω e)) *
    ∏ χ : JointWeight A, (1 + X * C (χ.1 h - 1)) ^ (finrank K (jointSpace A χ.1) / 2)
  have hy : ∀ t (χ : JointWeight A), χ.1 (y t) = 1 + t * (χ.1 h - 1) := by
    intro t χ
    have := JointWeight.toDual_apply A hA χ
    rw [← this, ← this h]
    simp only [y, map_add, map_smul, map_sub, this x, weight_eq_one A hx χ, smul_eq_mul]
  have hP : ∀ t, (pf G).eval t = pf (altGram (ω ∘ₗ A (y t)) e) := by
    intro t
    rw [← coe_evalRingHom, ← pf_map]
    congr 1; ext i j
    simp only [eval_sub, G, y, altGram, map_apply, of_apply, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X,
      LinearMap.comp_apply, map_add, map_smul, map_sub, hx, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul]
  have hQ : ∀ t, Q.eval t = pf (altGram ω e) *
      ∏ χ : JointWeight A, χ.1 (y t) ^ (finrank K (jointSpace A χ.1) / 2) := by
    intro t
    simp [Q, eval_prod, hy]
  have hsq : pf G ^ 2 = Q ^ 2 := by
    apply Polynomial.funext
    intro t
    rw [eval_pow, eval_pow, hP, hQ, pf_altGram_sq A ω hsa hω, det_eq_prod A hA, mul_pow, ← Finset.prod_pow,
      mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun χ _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (even_finrank_jointSpace A hA ω hsa hω hker χ.1).two_dvd]
  have hy0 : y 0 = x := by simp [y]
  have hy1 : y 1 = h := by simp [y]
  have hPQ : pf G = Q := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e1 | e1
    · exact e1
    · have h0 := congrArg (Polynomial.eval 0) e1
      rw [eval_neg, hP, hQ, hy0, hGx] at h0
      simp only [weight_eq_one A hx, one_pow, Finset.prod_const_one, mul_one] at h0
      have hz : Q = 0 := by simp [Q, self_eq_neg.1 h0]
      rw [e1, hz, neg_zero]
  have := congrArg (Polynomial.eval 1) hPQ
  rwa [hP, hQ, hy1] at this

end CommutingOps
