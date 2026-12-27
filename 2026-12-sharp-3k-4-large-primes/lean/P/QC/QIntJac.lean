import P.QC.QIntDefs

/-!
# QC/QIntJac — (I2b) `JacIdentity`: `ω · d_P h = τ(h) · Gᵗ`

Differentiate the kernel equation `Σ_w ω_{vw} h_w = 0` (`QC2.ker_substSpan`) with respect to `P_c`:
`∂_c ω_{vw} = Σ_u G_{cu} τ(u,v,w)` because `x_u = Σ_a P_a G_{au}` and `τ` has entries in `ℂ[T,T⁻¹]`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QInt

open QC2

variable {m₁ m₂ m₃ : ℕ}

section Der

variable {δ : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃ → FT m₁ m₂ m₃} (hδ : IsPDer δ)

include hδ

theorem IsPDer.zero (c : Idx m₁ m₂ m₃) : δ c 0 = 0 := by
  have := hδ.add c 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

/-- `δ c` as an additive map -/
def IsPDer.hom (c : Idx m₁ m₂ m₃) : FT m₁ m₂ m₃ →+ FT m₁ m₂ m₃ where
  toFun := δ c
  map_zero' := hδ.zero c
  map_add' := hδ.add c

theorem IsPDer.sum (c : Idx m₁ m₂ m₃) {ι : Type*} (s : Finset ι) (f : ι → FT m₁ m₂ m₃) :
    δ c (∑ i ∈ s, f i) = ∑ i ∈ s, δ c (f i) :=
  map_sum (hδ.hom c) f s

/-- `∂_c` kills the entries of `G` -/
theorem IsPDer.gLaurent (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c a' a : Idx m₁ m₂ m₃) :
    δ c (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (gLaurent QM.T Q a' a)) = 0 := by
  unfold Circle.gLaurent
  split_ifs
  · rw [map_sum, hδ.sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [map_mul, hδ.mul, hδ.T]
    have := hδ.const c (zeta Q ^ ((jIndex a' : ℤ) * u) / QM.T.Dprime Q (fun _ => true) (listOf a) u)
    rw [cF] at this
    rw [this, mul_zero, mul_zero, add_zero]
  · rw [map_zero, hδ.zero]

/-- `∂_c x_u = G_{cu}` -/
theorem IsPDer.gvec (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c u : Idx m₁ m₂ m₃) :
    δ c (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (gvec QM Q pvec u)) = GF QM Q c u := by
  classical
  rw [QC2.gvec, map_sum, hδ.sum]
  rw [Finset.sum_eq_single c]
  · rw [map_mul, hδ.mul, hδ.gLaurent, mul_zero, zero_add]
    have := hδ.var c c
    rw [cF] at this
    rw [this, ite_eq_left rfl, mul_one, GF, Matrix.of_apply]
  · intro a _ hac
    rw [map_mul, hδ.mul, hδ.gLaurent, mul_zero, zero_add]
    have := hδ.var c a
    rw [cF] at this
    rw [this, ite_eq_right hac, mul_zero]
  · intro h; exact absurd (Finset.mem_univ c) h

end Der

/-- the substituted `τ` -/
theorem alg_altExtendR (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (u v w : Idx m₁ m₂ m₃) :
    algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
        (altExtendR (fun i j k => (LaurentPolynomial.T ((Q : ℤ) * (-(QM.T.K i j k))) :
          LaurentPolynomial (Fp m₁ m₂ m₃))) u v w) =
      QM.T.tauZ (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
        (LaurentPolynomial.T (Q : ℤ))) u v w := by
  have h2 := map_altExtendR (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)).toAddMonoidHom
    (fun i j k => (LaurentPolynomial.T ((Q : ℤ) * (-(QM.T.K i j k))) : LaurentPolynomial (Fp m₁ m₂ m₃))) u v w
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at h2
  rw [h2, Trio.tauZ, ← altExtendR_eq]
  congr 1
  funext i j k
  rw [zpow_T]

/-- `∂_c` kills the substituted `τ` -/
theorem IsPDer.tau {δ : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃ → FT m₁ m₂ m₃} (hδ : IsPDer δ)
    (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c u v w : Idx m₁ m₂ m₃) :
    δ c (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
        (altExtendR (fun i j k => (LaurentPolynomial.T ((Q : ℤ) * (-(QM.T.K i j k))) :
          LaurentPolynomial (Fp m₁ m₂ m₃))) u v w)) = 0 := by
  have h2 := map_altExtendR ((hδ.hom c).comp
      (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)).toAddMonoidHom)
    (fun i j k => (LaurentPolynomial.T ((Q : ℤ) * (-(QM.T.K i j k))) : LaurentPolynomial (Fp m₁ m₂ m₃))) u v w
  have h3 := map_altExtendR (0 : FT m₁ m₂ m₃ →+ FT m₁ m₂ m₃) (fun _ _ _ => (0 : FT m₁ m₂ m₃)) u v w
  simp only [AddMonoidHom.zero_apply] at h3
  have e : (fun i j k => ((hδ.hom c).comp
      (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)).toAddMonoidHom)
      (LaurentPolynomial.T ((Q : ℤ) * (-(QM.T.K i j k))) : LaurentPolynomial (Fp m₁ m₂ m₃))) =
      fun _ _ _ => (0 : FT m₁ m₂ m₃) := by
    funext i j k
    exact hδ.T c _
  rw [e, ← h3] at h2
  exact h2

/-- **(I2b)** -/
theorem jacIdentity : JacIdentity := by
  intro m₁ m₂ m₃ QM Q _ hG δ hδ h hh
  classical
  ext v c
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have hk := ker_substSpan QM Q hG hh v
  have hd := congrArg (δ c) hk
  rw [hδ.zero, hδ.sum] at hd
  simp only [hδ.mul] at hd
  rw [Finset.sum_add_distrib] at hd
  -- the derivative of `ω`
  have hW : ∀ w, δ c (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (Wl QM Q v w)) =
      ∑ u, GF QM Q c u * QM.T.tauZ (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
        (LaurentPolynomial.T (Q : ℤ))) u v w := by
    intro w
    rw [Wl, map_sum, hδ.sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, hδ.mul, hδ.tau, mul_zero, zero_add, hδ.gvec, alg_altExtendR, mul_comm]
  simp only [hW] at hd
  have h13 : ∀ u w, QM.T.tauZ (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
      (LaurentPolynomial.T (Q : ℤ))) w v u = -QM.T.tauZ (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃))
      (FT m₁ m₂ m₃) (LaurentPolynomial.T (Q : ℤ))) u v w := by
    intro u w
    rw [Trio.tauZ, altExtend_swap12, altExtend_swap23, altExtend_swap12, neg_neg]
  have hA := eq_neg_of_add_eq_zero_left hd
  rw [hA]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h13 u w]; ring

end Circle.QInt

#print axioms Circle.QInt.jacIdentity
