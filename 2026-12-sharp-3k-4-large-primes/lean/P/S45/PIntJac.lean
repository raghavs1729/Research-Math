-- DRAFT: never compiled (argument stopped on the owner's rule). Nothing here is claimed proved.
import P.S45.PIntDer
import P.Linalg.Specialize
import P.Linalg.TensorFacts

/-!
# S45/PIntJac — `KerA` and `JacA`: `ω(x) h = 0` and `ω · d_p h = τ(h) · Gᵗ` after the substitution

`KerA`: the kernel equation over `ℂ(z,x)` is made polynomial by the factor `z^N` (`Trio.Mpoly`), holds in
`ℂ[z,x]`, and is mapped by the substitution `z ↦ T^Q`, `x ↦ G(T)ᵗ p`; the factor `(T^Q)^N` is cancelled.
`JacA`: differentiate the kernel equation with respect to `p_c`: `∂_c ω_{vw} = Σ_u G_{cu} τ(u,v,w)` because
`x_u = Σ_a p_a G_{au}` and `τ` has entries in `ℂ[T,T⁻¹]`.
-/

open MvPolynomial Circle

noncomputable section

namespace Circle.S45.PInt

open Sep

variable {m₁ m₂ m₃ : ℕ}

/-- the polynomial generic contraction under a ring homomorphism to a field, `z ↦ f z ≠ 0` -/
theorem Mpoly_map_hom (T : Trio m₁ m₂ m₃) {F : Type*} [Field F]
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* F) (hz : f (X none) ≠ 0) :
    T.Mpoly.map f =
      (f (X none) ^ T.Nbig.toNat) • contract (T.tauZ (f (X none))) (fun v => f (X (some v))) := by
  set z : F := f (X none)
  have hpow : ∀ i j k, z ^ T.expo i j k = z ^ T.Nbig.toNat * z ^ (-(T.K i j k)) := by
    intro i j k
    rw [← zpow_natCast, T.expo_cast, ← zpow_natCast, Int.toNat_of_nonneg T.Nbig_nonneg,
      sub_eq_add_neg, zpow_add₀ hz]
  ext v w
  simp only [Matrix.map_apply, Trio.Mpoly, Matrix.of_apply, map_sum, map_mul, Matrix.smul_apply,
    contract, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := map_altExtendR f.toAddMonoidHom
    (fun i j k => (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ^ T.expo i j k) u v w
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_pow] at h1
  rw [h1]
  change f (X (some u)) * altExtendR (fun i j k => z ^ T.expo i j k) u v w = _
  simp only [hpow, altExtendR_mul, altExtendR_eq, Trio.tauZ]
  ring

theorem TF_ne_zero : (TF : FTA m₁ m₂ m₃) ≠ 0 :=
  TF_ne (kk := Fp m₁ m₂ m₃) (F := FTA m₁ m₂ m₃)

theorem substA_none (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) :
    substA T Q cl (X none) = (TF : FTA m₁ m₂ m₃) ^ Q := by
  simp [substA]

theorem substA_some (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (a : Idx m₁ m₂ m₃) :
    substA T Q cl (X (some a)) = xA T Q cl a := by
  simp [substA]

/-- a polynomial kernel field stays in the kernel after the substitution -/
theorem kerA : KerA := by
  intro m₁ m₂ m₃ T Q _ cl Y hY
  classical
  -- the polynomial kernel equation
  have hpoly : T.Mpoly.mulVec Y = 0 := by
    funext v
    apply IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
    have h1 := RingHom.map_mulVec (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))
      T.Mpoly Y v
    rw [h1, Trio.Mpoly_map, Matrix.smul_mulVec]
    have h2 : (omegaGen T).mulVec (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = 0 := hY
    rw [show contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃))
        (fun v => genPt (some v)) = omegaGen T from rfl]
    rw [show ((algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) ∘ Y) =
      fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a) from rfl, h2]
    simp
  have hz : substA T Q cl (X none) ≠ 0 := by
    rw [substA_none]; exact pow_ne_zero _ TF_ne_zero
  funext v
  have h1 := RingHom.map_mulVec (substA T Q cl) T.Mpoly Y v
  rw [hpoly, Pi.zero_apply, map_zero, Mpoly_map_hom T _ hz, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hz)
  rw [substA_none] at h2
  rw [Pi.zero_apply, ← h2]
  congr 2
  funext a
  exact (substA_some T Q cl a).symm

section Der

variable {δ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ → FTA m₁ m₂ m₃} (hδ : IsPDer δ)

include hδ

theorem IsPDer.zero (c : Idx m₁ m₂ m₃) : δ c 0 = 0 := by
  have := hδ.add c 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

/-- `δ c` as an additive map -/
def IsPDer.hom (c : Idx m₁ m₂ m₃) : FTA m₁ m₂ m₃ →+ FTA m₁ m₂ m₃ where
  toFun := δ c
  map_zero' := hδ.zero c
  map_add' := hδ.add c

theorem IsPDer.sum (c : Idx m₁ m₂ m₃) {ι : Type*} (s : Finset ι) (f : ι → FTA m₁ m₂ m₃) :
    δ c (∑ i ∈ s, f i) = ∑ i ∈ s, δ c (f i) :=
  map_sum (hδ.hom c) f s

/-- `∂_c` kills the entries of `G` -/
theorem IsPDer.GA (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (c a' a : Idx m₁ m₂ m₃) :
    δ c (GA T Q cl a' a) = 0 := by
  rw [Sep.GA, Matrix.of_apply]
  unfold gridL
  split_ifs
  · rw [map_sum, hδ.sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [map_mul, hδ.mul, hδ.T]
    have hc : δ c (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)
        (LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃)
          (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q cl (listOf a) u)))) = 0 :=
      hδ.const c _
    rw [hc, mul_zero, mul_zero, add_zero]
  · rw [map_zero, hδ.zero]

/-- `∂_c x_u = G_{cu}` -/
theorem IsPDer.xA (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (c u : Idx m₁ m₂ m₃) :
    δ c (xA T Q cl u) = Sep.GA T Q cl c u := by
  classical
  rw [Sep.xA, hδ.sum]
  rw [Finset.sum_eq_single c]
  · rw [hδ.mul, hδ.GA, mul_zero, zero_add, hδ.var, if_pos rfl, mul_one]
  · intro a _ hac
    rw [hδ.mul, hδ.GA, mul_zero, zero_add, hδ.var, if_neg hac, mul_zero]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- `∂_c` kills the substituted `τ` -/
theorem IsPDer.tau (T : Trio m₁ m₂ m₃) (Q : ℕ) (c u v w : Idx m₁ m₂ m₃) :
    δ c (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q) u v w) = 0 := by
  rw [Trio.tauZ, ← altExtendR_eq]
  have h2 := map_altExtendR (hδ.hom c)
    (fun i j k => ((TF : FTA m₁ m₂ m₃) ^ Q) ^ (-(T.K i j k))) u v w
  have h3 := map_altExtendR (0 : FTA m₁ m₂ m₃ →+ FTA m₁ m₂ m₃) (fun _ _ _ => (0 : FTA m₁ m₂ m₃)) u v w
  simp only [AddMonoidHom.zero_apply] at h3
  have e : (fun i j k => (hδ.hom c) (((TF : FTA m₁ m₂ m₃) ^ Q) ^ (-(T.K i j k)))) =
      fun _ _ _ => (0 : FTA m₁ m₂ m₃) := by
    funext i j k
    have h4 := hδ.T c ((Q : ℤ) * (-(T.K i j k)))
    rw [algT (kk := Fp m₁ m₂ m₃) (F := FTA m₁ m₂ m₃), zpow_mul, zpow_natCast] at h4
    exact h4
  rw [e, ← h3] at h2
  exact h2

end Der

/-- the Jacobian identity `ω · d_p h = τ(h) · Gᵗ` -/
theorem jacA : JacA := by
  intro m₁ m₂ m₃ T Q _ cl δ hδ Y hY
  classical
  ext v c
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have hk := congrFun (kerA T Q cl Y hY) v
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

end Circle.S45.PInt

#print axioms Circle.S45.PInt.kerA
#print axioms Circle.S45.PInt.jacA
