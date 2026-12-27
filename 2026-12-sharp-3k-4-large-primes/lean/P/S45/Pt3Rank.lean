import P.S45.GenericOps
import P.S45.Chart4Bridge

/-!
# S45/Pt3Rank — the trilinear form `τ_z` at a complex point and its rank

* `T3pt T z` is `τ_z` at `z ∈ ℂ` as a trilinear map over `ℂ` (the pointwise analogue of `T3`); it is
  alternating (`T3pt_isAlt3`).
* `rank_contract_pt_le` — at every point with `z₀ ≠ 0` the rank of the contraction is at most the generic
  rank; `T3pt_maximal` — maximality at a point where the generic rank is attained.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- `τ_z` at a point `z ∈ ℂ` as a trilinear map -/
def T3pt (z : ℂ) :
    (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ where
  toFun a := Matrix.toLinearMap₂' ℂ (contract (T.tauZ z) a)
  map_add' a b := by
    rw [← map_add]; congr 1; ext v w
    simp only [contract, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext v w
    simp only [contract, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem T3pt_apply (z : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) :
    T3pt T z a b c = b ⬝ᵥ contract (T.tauZ z) a *ᵥ c :=
  Matrix.toLinearMap₂'_apply' _ _ _

theorem T3pt_eq_tauPt (z : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) : T3pt T z a b c = tauPt T z a b c := by
  rw [T3pt_apply, tauPt]
  simp only [dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

theorem T3pt_single (z : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) (i j : Idx m₁ m₂ m₃) :
    T3pt T z a (Pi.single i 1) (Pi.single j 1) = contract (T.tauZ z) a i j := by
  rw [T3pt_apply]; simp

theorem T3pt_swap23 (z : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) : T3pt T z a c b = -T3pt T z a b c := by
  rw [T3pt_apply, T3pt_apply, dotProduct_mulVec, ← mulVec_transpose, Trio.tauZ, contract_transpose,
    neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem T3pt_isAlt3 (z : ℂ) : CommutingOps.IsAlt3 (T3pt T z) where
  h23 a b := self_eq_neg.1 (T3pt_swap23 T z a b b)
  h12 a b := by
    refine self_eq_neg.1 ?_
    have h : ∀ u v w : Idx m₁ m₂ m₃, T.tauZ z u v w = -T.tauZ z v u w :=
      fun u v w => altExtend_swap12 _ u v w
    rw [T3pt_eq_tauPt, tauPt]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [h j i k]; ring

theorem mem_ker_T3pt (z : ℂ) (x h : Idx m₁ m₂ m₃ → ℂ) :
    h ∈ LinearMap.ker (T3pt T z x) ↔ h ∈ LinearMap.ker (contract (T.tauZ z) x).mulVecLin := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h0
    funext i
    have h1 := T3pt_swap23 T z x h (Pi.single i 1)
    rw [h0, LinearMap.zero_apply, neg_zero, T3pt_apply, single_dotProduct, one_mul] at h1
    exact h1
  · intro h0
    ext c
    have h1 := T3pt_swap23 T z x (Pi.single c 1) h
    rw [T3pt_apply (b := Pi.single c 1), h0, dotProduct_zero, neg_zero] at h1
    simpa using h1

theorem finrank_range_T3pt (z : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) :
    Module.finrank ℂ (LinearMap.range (T3pt T z a)) = (contract (T.tauZ z) a).rank := by
  classical
  rw [← CommutingOps.rank_altGram_basis (T3pt T z a) (Pi.basisFun ℂ _)]
  congr 1
  ext i j
  simp only [altGram, of_apply, Pi.basisFun_apply]
  exact T3pt_single T z a i j

/-- specialization `z ↦ z₀`, `x ↦ y` of the polynomial contraction at a complex point -/
def specPt (z₀ : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* ℂ :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ) fun o => o.elim z₀ y

theorem Mpoly_specPt (z₀ : ℂ) (hz : z₀ ≠ 0) (y : Idx m₁ m₂ m₃ → ℂ) :
    T.Mpoly.map (specPt z₀ y) = (z₀ ^ T.Nbig.toNat) • contract (T.tauZ z₀) y := by
  ext v w
  simp only [map_apply, Trio.Mpoly, of_apply, map_sum, map_mul, Matrix.smul_apply, contract,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := map_altExtendR ((specPt z₀ y : _ →+* ℂ) : _ →+ ℂ)
    (fun i j k => (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ^ T.expo i j k) u v w
  have h2 : (specPt z₀ y) (altExtendR (fun i j k =>
      (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ^ T.expo i j k) u v w) =
      z₀ ^ T.Nbig.toNat * T.tauZ z₀ u v w := by
    refine h1.trans ?_
    rw [Trio.tauZ, ← altExtendR_eq, ← altExtendR_mul]
    congr 1
    funext i j k
    show specPt z₀ y (MvPolynomial.X none ^ T.expo i j k) = _
    rw [map_pow, specPt, MvPolynomial.eval₂Hom_X']
    show z₀ ^ T.expo i j k = _
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz, T.expo_cast,
      Int.toNat_of_nonneg T.Nbig_nonneg, sub_eq_add_neg]
  rw [h2, specPt, MvPolynomial.eval₂Hom_X']
  show y u * _ = _
  ring

/-- at every point with `z₀ ≠ 0` the rank of the contraction is at most the generic rank -/
theorem rank_contract_pt_le (z₀ : ℂ) (hz : z₀ ≠ 0) (y : Idx m₁ m₂ m₃ → ℂ) :
    (contract (T.tauZ z₀) y).rank ≤
      (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank := by
  obtain ⟨r, c, hrc⟩ := exists_submatrix_det_ne_zero (contract (T.tauZ z₀) y)
  apply le_rank_of_submatrix_det_ne_zero _ r c
  intro h0
  have hzF := pow_ne_zero T.Nbig.toNat (zF_ne_zero T (Kbar m₁ m₂ m₃))
  -- the polynomial minor is nonzero, since its value at the point is
  have hpt : specPt z₀ y (T.Mpoly.submatrix r c).det =
      (z₀ ^ T.Nbig.toNat) ^ (contract (T.tauZ z₀) y).rank *
        ((contract (T.tauZ z₀) y).submatrix r c).det := by
    have h1 : (T.Mpoly.submatrix r c).map (specPt z₀ y) =
        (z₀ ^ T.Nbig.toNat) • (contract (T.tauZ z₀) y).submatrix r c := by
      rw [← submatrix_map, Mpoly_specPt T z₀ hz]; rfl
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, det_smul, Fintype.card_fin]
  have hinj : Function.Injective (spec T (Kbar m₁ m₂ m₃) (xF (Kbar m₁ m₂ m₃) T)) := by
    have : spec T (Kbar m₁ m₂ m₃) (xF (Kbar m₁ m₂ m₃) T) =
        (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).comp
        (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [spec, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply]
        rfl
      · intro o
        rw [spec, MvPolynomial.eval₂Hom_X']
        rcases o with _ | a <;> rfl
    rw [this]
    exact (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective.comp (IsFractionRing.injective _ _)
  have key : spec T (Kbar m₁ m₂ m₃) (xF (Kbar m₁ m₂ m₃) T) (T.Mpoly.submatrix r c).det =
      (zF (Kbar m₁ m₂ m₃) T ^ T.Nbig.toNat) ^ (contract (T.tauZ z₀) y).rank *
        ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix r c).det := by
    have h1 : (T.Mpoly.submatrix r c).map (spec T (Kbar m₁ m₂ m₃) (xF (Kbar m₁ m₂ m₃) T)) =
        (zF (Kbar m₁ m₂ m₃) T ^ T.Nbig.toNat) •
          (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix r c := by
      rw [← submatrix_map, Mpoly_spec]; rfl
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, det_smul, Fintype.card_fin]
  rw [h0, mul_zero] at key
  have h3 := hinj (key.trans (map_zero _).symm)
  rw [h3, map_zero] at hpt
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) hrc hpt.symm

/-- maximality at a point where the generic rank is attained -/
theorem T3pt_maximal (z₀ : ℂ) (hz : z₀ ≠ 0) (x₀ : Idx m₁ m₂ m₃ → ℂ)
    (hr : (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank ≤
      (contract (T.tauZ z₀) x₀).rank)
    (y : Idx m₁ m₂ m₃ → ℂ) :
    Module.finrank ℂ (LinearMap.range (T3pt T z₀ y)) ≤
      Module.finrank ℂ (LinearMap.range (T3pt T z₀ x₀)) := by
  rw [finrank_range_T3pt, finrank_range_T3pt]
  exact (rank_contract_pt_le T z₀ hz y).trans hr

end S45

end Circle
