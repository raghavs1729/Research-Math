import P.S3.GraphPtCramer

/-!
# S3/GraphPtJoinA — Cramer kernel vectors over a commutative ring, base change, linearity
-/

open Matrix

noncomputable section

namespace S3.GPt

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- the Cramer kernel vector over a commutative ring (same formula as `kap`) -/
def kapR {R : Type*} [CommRing R] (M : Matrix ι ι R) (e f : κ → ι) (c : ι → R) : ι → R := fun a =>
  (M.submatrix e f).det * c a -
    ∑ k, if f k = a then ((M.submatrix e f).adjugate *ᵥ fun k' => (M *ᵥ c) (e k')) k else 0

omit [Fintype ι] [DecidableEq κ] in
theorem extV_add {F : Type*} [Field F] (f : κ → ι) (u v : κ → F) :
    extV f (u + v) = extV f u + extV f v := by
  funext a
  simp only [extV, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq κ] in
theorem extV_smul {F : Type*} [Field F] (f : κ → ι) (r : F) (u : κ → F) :
    extV f (r • u) = r • extV f u := by
  funext a
  simp only [extV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem kapR_map {R F : Type*} [CommRing R] [Field F] (φ : R →+* F) (M : Matrix ι ι R) (e f : κ → ι)
    (c : ι → R) (a : ι) : φ (kapR M e f c a) = kap (M.map φ) e f (fun b => φ (c b)) a := by
  have hmv : ∀ {μ ν : Type _} [Fintype ν] (N : Matrix μ ν R) (v : ν → R) (i : μ),
      φ ((N *ᵥ v) i) = (N.map φ *ᵥ (fun j => φ (v j))) i := by
    intro μ ν _ N v i
    simp [mulVec, dotProduct, map_sum]
  have hdet : φ (M.submatrix e f).det = ((M.map φ).submatrix e f).det :=
    RingHom.map_det φ (M.submatrix e f)
  have hadj : ((M.map φ).submatrix e f).adjugate = (M.submatrix e f).adjugate.map φ :=
    (RingHom.map_adjugate φ (M.submatrix e f)).symm
  unfold kapR kap extV
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_sum, hdet, hadj]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [apply_ite φ, map_zero, hmv]
  have hmv2 : ∀ i : ι, φ ((M *ᵥ c) i) = (M.map φ *ᵥ (fun j => φ (c j))) i := by
    intro i
    simp [mulVec, dotProduct, map_sum]
  simp only [hmv2]

theorem kap_sum {F : Type*} [Field F] (M : Matrix ι ι F) (e f : κ → ι) (c : ι → F) :
    kap M e f c = ∑ j, c j • kap M e f (fun b => if j = b then 1 else 0) := by
  let L : (ι → F) →ₗ[F] (ι → F) :=
    { toFun := kap M e f
      map_add' := by
        intro x y
        have h : (fun k => (M *ᵥ (x + y)) (e k)) =
            (fun k => (M *ᵥ x) (e k)) + (fun k => (M *ᵥ y) (e k)) := by
          funext k; simp [mulVec_add]
        unfold kap
        rw [h, mulVec_add, extV_add, smul_add]
        abel
      map_smul' := by
        intro r x
        have h : (fun k => (M *ᵥ (r • x)) (e k)) = r • (fun k => (M *ᵥ x) (e k)) := by
          funext k; simp [mulVec_smul]
        unfold kap
        simp only [RingHom.id_apply]
        rw [h, mulVec_smul, extV_smul, smul_sub, smul_comm] }
  exact LinearMap.pi_apply_eq_sum_univ L c

end S3.GPt
