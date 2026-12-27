import P.S3.GraphPtSeedDefs
import P.S3.RankBound
import P.Linalg.Minors

open Circle Matrix

noncomputable section

namespace S3.GPt

variable {m₁ m₂ m₃ : ℕ}

/-- rank drop at a chart point: the contraction by `g − β x` kills `K_y`, so every minor of size `> 2k` vanishes -/
theorem minor_zero_of_eigenK (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ)
    (v w h₀ : Idx m₁ m₂ m₃ → ℂ) (β : ℂ)
    (hrk : (T.Lt t (G.y t v)).rank = twoK T)
    (hE : ∀ k ∈ G.Kker T t v, T.Lt t (h₀ + β • w) *ᵥ k = β • (T.Lt t (G.y t v + w) *ᵥ k))
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : twoK T < J.card) :
    (Matrix.of fun a b : J => contract (T.tauZ (Complex.exp t))
      (fun c => G16.Zt T t (h₀ + β • w) c - β * G16.Zt T t (G.y t v + w) c) a.1 b.1).det = 0 := by
  have lin : ∀ (x y : Idx m₁ m₂ m₃ → ℂ) (c : ℂ),
      T.Lt t (x - c • y) = T.Lt t x - c • T.Lt t y := by
    intro x y c
    ext a b
    rw [Matrix.sub_apply, Matrix.smul_apply]
    simp only [Trio.Lt, contract, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  set X₀ : Idx m₁ m₂ m₃ → ℂ := (h₀ + β • w) - β • (G.y t v + w) with hX₀
  have hker : ∀ k, T.Lt t (G.y t v) *ᵥ k = 0 → T.Lt t X₀ *ᵥ k = 0 := by
    intro k hk
    rw [hX₀, lin, sub_mulVec, smul_mulVec, hE k hk, sub_self]
  have hle : (T.Lt t X₀).rank ≤ twoK T := by
    rw [← hrk]
    have h1 := LinearMap.finrank_range_add_finrank_ker (T.Lt t X₀).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (T.Lt t (G.y t v)).mulVecLin
    have h3 : Module.finrank ℂ (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin) ≤
        Module.finrank ℂ (LinearMap.ker (T.Lt t X₀).mulVecLin) := by
      apply Submodule.finrank_mono
      intro k hk
      rw [LinearMap.mem_ker, mulVecLin_apply] at hk ⊢
      exact hker k hk
    have e1 : (T.Lt t X₀).rank = Module.finrank ℂ (LinearMap.range (T.Lt t X₀).mulVecLin) :=
      (Matrix.finrank_range_mulVecLin _).symm
    have e2 : (T.Lt t (G.y t v)).rank =
        Module.finrank ℂ (LinearMap.range (T.Lt t (G.y t v)).mulVecLin) :=
      (Matrix.finrank_range_mulVecLin _).symm
    omega
  have hrw : (T.Lt t X₀).rank =
      (contract (T.tauZ (Complex.exp t)) (fun a => S3.shift T t a * X₀ a)).rank := by
    rw [S3.Lt_eq_conj, rank_mul_eq_left_of_isUnit_det _ _ (S3.isUnit_det_shift T t),
      rank_mul_eq_right_of_isUnit_det _ _ (S3.isUnit_det_shift T t)]
  rw [hrw] at hle
  have hfun : (fun a => S3.shift T t a * X₀ a) =
      (fun c => G16.Zt T t (h₀ + β • w) c - β * G16.Zt T t (G.y t v + w) c) := by
    funext a
    simp only [hX₀, G16.Zt, S3.shift, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun] at hle
  by_contra hdet
  have key := Matrix.le_rank_of_submatrix_det_ne_zero
    (contract (T.tauZ (Complex.exp t))
      (fun c => G16.Zt T t (h₀ + β • w) c - β * G16.Zt T t (G.y t v + w) c))
    (fun i : Fin J.card => (J.equivFin.symm i).1) (fun i : Fin J.card => (J.equivFin.symm i).1)
    (by
      intro h0
      apply hdet
      rw [← Matrix.det_submatrix_equiv_self J.equivFin.symm]
      exact h0)
  omega

end S3.GPt

#print axioms S3.GPt.minor_zero_of_eigenK
