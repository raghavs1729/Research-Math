import P.S3.GraphPtSeedDefs

open Circle

noncomputable section

namespace S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- `EigenData.factor` as an identity of polynomials in `X`: `det τ(Y − X x)_J = det ω_J · ∏_s (X − λ_s(Y))^{2 d_s}` -/
theorem factor_poly {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : PolyKernelField T Y)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank) :
    (pencilMat T Y J).det.map (algebraMap K Kb) =
      Polynomial.C (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)).det *
        ∏ s, (Polynomial.X - Polynomial.C (ED.lam s (toBar fun a => algebraMap _ K (Y a)))) ^ (2 * ED.d s) := by
  have hinj : Function.Injective (algebraMap K Kb) := (algebraMap K Kb).injective
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective hinj).mono ?_)
  rintro _ ⟨c, rfl⟩
  show _ = _
  set YK : Idx m₁ m₂ m₃ → K := fun a => algebraMap _ K (Y a) with hYK
  set xK : Idx m₁ m₂ m₃ → K := fun v => genPt (some v) with hxK
  have hh : YK - c • xK ∈ Hgen T :=
    (Hgen T).sub_mem hY ((Hgen T).smul_mem _ (S45.x_mem_Hgen' T))
  have hf := ED.factor J hJ _ hh
  have htb : toBar (YK - c • xK) = toBar YK - (algebraMap K Kb c) • toBar xK := by
    funext a
    simp [toBar, Algebra.smul_def]
  have hlam : ∀ s, ED.lam s (toBar (YK - c • xK)) = ED.lam s (toBar YK) - algebraMap K Kb c := by
    intro s
    rw [htb, map_sub, map_smul, ED.at_x s, smul_eq_mul, mul_one]
  have hL : ((pencilMat T Y J).det.map (algebraMap K Kb)).eval (algebraMap K Kb c) =
      (Matrix.of fun a b : J => algebraMap K Kb
        (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) (YK - c • xK) a.1 b.1)).det := by
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    simp only [pencilMat, contract, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, hYK, hxK, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hL, hf, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [hlam, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    ← neg_sub, Even.neg_pow (even_two_mul _)]

end S3.GPt

#print axioms S3.GPt.factor_poly
