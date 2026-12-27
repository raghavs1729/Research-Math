import P.S3.Graph16Gen
import P.S3.Graph16Roots
import P.S3.Orbit15Main

/-!
# S3/Graph16Pen — the pencil of a regular kernel vector in `Ω`, and its reduction

For `Y'` in the `Ω`-span of `H` (`φ ∘ Y' ∈ Wsp T`) and a principal `J` of size `rank ω`:
* `pen_factor`: `det(μ A − B) = det A · ∏_s (μ − s λ_s(Y'))^{2 d_s}` with `A = ω_J / s`, `B = τ(Y')_J`
  (`factorΩ` at `w = μ x − s Y'`);
* `kvt_pencil`: over `ℂ(v,t)`, `det(μ M̄_J − g (J_r)_J) = det M̄_J · μ^{N−2} (μ − g)²` (from `Dpoly J = 0`).
-/

open Matrix MvPolynomial Circle
open scoped Polynomial

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

/-- `A = ω_J / s` -/
def Aω (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) : Matrix J J (Ω m₁ m₂ m₃) :=
  fun a b => φ (contract (T.tauZ zsE) xsE a.1 b.1) / sΩ

/-- `B = τ(Y')_J` -/
def Bτ (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) :
    Matrix J J (Ω m₁ m₂ m₃) :=
  fun a b => φ (contract (T.tauZ zsE) Y' a.1 b.1)

/-- `∏_s (X − s λ_s(Y'))^{2 d_s}` -/
def Pfac {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) : (Ω m₁ m₂ m₃)[X] :=
  ∏ s, (Polynomial.X - Polynomial.C (sΩ * lamΩ ED s (fun a => φ (Y' a)))) ^ (2 * ED.d s)

theorem φ_contract (T : Trio m₁ m₂ m₃) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) :
    φ (contract (T.tauZ zsE) Y' a b) = contract (T.tauZ (zΩ : Ω m₁ m₂ m₃)) (fun u => φ (Y' u)) a b := by
  simp only [contract, map_sum, map_mul, tauZ_map, ← zΩ_eq]

/-- **the pencil factors through the eigenforms** -/
theorem pen_factor (T : Trio m₁ m₂ m₃) (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (hY : (fun a => φ (Y' a)) ∈ Wsp T) :
    penΩ (Aω T J) (Bτ T J Y') = Polynomial.C (Aω T J).det * Pfac ED Y' := by
  refine Polynomial.funext fun μ => ?_
  set xh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (xsE a)
  set yh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (Y' a)
  set w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun c => μ * xh c + (-sΩ) * yh c
  have hw : w ∈ Wsp T := by
    have : w = μ • xh + (-sΩ : Ω m₁ m₂ m₃) • yh := rfl
    rw [this]; exact (Wsp T).add_mem ((Wsp T).smul_mem _ (x_mem_Wsp T)) ((Wsp T).smul_mem _ hY)
  have hf := factorΩ T ED J hJ w hw
  have hlam : ∀ s, lamΩ ED s w = μ - sΩ * lamΩ ED s yh := by
    intro s; rw [lamΩ_lin, lamΩ_x]; ring
  simp only [hlam] at hf
  have hs : (sΩ : Ω m₁ m₂ m₃) ≠ 0 := sΩ_ne
  have e1 : (Matrix.of fun a b : J => contract (T.tauZ zΩ) w a.1 b.1) =
      (sΩ : Ω m₁ m₂ m₃) • (μ • Aω T J - Bτ T J Y') := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Aω, Bτ, φ_contract]
    simp only [contract, w, xh, yh, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    field_simp
    rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun u _ => by ring
  have e2 : (Matrix.of fun a b : J => κz (omegaGen T a.1 b.1)) = (sΩ : Ω m₁ m₂ m₃) • Aω T J := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Aω, κz_apply, iota_omega]
    field_simp
  rw [e1, e2, det_smul, det_smul, mul_assoc] at hf
  have hf' := mul_left_cancel₀ (pow_ne_zero _ hs) hf
  rw [penΩ, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have e3 : (Polynomial.evalRingHom μ).mapMatrix ((Polynomial.X : (Ω m₁ m₂ m₃)[X]) • (Aω T J).map Polynomial.C -
      (Bτ T J Y').map Polynomial.C) = μ • Aω T J - Bτ T J Y' := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  rw [e3, hf', Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Pfac, Polynomial.eval_prod]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, yh]

/-! ## the reduced pencil over `ℂ(v, t)` -/

/-- `ℂ[v,t] → ℂ(v,t)` -/
abbrev algK : Rvt m₁ m₂ m₃ →+* Kvt m₁ m₂ m₃ := algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)

theorem vv_eq_piV (a : Idx m₁ m₂ m₃) :
    (X (Sum.inl a) - (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b)) *
      C (eVec (listOf a) a) : Rvt m₁ m₂ m₃) = piV a := (red0_polarSubE a).symm

/-- **`rnum = D₀ · r` in `ℂ(v,t)`** -/
theorem algK_rnumP (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hD : ∀ l, denP Rsp l ≠ 0)
    (l : Fin 3) : algK (rnumP T Rsp l) = algK (D0 Rsp) * rRespE T Rsp l := by
  have hDK : ∀ l, algK (denP Rsp l) ≠ 0 := fun l => by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hD l
  have hvv : (fun a : Idx m₁ m₂ m₃ => (X (Sum.inl a) - (∑ b ∈ Finset.univ.filter
      (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b)) * C (eVec (listOf a) a) : Rvt m₁ m₂ m₃)) =
      piV := funext vv_eq_piV
  have er : rRespE T Rsp l = algK (pP T l) + algK (numP Rsp l) / algK (denP Rsp l) := by
    simp only [rRespE, vv_eq_piV]
    rw [pP, map_sub, map_sum, numP, denP]
    simp only [map_mul]
    ring
  rw [er, rnumP, D0, map_add, map_mul, map_mul, map_prod, map_prod,
    ← Finset.mul_prod_erase Finset.univ (fun l' => algK (denP Rsp l')) (Finset.mem_univ l)]
  field_simp [hDK l]

theorem algK_RbM (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hD : ∀ l, denP Rsp l ≠ 0) :
    (RbM T Rsp).map algK = algK (D0 Rsp) • Jr listOf (fun l => rRespE T Rsp l) := by
  have hr : (fun l => algK (rnumP T Rsp l)) = algK (D0 Rsp) • (fun l => rRespE T Rsp l) := by
    funext l; rw [algK_rnumP T Rsp hD l]; rfl
  rw [RbM, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, F3R_map, XcR_map, hr, Xc_smul,
    Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- **the reduced pencil over `ℂ(v,t)`** -/
theorem kvt_pencil (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    (hD : ∀ l, denP Rsp l ≠ 0) (hDp : Dpoly T Rsp J = 0) (g : Kvt m₁ m₂ m₃) :
    Matrix.det ((Polynomial.X : (Kvt m₁ m₂ m₃)[X]) •
        (((MbM T).map algK).submatrix (Subtype.val : J → _) Subtype.val).map Polynomial.C -
      ((g • Jr listOf (fun l => rRespE T Rsp l)).submatrix (Subtype.val : J → _) Subtype.val).map
        Polynomial.C) =
    Polynomial.C (((MbM T).map algK).submatrix (Subtype.val : J → _) Subtype.val).det *
      Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2 := by
  set D0K := algK (D0 Rsp)
  have hD0 : D0K ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff, D0]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hD l
  set Φ : MvPolynomial (Fin 2) (Rvt m₁ m₂ m₃) →+* (Kvt m₁ m₂ m₃)[X] :=
    MvPolynomial.eval₂Hom ((Polynomial.C).comp algK) ![Polynomial.C (g / D0K), Polynomial.X]
  have h := congrArg Φ hDp
  rw [map_zero, Dpoly, map_sub, map_mul, map_mul, map_pow, map_pow, RingHom.map_det] at h
  have hR := algK_RbM T Rsp hD
  have e1 : Φ.mapMatrix ((MvPolynomial.X 1 : MvPolynomial (Fin 2) (Rvt m₁ m₂ m₃)) •
      ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).map MvPolynomial.C -
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) (Rvt m₁ m₂ m₃)) •
        ((RbM T Rsp).submatrix (Subtype.val : J → _) Subtype.val).map MvPolynomial.C) =
      (Polynomial.X : (Kvt m₁ m₂ m₃)[X]) •
        (((MbM T).map algK).submatrix (Subtype.val : J → _) Subtype.val).map Polynomial.C -
      ((g • Jr listOf (fun l => rRespE T Rsp l)).submatrix (Subtype.val : J → _) Subtype.val).map
        Polynomial.C := by
    ext a b
    have hb := congrFun (congrFun hR a.1) b.1
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hb
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.submatrix_apply, map_sub, map_mul, Φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_mul]
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hD0]
  have e2 : Φ (MvPolynomial.C ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det) =
      Polynomial.C (((MbM T).map algK).submatrix (Subtype.val : J → _) Subtype.val).det := by
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.map_det]
    rfl
  have e3 : Φ (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.C (D0 Rsp)) = Polynomial.X - Polynomial.C g := by
    simp only [Φ, map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← map_mul, div_mul_cancel₀ _ hD0]
  have e4 : Φ (MvPolynomial.X 1) = Polynomial.X := by
    simp [Φ]
  rw [e1, e2, e3, e4, sub_eq_zero] at h
  exact h

end S3.G16
