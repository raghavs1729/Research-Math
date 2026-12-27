import P.S3.GraphPtUniqueStmt
import P.S3.GraphPtJoin

/-!
# S3/GraphPtUnique — the uniqueness clause of B3.16 at points, from the factor identity at points

`graphPtUnique_of_factor`: `FactorAt ED` (the factor identity at points, `branchVal_factor_eval` of
GraphPtFactor.lean) gives `GraphPtUnique MM S3 ED`. See GraphPtUniqueStmt.lean for the statement and its finding.
-/

open Matrix Circle Fuchs

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- entrywise evaluation of `tauP` at a point with `z ≠ 0` -/
theorem eval_tauP (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0) (u v w : Idx m₁ m₂ m₃) :
    MvPolynomial.eval p (tauP T u v w) = p none ^ Dexp T * T.tauZ (p none) u v w := by
  rw [tauP, map_altExtend', Trio.tauZ, mul_altExtend (p none ^ Dexp T)]
  congr 1
  funext i j k
  rw [map_pow, zpow_mul_zpow_toNat hz (K_le_Dexp T i j k)]
  simp

theorem Lt_mulVec_swap (T : Trio m₁ m₂ m₃) (t : ℂ) (a b : Idx m₁ m₂ m₃ → ℂ) :
    T.Lt t a *ᵥ b = -(T.Lt t b *ᵥ a) := by
  funext v
  simp only [Trio.Lt, contract, mulVec, dotProduct, Pi.neg_apply, Finset.sum_mul, Trio.tauExp]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [altExtend_swap12 _ u v w, altExtend_swap23 _ v u w, altExtend_swap12 _ v w u]
  ring

theorem Lt_mulVec_self (T : Trio m₁ m₂ m₃) (t : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) : T.Lt t a *ᵥ a = 0 := by
  funext v
  have h := congrFun (Lt_mulVec_swap T t a a) v
  rw [Pi.neg_apply] at h
  rw [Pi.zero_apply]
  linear_combination (1 / 2 : ℂ) * h

theorem Lt_add (T : Trio m₁ m₂ m₃) (t : ℂ) (a b : Idx m₁ m₂ m₃ → ℂ) :
    T.Lt t (a + b) = T.Lt t a + T.Lt t b := by
  ext v w
  simp only [Trio.Lt, contract, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem Lt_smul (T : Trio m₁ m₂ m₃) (t : ℂ) (β : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) :
    T.Lt t (β • a) = β • T.Lt t a := by
  ext v w
  simp only [Trio.Lt, contract, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `y + β w` is a kernel vector of `L_t(y + w)` for `w ∈ K_y` -/
theorem Lt_pencil_ker (T : Trio m₁ m₂ m₃) (t : ℂ) {y w : Idx m₁ m₂ m₃ → ℂ} (hw : T.Lt t y *ᵥ w = 0) (β : ℂ) :
    T.Lt t (y + w) *ᵥ (y + β • w) = 0 := by
  have h1 : T.Lt t w *ᵥ y = 0 := by rw [Lt_mulVec_swap, hw, neg_zero]
  rw [Lt_add, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Lt_mulVec_self, Lt_mulVec_self, hw, h1]
  simp

theorem det_scaled {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (r : ι → ℂ) (M : Matrix ι ι ℂ) :
    (Matrix.of fun a b => c * r a * r b * M a b).det = c ^ Fintype.card ι * (∏ a, r a) ^ 2 * M.det := by
  have h : (Matrix.of fun a b => c * r a * r b * M a b) = c • (diagonal r * M * diagonal r) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
    ring
  rw [h, det_smul, det_mul, det_mul, det_diagonal]
  ring

theorem X4_dvd_of_eval {ι : Type*} [Fintype ι] (P : Polynomial ℂ) (U cJ : ℂ) (hU : U ≠ 0) (A B : ι → ℂ)
    (d : ι → ℕ) {s s' : ι} (hne : s ≠ s') (hds : 1 ≤ d s) (hds' : 1 ≤ d s') (hA : A s = 0) (hA' : A s' = 0)
    (h : ∀ β : ℂ, U * P.eval β = cJ * ∏ s₁, (A s₁ + β * B s₁) ^ (2 * d s₁)) :
    Polynomial.X ^ 4 ∣ P := by
  classical
  set f : ι → Polynomial ℂ :=
    fun s₁ => (Polynomial.C (A s₁) + Polynomial.X * Polynomial.C (B s₁)) ^ (2 * d s₁) with hf
  have e : Polynomial.C U * P = Polynomial.C cJ * ∏ s₁, f s₁ := by
    apply Polynomial.funext
    intro β
    simp only [hf, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    exact h β
  have h2 : ∀ s₀, A s₀ = 0 → 1 ≤ d s₀ → Polynomial.X ^ 2 ∣ f s₀ := by
    intro s₀ h0 h1
    simp only [hf]
    rw [h0, map_zero, zero_add, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h4 : Polynomial.X ^ 4 ∣ ∏ s₁, f s₁ := by
    have hsub := Finset.prod_dvd_prod_of_subset {s, s'} Finset.univ f (Finset.subset_univ _)
    rw [Finset.prod_pair hne] at hsub
    have h22 : (Polynomial.X : Polynomial ℂ) ^ 4 = Polynomial.X ^ 2 * Polynomial.X ^ 2 := by ring
    rw [h22]
    exact (mul_dvd_mul (h2 s hA hds) (h2 s' hA' hds')).trans hsub
  have hP : P = Polynomial.C U⁻¹ * (Polynomial.C U * P) := by
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hU, Polynomial.C_1, one_mul]
  rw [hP, e]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h4 _) _


/-- the factor identity at points (statement of `branchVal_factor_eval`) -/
def FactorAt {T : Trio m₁ m₂ m₃} (ED : EigenData T) : Prop :=
  ∀ (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ), PolyKernelField T Y →
    ∀ (J : Finset (Idx m₁ m₂ m₃)), J.card = (omegaGen T).rank →
    ∀ (p : ZX m₁ m₂ m₃ → ℂ) (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ), BranchVal ED p Lam →
      (Matrix.of fun a b : J => MvPolynomial.eval p (∑ u, Y u * tauP T u a.1 b.1)).det =
        (Matrix.of fun a b : J => MvPolynomial.eval p (omegaP T a.1 b.1)).det *
          ∏ s, (∑ a, Lam s a * MvPolynomial.eval p (Y a)) ^ (2 * ED.d s)

theorem graphPtUnique_of_factor {MM : MatchedMinimum m₁ m₂ m₃} (S3 : S3Data MM.T) {ED : EigenData MM.T}
    (hF : FactorAt ED) : GraphPtUnique MM S3 ED := by
  classical
  intro G hG hsep
  -- the generic block
  set PK : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kzx m₁ m₂ m₃) :=
    (omegaP MM.T).map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) with hPK
  have hPKeq : PK = (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp MM.T • omegaGen MM.T := map_omegaP MM.T
  have hs0 : ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp MM.T) ≠ 0 :=
    zpow_ne_zero _ genPt_none_ne_zero
  have hkerK : ∀ x : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃, PK *ᵥ x = 0 → omegaGen MM.T *ᵥ x = 0 := by
    intro x hx
    rw [hPKeq, Matrix.smul_mulVec] at hx
    exact (smul_eq_zero.mp hx).resolve_left hs0
  obtain ⟨e, f, hef⟩ := exists_block_det_ne_zero PK
  set δ : MvPolynomial (ZX m₁ m₂ m₃) ℂ := ((omegaP MM.T).submatrix e f).det with hδ
  have hδK : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) δ = (PK.submatrix e f).det := by
    rw [hδ, RingHom.map_det]; rfl
  have hδ0 : δ ≠ 0 := fun h0 => hef (by rw [← hδK, h0, map_zero])
  -- the Cramer kernel fields
  set Yc : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
    fun c => kapR (omegaP MM.T) e f (fun a => MvPolynomial.C (c a)) with hYc
  have hYK : ∀ c, PolyKernelField MM.T (Yc c) := by
    intro c
    have e1 : (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (Yc c a)) =
        kap PK e f (fun b => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
          (MvPolynomial.C (c b))) :=
      funext fun a => kapR_map _ _ e f _ a
    have e2 := mulVec_kap PK e f (by rw [Fintype.card_fin]) hef
      (fun b => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (MvPolynomial.C (c b)))
    show _ ∈ Hgen MM.T
    rw [Hgen, LinearMap.mem_ker, Matrix.mulVecLin_apply, e1]
    exact hkerK _ e2
  have hYp : ∀ (p : ZX m₁ m₂ m₃ → ℂ) c, (fun a => MvPolynomial.eval p (Yc c a)) =
      kap ((omegaP MM.T).map (MvPolynomial.eval p)) e f c := by
    intro p c
    funext a
    have := kapR_map (MvPolynomial.eval p) (omegaP MM.T) e f (fun a => MvPolynomial.C (c a)) a
    simpa only [MvPolynomial.eval_C] using this
  refine ⟨δ, hδ0, ?_⟩
  intro t v w hP hw hnd hc Lam hLam s s' hds hds' hs hs'
  by_contra hne
  obtain ⟨J, hJ, hX4⟩ := hnd
  apply hX4
  set y := G.y t v with hy
  set p := ptOf MM.T t (y + w) with hp
  set Pp : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := (omegaP MM.T).map (MvPolynomial.eval p) with hPp
  have hδp' : (Pp.submatrix e f).det = MvPolynomial.eval p δ := by
    rw [hδ, RingHom.map_det]; rfl
  have hpn : p none = Complex.exp t := rfl
  have hsh : ∀ a, shift MM.T t a ≠ 0 := fun a => Complex.exp_ne_zero _
  set zD : ℂ := Complex.exp t ^ Dexp MM.T with hzD
  have hzD0 : zD ≠ 0 := zpow_ne_zero _ (Complex.exp_ne_zero t)
  set r : J → ℂ := fun a => (shift MM.T t a.1)⁻¹ with hr
  set A : Fin ED.n → ℂ := fun s₁ => ∑ a, Lam s₁ a * Zt MM.T t y a with hA
  set B : Fin ED.n → ℂ := fun s₁ => ∑ a, Lam s₁ a * Zt MM.T t w a with hB
  set cJ : ℂ := (Matrix.of fun a b : J => MvPolynomial.eval p (omegaP MM.T a.1 b.1)).det with hcJ
  have hU : zD ^ Fintype.card J * (∏ a, r a) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hzD0)
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => inv_ne_zero (hsh a.1)))
  refine X4_dvd_of_eval (pencilDet MM.T t y w J) _ cJ hU A B ED.d hne hds hds' hs hs' ?_
  intro β
  set g := Zt MM.T t (y + β • w) with hg
  have hkg : Pp *ᵥ g = 0 := omegaP_eval_mulVec (Lt_pencil_ker MM.T t hw β)
  have hkc : Pp *ᵥ ((MvPolynomial.eval p δ)⁻¹ • g) = 0 := by rw [Matrix.mulVec_smul, hkg, smul_zero]
  have hY : (fun a => MvPolynomial.eval p (Yc ((MvPolynomial.eval p δ)⁻¹ • g) a)) = g := by
    rw [hYp, kap_of_ker Pp e f hkc, hδp', smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hYa : ∀ a, MvPolynomial.eval p (Yc ((MvPolynomial.eval p δ)⁻¹ • g) a) = g a := congrFun hY
  have hF' := hF (Yc ((MvPolynomial.eval p δ)⁻¹ • g)) (hYK _) J hJ p Lam hLam
  set N : Matrix J J ℂ := Matrix.of fun a b : J => MM.T.Lt t y a.1 b.1 + β * MM.T.Lt t w a.1 b.1 with hN
  have hNdet : (pencilDet MM.T t y w J).eval β = N.det := by
    unfold pencilDet
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp [hN]
    exact mul_comm _ _
  have hent : ∀ a b : Idx m₁ m₂ m₃, ∑ u, g u * (zD * MM.T.tauZ (Complex.exp t) u a b) =
      zD * (shift MM.T t a)⁻¹ * (shift MM.T t b)⁻¹ * (MM.T.Lt t y a b + β * MM.T.Lt t w a b) := by
    intro a b
    have hC : ∑ u, g u * (zD * MM.T.tauZ (Complex.exp t) u a b) =
        zD * contract (MM.T.tauZ (Complex.exp t)) g a b := by
      simp only [contract, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    have h1 := congrFun (congrFun (Lt_eq_conj MM.T t (y + β • w)) a) b
    rw [Lt_add, Lt_smul] at h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    have h1' : MM.T.Lt t y a b + β * MM.T.Lt t w a b =
        shift MM.T t a * contract (MM.T.tauZ (Complex.exp t)) g a b * shift MM.T t b := h1
    rw [hC, h1']
    have e1 : (shift MM.T t a)⁻¹ * shift MM.T t a = 1 := inv_mul_cancel₀ (hsh a)
    have e2 : (shift MM.T t b)⁻¹ * shift MM.T t b = 1 := inv_mul_cancel₀ (hsh b)
    generalize contract (MM.T.tauZ (Complex.exp t)) g a b = X at *
    linear_combination (-(zD * X)) * e1 - (zD * X * (shift MM.T t a)⁻¹ * shift MM.T t a) * e2
  have hL : (Matrix.of fun a b : J =>
      MvPolynomial.eval p (∑ u, Yc ((MvPolynomial.eval p δ)⁻¹ • g) u * tauP MM.T u a.1 b.1)) =
      Matrix.of fun a b : J => zD * r a * r b * N a b := by
    ext a b
    simp only [Matrix.of_apply, map_sum, map_mul, hYa,
      eval_tauP MM.T p (by rw [hpn]; exact Complex.exp_ne_zero t), hpn]
    exact hent a.1 b.1
  have hsum : ∀ s₁, ∑ a, Lam s₁ a * MvPolynomial.eval p (Yc ((MvPolynomial.eval p δ)⁻¹ • g) a) =
      A s₁ + β * B s₁ := by
    intro s₁
    simp only [hYa]
    simp only [hA, hB]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hg, Zt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hL, det_scaled] at hF'
  simp only [hsum] at hF'
  rw [hNdet]
  exact hF'

end S3.GPt
