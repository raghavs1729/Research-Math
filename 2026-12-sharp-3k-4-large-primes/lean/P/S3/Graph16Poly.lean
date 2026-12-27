import P.S3.Graph16Res
import P.S3.PolarI2

/-!
# S3/Graph16Poly — the reduced pencil as a polynomial identity in `(v, t)`

Over `R = ℂ[v, t]`: `M̄ = ι_{te} J + ι_{πv} S_neg` (`PI.Mbar`), the response vector `r = t + α(πv)` with
numerators `rnumP = D₀ · r` (`D₀ = ∏_l den_l(πv)`), and for a principal index set `J`
`Dpoly J = det(μ M̄_J − γ (J_{rnum})_J) − det M̄_J · μ^{|J|−2} (μ − γ D₀)²` in `R[γ, μ]`.

At a complex point `(v, t)` with `πv = w`: `M̄(v, t) = M(0, w, p)` with `p = t − u(b·w)` (`eval_Mbar`), and
`rnum(v,t) = D₀(v,t) (p + F(w))` (`eval_rnum`). At generic points `pencil_det` (with `Graph16Res`) gives
`Dpoly = 0` there (`Dpoly_eval_zero`).
-/

open Matrix MvPolynomial Circle Fuchs

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

/-- `p_l = t_l − Σ_{a ∈ l} b_a (πv)_a` -/
def pP (T : Trio m₁ m₂ m₃) (l : Fin 3) : Rvt m₁ m₂ m₃ :=
  X (Sum.inr l) - ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    C ((T.startOf a : ℝ) : ℂ) * piV a

/-- `den_l(πv)` -/
def denP (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) : Rvt m₁ m₂ m₃ := aeval piV (Rsp.den l)

/-- `num_l(πv)` -/
def numP (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) : Rvt m₁ m₂ m₃ := aeval piV (Rsp.num l)

/-- `D₀ = ∏_l den_l(πv)` -/
def D0 (Rsp : SeparatedResponse m₁ m₂ m₃) : Rvt m₁ m₂ m₃ := ∏ l, denP Rsp l

/-- `D₀ · r_l` -/
def rnumP (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) : Rvt m₁ m₂ m₃ :=
  D0 Rsp * pP T l + numP Rsp l * ∏ l' ∈ Finset.univ.erase l, denP Rsp l'

/-- `M̄` as a matrix -/
def MbM (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Rvt m₁ m₂ m₃) := Matrix.of (Mbar T)

/-- list indicators over a commutative ring -/
def F3R (R : Type*) [CommRing R] : Matrix (Idx m₁ m₂ m₃) (Fin 3) R := fun a i => if listOf a = i then 1 else 0

/-- the cross-product matrix over a commutative ring -/
def XcR {R : Type*} [CommRing R] (r : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, r 2, -r 1; -r 2, 0, r 0; r 1, -r 0, 0]

/-- `J_{rnum}` -/
def RbM (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Rvt m₁ m₂ m₃) :=
  (F3R (Rvt m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Fin 3) _) * XcR (rnumP T Rsp) * (F3R (Rvt m₁ m₂ m₃))ᵀ

/-- **the pencil identity, as a polynomial in `(γ, μ)` over `ℂ[v,t]`** -/
def Dpoly (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) :
    MvPolynomial (Fin 2) (Rvt m₁ m₂ m₃) :=
  Matrix.det ((X 1 : MvPolynomial (Fin 2) (Rvt m₁ m₂ m₃)) •
      ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).map C -
      (X 0 : MvPolynomial (Fin 2) (Rvt m₁ m₂ m₃)) •
        ((RbM T Rsp).submatrix (Subtype.val : J → _) Subtype.val).map C) -
    C ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det * X 1 ^ (J.card - 2) *
      (X 1 - X 0 * C (D0 Rsp)) ^ 2

/-! ## evaluation at a complex point -/

/-- `πv` at a point -/
def wOf (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) : Idx m₁ m₂ m₃ → ℂ := fun a => eval pt (piV a)

/-- `p` at a point -/
def pOf (T : Trio m₁ m₂ m₃) (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) : Fin 3 → ℂ := fun l => eval pt (pP T l)

theorem listSum_wOf (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (l : Fin 3) : listSum l (wOf pt) = 0 := by
  have := congrArg (eval pt) (sum_piV (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l)
  rw [map_sum, map_zero] at this
  exact this

theorem wOf_mem (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) : wOf pt ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]; exact listSum_wOf pt

/-- `M̄(v, t) = M(0, πv, p)` -/
theorem eval_Mbar (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) :
    (MbM T).map (eval pt) = Mmat T 0 (wOf pt) (pOf T pt) := by
  ext a b
  rw [M_zero, Matrix.add_apply, contract_Sexp T (wOf pt) (listSum_wOf pt) a b, add_assoc,
    ← Matrix.add_apply (contract Jform _), ← contract_add_vec]
  set te : Idx m₁ m₂ m₃ → ℂ := fun u => eval pt (teP u)
  have hJ : contract (Jform (F := ℂ)) ((fun u => algebraMap ℝ ℂ (T.startOf u) * wOf pt u) + eOf (pOf T pt)) a b =
      contract (Jform (F := ℂ)) te a b := by
    refine contract_J_congr _ _ (fun l => ?_) a b
    rw [map_add, listSum_eOf hn]
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Idx m₁ m₂ m₃, listOf a₀ = l := ⟨rep hn l, listOf_rep hn l⟩
    have h2 : listSum l te = pt (Sum.inr l) := by
      rw [Circle.listSum_apply]
      simp only [te, teP, map_mul, eval_X, eval_C]
      rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2], ← Finset.mul_sum,
        sum_eVec ha₀, mul_one]
    rw [h2, Circle.listSum_apply]
    simp only [pOf, pP, map_sub, map_sum, map_mul, eval_X, eval_C, wOf, Complex.coe_algebraMap]
    ring
  rw [hJ]
  simp only [Matrix.map_apply, MbM, Matrix.of_apply, Mbar, map_sum, map_add, map_mul, eval_C, contract]
  rw [Finset.sum_add_distrib, add_comm]
  rfl

theorem eval_denP (Rsp : SeparatedResponse m₁ m₂ m₃) (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (l : Fin 3) :
    eval pt (denP Rsp l) = eval (wOf pt) (Rsp.den l) := eval_aeval' _ _ _

theorem eval_numP (Rsp : SeparatedResponse m₁ m₂ m₃) (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (l : Fin 3) :
    eval pt (numP Rsp l) = eval (wOf pt) (Rsp.num l) := eval_aeval' _ _ _

/-- `rnum = D₀ (p + F(πv))` -/
theorem eval_rnum (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ)
    (hden : ∀ l, eval (wOf pt) (Rsp.den l) ≠ 0) (l : Fin 3) :
    eval pt (rnumP T Rsp l) = eval pt (D0 Rsp) * (pOf T pt l + Rsp.F l (wOf pt)) := by
  simp only [rnumP, D0, map_add, map_mul, map_prod, eval_denP, eval_numP, SeparatedResponse.F, pOf]
  rw [mul_add, ← Finset.mul_prod_erase Finset.univ (fun l' => eval (wOf pt) (Rsp.den l')) (Finset.mem_univ l)]
  field_simp [hden l]

theorem F3R_map {R S : Type*} [CommRing R] [Field S] (f : R →+* S) :
    (F3R (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) R).map f = F3 listOf := by
  ext a i; simp only [Matrix.map_apply, F3R, F3]; split_ifs <;> simp

theorem XcR_map {R S : Type*} [CommRing R] [Field S] (f : R →+* S) (r : Fin 3 → R) :
    (XcR r).map f = Xc (fun l => f (r l)) := by
  rw [Xc_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [XcR]

theorem Xc_smul {K : Type*} [Field K] (c : K) (r : Fin 3 → K) : Xc (c • r) = c • Xc r := by
  ext i j; simp [Xc, Finset.mul_sum, mul_assoc]

/-- **`Dpoly` vanishes at a good complex point** -/
theorem Dpoly_map_zero (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)
    {J₀ : Finset (Idx m₁ m₂ m₃)} (hJ₀ : AvoidsRep hn J₀) (hcard : J₀.card = twoK T)
    (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ)
    (hA : (blkA J₀ (Nm T hn 0 (wOf pt) 0)).det ≠ 0) {q₃ : MvPolynomial (Fin 3) ℂ} (hq₃ : q₃ ≠ 0)
    (hline : ∀ p₃, eval p₃ q₃ ≠ 0 →
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (wOf pt) +
            contract (Jform (F := ℂ)) (eOf p₃)))) =
        Submodule.span ℂ {fun l => p₃ l + Rsp.F l (wOf pt)})
    (hden : ∀ l, eval (wOf pt) (Rsp.den l) ≠ 0)
    (J : Finset (Idx m₁ m₂ m₃)) (hrank : (Mmat T 0 (wOf pt) (pOf T pt)).rank = J.card) (hJ2 : 2 ≤ J.card)
    (hdet : ((Mmat T 0 (wOf pt) (pOf T pt)).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0)
    (hr : (pOf T pt + fun l => Rsp.F l (wOf pt)) ≠ 0) :
    MvPolynomial.map (eval pt) (Dpoly T Rsp J) = 0 := by
  set w := wOf pt
  set p := pOf T pt
  set F' : Fin 3 → ℂ := fun l => Rsp.F l w
  have hker := kerU_iff hJ₀ hcard (wOf_mem pt) hA F' hq₃ hline
  have hK := hK_of T hn hker p hr
  have hI := hI_of T hn hker p hr
  have hrn : (fun l => eval pt (rnumP T Rsp l)) = eval pt (D0 Rsp) • (p + F') := by
    funext l; rw [eval_rnum T Rsp pt hden l]; rfl
  apply MvPolynomial.funext
  intro z
  rw [MvPolynomial.eval_map, map_zero]
  set φ := MvPolynomial.eval₂Hom (eval pt) z
  change φ (Dpoly T Rsp J) = 0
  rw [Dpoly, map_sub, map_mul, map_mul, map_pow, map_pow, RingHom.map_det]
  have e1 : (RingHom.mapMatrix φ) ((X 1 : MvPolynomial (Fin 2) (Rvt m₁ m₂ m₃)) •
      ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).map C -
      (X 0 : MvPolynomial (Fin 2) (Rvt m₁ m₂ m₃)) •
        ((RbM T Rsp).submatrix (Subtype.val : J → _) Subtype.val).map C) =
      z 1 • (Mmat T 0 w p).submatrix (Subtype.val : J → _) Subtype.val -
        (z 0 * eval pt (D0 Rsp)) • (Jr listOf (p + F')).submatrix
          (Subtype.val : J → _) Subtype.val := by
    have hM : (MbM T).map (eval pt) = Mmat T 0 w p := eval_Mbar T hn pt
    have hR : (RbM T Rsp).map (eval pt) = eval pt (D0 Rsp) • (Jr listOf (p + F')) := by
      rw [RbM, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, F3R_map, XcR_map, hrn, Xc_smul,
        Matrix.mul_smul, Matrix.smul_mul]
      rfl
    ext a b
    have ha := congrFun (congrFun hM a.1) b.1
    have hb := congrFun (congrFun hR a.1) b.1
    simp only [Matrix.map_apply] at ha hb
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.submatrix_apply, map_sub, map_mul, φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    rw [ha, hb]; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [e1, pencil_det listOf _ J hrank hJ2 hdet _ hr hK hI]
  have e2 : φ (C ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det) =
      ((Mmat T 0 w p).submatrix (Subtype.val : J → _) Subtype.val).det := by
    simp only [φ, MvPolynomial.eval₂Hom_C, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, MvPolynomial.eval₂Hom_C]
    exact congrFun (congrFun (eval_Mbar T hn pt) a.1) b.1
  rw [e2]
  simp only [φ, map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
  ring

end S3.G16
