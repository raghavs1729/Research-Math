import P.Claim4.R1Alg
import P.Grid.GridZero
import P.Claim4.ConstRank

/-!
# (R1): the universal grid matrices and their specializations

Over `A = (ℂ[c])[T]` (`c` the coefficients `SecVar` of the base and direction inputs):
* `arcMat`: the arc polynomials of the basis inputs (columns), `arcMat_sum` (linearity);
* `univB`, `univD`: the universal `𝖬_x(T)` and `𝖬_{y_{j,k}}(T)`; `univB_spec`, `univD_spec`: specializing `c`
  gives the grid block's matrices of `baseIn c`, `dirIn c`;
* `gridTensor_spec`: under any ring homomorphism `ψT : ℂ[T] → F` to a field (`t = ψT T ≠ 0`),
  `Σ_u y_u ψT(𝒯(T)_{uvw}) = t^{s_v} (ι_{t^s y} τ_{t^Q})_{vw} t^{s_w}` (`𝒯 = Δ τ_{T^Q} Δ` at a point);
* `arcMat_eval_one`, `arcMat_surj_one`: at `T = 1` the arc values `arcMat(1) c` are the grid block's `Vz(…)(1)`, onto
  (`Grid.surj0_trio`, frequency `0`); `arcMat_surj_map`: hence onto after any injective `ψT : ℂ[T] → F`.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q))

/-- the arc polynomials of the basis inputs -/
def arcMat : Matrix (Idx m₁ m₂ m₃) (InVar Q R X0) ℂ[X] := fun u i =>
  T.arcPoly Q (inputsOf Q R X0 (fun i' => if i = i' then 1 else 0) (listOf u)) u

/-- `c ↦ arcPoly (inputsOf c) u` as a linear map -/
def arcL (u : Idx m₁ m₂ m₃) : (InVar Q R X0 → ℂ) →ₗ[ℂ] ℂ[X] where
  toFun c := T.arcPoly Q (inputsOf Q R X0 c (listOf u)) u
  map_add' c c' := by
    rw [show inputsOf Q R X0 (c + c') = inputsOf Q R X0 c + inputsOf Q R X0 c' from
      map_add (inputsL Q R X0) c c']
    exact T.arcPoly_add Q _ _ u
  map_smul' a c := by
    rw [show inputsOf Q R X0 (a • c) = a • inputsOf Q R X0 c from map_smul (inputsL Q R X0) a c,
      RingHom.id_apply, Polynomial.smul_eq_C_mul]
    exact T.arcPoly_smul Q a _ u

theorem arcMat_sum (c : InVar Q R X0 → ℂ) (u : Idx m₁ m₂ m₃) :
    ∑ i, Polynomial.C (c i) * T.arcMat Q R X0 u i = T.arcPoly Q (inputsOf Q R X0 c (listOf u)) u := by
  have h := LinearMap.pi_apply_eq_sum_univ (T.arcL Q R X0 u) c
  rw [show T.arcL Q R X0 u c = T.arcPoly Q (inputsOf Q R X0 c (listOf u)) u from rfl] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.smul_eq_C_mul]; rfl

/-! ### the universal matrices -/

variable (N : ℕ)

/-- the universal ring -/
abbrev UA := (MvPolynomial (SecVar Q R X0 N) ℂ)[X]

/-- the universal arc polynomials of the base input -/
def univArc (u : Idx m₁ m₂ m₃) : UA Q R X0 N :=
  ∑ i, Polynomial.C (MvPolynomial.X (Sum.inl i)) * (T.arcMat Q R X0 u i).map MvPolynomial.C

/-- the universal arc polynomials of the direction input `(j, k)` on list `lj j` -/
def univDirArc (lj : Fin N → Fin 3) (j : Fin N) (k : Fin 2) (u : Idx m₁ m₂ m₃) : UA Q R X0 N :=
  if listOf u = lj j then
    ∑ i, Polynomial.C (MvPolynomial.X (Sum.inr (j, k, i))) * (T.arcMat Q R X0 u i).map MvPolynomial.C
  else 0

/-- the tensor over the universal ring -/
def univTensor : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → UA Q R X0 N :=
  fun u v w => (T.gridTensor Q u v w).map MvPolynomial.C

/-- **the universal base matrix** -/
def univB : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (UA Q R X0 N) := contr (T.univTensor Q R X0 N) (T.univArc Q R X0 N)

/-- **the universal direction matrices** -/
def univD (lj : Fin N → Fin 3) (j : Fin N) (k : Fin 2) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (UA Q R X0 N) :=
  contr (T.univTensor Q R X0 N) (T.univDirArc Q R X0 N lj j k)

theorem specC_mapC (c : SecVar Q R X0 N → ℂ) (p : ℂ[X]) : specC c (p.map MvPolynomial.C) = p := by
  rw [specC, coe_mapRingHom, Polynomial.map_map]
  have : (MvPolynomial.eval c).comp (MvPolynomial.C : ℂ →+* MvPolynomial (SecVar Q R X0 N) ℂ) = RingHom.id ℂ := by
    ext; simp
  rw [this, Polynomial.map_id]

theorem specC_CX (c : SecVar Q R X0 N → ℂ) (s : SecVar Q R X0 N) :
    specC c (Polynomial.C (MvPolynomial.X s)) = Polynomial.C (c s) := by
  simp [specC]

theorem specC_univArc (c : SecVar Q R X0 N → ℂ) (u : Idx m₁ m₂ m₃) :
    specC c (T.univArc Q R X0 N u) = T.inputVec Q (baseIn Q R X0 c) (fun _ => True) u := by
  simp only [univArc, map_sum, map_mul, specC_mapC, specC_CX]
  have h := T.arcMat_sum Q R X0 (c ∘ Sum.inl) u
  simp only [Function.comp_apply] at h
  rw [h]
  simp [inputVec, baseIn]

theorem specC_univDirArc (lj : Fin N → Fin 3) (c : SecVar Q R X0 N → ℂ) (j : Fin N) (k : Fin 2)
    (u : Idx m₁ m₂ m₃) :
    specC c (T.univDirArc Q R X0 N lj j k u) =
      T.inputVec Q (fun _ => dirIn Q R X0 lj c j k) (fun l' => l' = lj j) u := by
  simp only [univDirArc, inputVec]
  split_ifs with h
  · simp only [map_sum, map_mul, specC_mapC, specC_CX]
    rw [T.arcMat_sum Q R X0 (fun i => c (Sum.inr (j, k, i))) u, h]
    rfl
  · rw [map_zero]

theorem specC_univTensor (c : SecVar Q R X0 N → ℂ) (u v w : Idx m₁ m₂ m₃) :
    specC c (T.univTensor Q R X0 N u v w) = T.gridTensor Q u v w := specC_mapC Q R X0 N c _

/-- **the universal base matrix specializes to `𝖬_{baseIn c}(T)`** -/
theorem univB_spec (c : SecVar Q R X0 N → ℂ) :
    (T.univB Q R X0 N).map (specC c) = T.gridMat Q (baseIn Q R X0 c) := by
  rw [univB, contr_map]
  simp only [specC_univTensor, specC_univArc]
  rfl

/-- **the universal direction matrices specialize to `𝖬_{dirIn c j k}(T)` on list `lj j`** -/
theorem univD_spec (lj : Fin N → Fin 3) (c : SecVar Q R X0 N → ℂ) (j : Fin N) (k : Fin 2) :
    (T.univD Q R X0 N lj j k).map (specC c) = T.gridMatOn Q (lj j) (dirIn Q R X0 lj c j k) := by
  rw [univD, contr_map]
  simp only [specC_univTensor, specC_univDirArc]
  rfl

/-! ### specialization to a field point -/

/-- **`𝒯(T)` at a point of a field**: `Σ_u y_u ψT(𝒯_{uvw}) = t^{s_v} (ι_{t^s y} τ_{t^Q})_{vw} t^{s_w}` -/
theorem gridTensor_spec {F : Type*} [Field F] (ψT : ℂ[X] →+* F) (ok : T.GridOK Q) (ht : ψT X ≠ 0)
    (y : Idx m₁ m₂ m₃ → F) (v w : Idx m₁ m₂ m₃) :
    ∑ u, y u * ψT (T.gridTensor Q u v w) =
      (ψT X) ^ T.shiftOf Q v * (contract (T.tauZ ((ψT X) ^ Q)) (fun u => (ψT X) ^ T.shiftOf Q u * y u) v w *
        (ψT X) ^ T.shiftOf Q w) := by
  simp only [contract, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [T.gridTensor_eq Q u v w, tauZ_eq_J]
  by_cases hJ : (Jform u v w : ℂ) = 0
  · have hJ' : (Jform u v w : F) = 0 := by
      rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
        simp_all [Jform, altExtend]
    rw [hJ, hJ']; simp
  have hnn := T.tenExp_nonneg Q ok u v w hJ
  have hJK : ψT (Polynomial.C (Jform u v w : ℂ)) = (Jform u v w : F) := by
    rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
      simp [Jform, altExtend]
  rw [map_mul, map_pow, hJK, ← zpow_natCast, Int.toNat_of_nonneg hnn, tenExp]
  rw [show ((ψT X) ^ Q) ^ (-(Grid.Ks T u v w)) = (ψT X) ^ (-((Q : ℤ) * Grid.Ks T u v w)) by
    rw [← zpow_natCast, ← _root_.zpow_mul]; ring_nf]
  rw [zpow_sub₀ ht, zpow_add₀ ht, zpow_add₀ ht, _root_.zpow_neg]
  field_simp

/-- **the universal base matrix at a field point** -/
theorem univB_map {F : Type*} [Field F] (ψ : UA Q R X0 N →+* F) (ok : T.GridOK Q)
    (ht : ψ X ≠ 0) :
    (T.univB Q R X0 N).map ψ =
      diagonal (fun v => (ψ X) ^ T.shiftOf Q v) *
        contract (T.tauZ ((ψ X) ^ Q)) (fun u => (ψ X) ^ T.shiftOf Q u * ψ (T.univArc Q R X0 N u)) *
      diagonal (fun v => (ψ X) ^ T.shiftOf Q v) := by
  set ψT : ℂ[X] →+* F := ψ.comp (Polynomial.mapRingHom MvPolynomial.C)
  have hX : ψT X = ψ X := by simp [ψT]
  ext v w
  rw [Matrix.map_apply, univB, contr, map_sum, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have := T.gridTensor_spec Q ψT ok (by rw [hX]; exact ht) (fun u => ψ (T.univArc Q R X0 N u)) v w
  rw [hX] at this
  rw [mul_assoc, ← this]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul]; rfl

/-- **the universal direction matrices at a field point** -/
theorem univD_map {F : Type*} [Field F] (ψ : UA Q R X0 N →+* F) (ok : T.GridOK Q) (ht : ψ X ≠ 0)
    (lj : Fin N → Fin 3) (j : Fin N) (k : Fin 2) :
    (T.univD Q R X0 N lj j k).map ψ =
      diagonal (fun v => (ψ X) ^ T.shiftOf Q v) *
        contract (T.tauZ ((ψ X) ^ Q)) (fun u => (ψ X) ^ T.shiftOf Q u * ψ (T.univDirArc Q R X0 N lj j k u)) *
      diagonal (fun v => (ψ X) ^ T.shiftOf Q v) := by
  set ψT : ℂ[X] →+* F := ψ.comp (Polynomial.mapRingHom MvPolynomial.C)
  have hX : ψT X = ψ X := by simp [ψT]
  ext v w
  rw [Matrix.map_apply, univD, contr, map_sum, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have := T.gridTensor_spec Q ψT ok (by rw [hX]; exact ht) (fun u => ψ (T.univDirArc Q R X0 N lj j k u)) v w
  rw [hX] at this
  rw [mul_assoc, ← this]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul]; rfl

/-! ### the arc values at `T = 1` are onto -/

theorem arcMat_eval_one (c : InVar Q R X0 → ℂ) (u : Idx m₁ m₂ m₃) :
    ((T.arcMat Q R X0).map (Polynomial.eval 1) *ᵥ c) u =
      Grid.Vz T Q (fun l v => Grid.coefL Q v (inputsOf Q R X0 c l)) 1 u := by
  have h := congrArg (Polynomial.eval 1) (T.arcMat_sum Q R X0 c u)
  rw [Polynomial.eval_finsetSum] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [show ∑ i, (T.arcMat Q R X0 u i).eval 1 * c i = ∑ i, c i * (T.arcMat Q R X0 u i).eval 1 from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, h]
  simp only [arcPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one, Grid.Vz, _root_.one_zpow, ← digs_eq_repsOf]
  exact Finset.sum_congr rfl fun d _ => (coefL_intCast Q _ d).symm

theorem det_map_eval {p : Type*} [Fintype p] [DecidableEq p] (M : Matrix p p ℂ[X]) (a : ℂ) :
    (M.map (Polynomial.eval a)).det = Polynomial.eval a M.det := by
  have := (RingHom.map_det (Polynomial.evalRingHom a) M).symm
  simpa using this

/-- a matrix whose rank is the number of its rows is onto -/
theorem mulVec_surj_of_rank {F : Type*} [Field F] {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    (A : Matrix p q F) (h : Fintype.card p ≤ A.rank) (t : p → F) : ∃ v, A *ᵥ v = t := by
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card]
    exact le_antisymm ((Matrix.rank_le_card_height A)) h
  obtain ⟨v, hv⟩ := (LinearMap.range_eq_top.1 htop) t
  exact ⟨v, hv⟩

theorem rank_of_mulVec_surj {F : Type*} [Field F] {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    (A : Matrix p q F) (h : ∀ t : p → F, ∃ v, A *ᵥ v = t) : A.rank = Fintype.card p := by
  rw [← Matrix.finrank_range_mulVecLin]
  have : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.2 fun t => by
    obtain ⟨v, hv⟩ := h t; exact ⟨v, hv⟩
  rw [this, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- **after an injective `ψT : ℂ[T] → F`, the arc polynomials are onto** (given surjectivity at `T = 1`) -/
theorem arcMat_surj_map {F : Type*} [Field F] (ψT : ℂ[X] →+* F) (hinj : Function.Injective ψT)
    (hone : ∀ t : Idx m₁ m₂ m₃ → ℂ, ∃ c, (T.arcMat Q R X0).map (Polynomial.eval 1) *ᵥ c = t)
    (t : Idx m₁ m₂ m₃ → F) : ∃ v, (T.arcMat Q R X0).map ψT *ᵥ v = t := by
  classical
  have hr := rank_of_mulVec_surj _ hone
  obtain ⟨r, c, hdet⟩ := Circle.GenRank.exists_submatrix_det_ne_zero ((T.arcMat Q R X0).map (Polynomial.eval 1))
  have hp : ((T.arcMat Q R X0).submatrix r c).det ≠ 0 := by
    intro h0; apply hdet
    rw [show ((T.arcMat Q R X0).map (Polynomial.eval 1)).submatrix r c =
      ((T.arcMat Q R X0).submatrix r c).map (Polynomial.eval 1) from rfl,
      show (((T.arcMat Q R X0).submatrix r c).map (Polynomial.eval 1)).det =
        Polynomial.eval 1 ((T.arcMat Q R X0).submatrix r c).det from det_map_eval _ _, h0,
      Polynomial.eval_zero]
  refine mulVec_surj_of_rank _ ?_ t
  rw [← hr]
  refine Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c ?_
  rw [show ((T.arcMat Q R X0).map ψT).submatrix r c = ((T.arcMat Q R X0).submatrix r c).map ψT from rfl,
    show (((T.arcMat Q R X0).submatrix r c).map ψT).det = ψT ((T.arcMat Q R X0).submatrix r c).det from
      (RingHom.map_det ψT _).symm]
  exact (map_ne_zero_iff ψT hinj).2 hp

end Trio

end Circle
