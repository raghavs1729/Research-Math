import P.S3.PolarBExp
import P.S3.Principal
import P.Claim4.GLeBProof

/-!
# S3/PolarBRank — `rank ω = rank M̄`, and a principal block `J` nonsingular for both

The source (w2-a6.tex, proof of `lem:w2-polar`(b)) uses that the reduction `M(0,v,p)` of `s⁻¹ ι_x τ_z` has the
generic rank `2r` of `ι_x τ_z` (Lemma `w2-response` with `eq:rk`). In the tree this is the named input
`Trio.ScalarTest` (rank of `M₀ = ι_{x} S + ι_p J` at the generic point of `E × D` is at least the generic rank).

* `Mbar_map_phi`: `M̄` specializes to `M₀` under `v ↦ x_E`, `t_l ↦ u_l(b·x_E + p)` (`contract_Sexp`);
* `rank_M0_le`: `rank M₀ ≤ rank_{ℂ(v,t)} M̄`;
* **`exists_J`**: there is `J` with `|J| = rank ω` (over `ℂ(s,v,t)`), `det M̄_J ≠ 0`, `det ω_J ≠ 0`.
-/

open MvPolynomial Circle Matrix

noncomputable section

namespace S3.PB

open PV PII PI

variable {m₁ m₂ m₃ : ℕ}

local notation "Ks" => Kst m₁ m₂ m₃
local notation "Kv" => Kvt m₁ m₂ m₃

/-- `M̄` over `ℂ(v,t)` -/
def MbK (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Kv :=
  fun a b => algebraMap _ Kv (Mbar T a b)

theorem Mbar_skew (T : Trio m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) : Mbar T b a = -Mbar T a b := by
  have hJ : ∀ u, (Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u b a = -Jform u a b := fun u => by
    rcases u with i | i | i <;> rcases a with j | j | j <;> rcases b with k | k | k <;> simp [Jform, altExtend]
  have hS : ∀ u, T.Sneg (F := ℂ) u b a = -T.Sneg (F := ℂ) u a b := fun u => by
    rcases u with i | i | i <;> rcases a with j | j | j <;> rcases b with k | k | k <;> simp [Trio.Sneg, altExtend]
  simp only [Mbar, hJ, hS, map_neg, mul_neg, ← neg_add, Finset.sum_neg_distrib]

theorem MbK_skew (T : Trio m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) : MbK T b a = -MbK T a b := by
  simp only [MbK, Mbar_skew T a b, map_neg]

/-! ## the specialization to the generic point of `E × D` -/

/-- the vector `b·x_E + p` -/
def wE (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃ := fun u =>
  algebraMap ℝ (KE m₁ m₂ m₃) (T.startOf u) * genE4 u + genPt u

/-- `v ↦ x_E`, `t_l ↦ u_l(b·x_E + p)` -/
def phiE (T : Trio m₁ m₂ m₃) : Rvt m₁ m₂ m₃ →ₐ[ℂ] KE m₁ m₂ m₃ :=
  aeval fun o => match o with
    | Sum.inl a => genE4 a
    | Sum.inr l => listSum l (wE T)

theorem phiE_piV (T : Trio m₁ m₂ m₃) (u : Idx m₁ m₂ m₃) : phiE T (piV u) = genE4 u := by
  have h0 : ∀ l, listSum l (genE4 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) = 0 := fun l => by
    have := genE4_mem (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at this
    exact this l
  rw [piV, red0_polarSubE]
  simp only [map_sub, map_mul, map_sum, phiE, aeval_X, aeval_C]
  have := h0 (listOf u)
  rw [Circle.listSum_apply] at this
  rw [this, zero_mul, sub_zero]

theorem phiE_teP (T : Trio m₁ m₂ m₃) (u : Idx m₁ m₂ m₃) :
    phiE T (teP u) = listSum (listOf u) (wE T) * algebraMap ℂ (KE m₁ m₂ m₃) (eVec (listOf u) u) := by
  simp [teP, phiE]

theorem map_C_altE {F : Type*} [Field F] [Algebra ℂ F] (u a b : Idx m₁ m₂ m₃) :
    algebraMap ℂ F ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a b) = (Jform : Idx m₁ m₂ m₃ → _ → _ → F) u a b := by
  rw [Jform, Jform, map_altExtend]; simp

theorem map_C_Sneg {F : Type*} [Field F] [Algebra ℝ F] [Algebra ℂ F] [IsScalarTower ℝ ℂ F]
    (T : Trio m₁ m₂ m₃) (u a b : Idx m₁ m₂ m₃) :
    algebraMap ℂ F (T.Sneg (F := ℂ) u a b) = T.Sneg (F := F) u a b := by
  rw [Trio.Sneg, Trio.Sneg, map_altExtend]
  congr 1
  funext i j k
  rw [← IsScalarTower.algebraMap_apply]

/-- **`M̄` specializes to `M₀`** -/
theorem Mbar_map_phi (T : Trio m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    (Matrix.of fun a b => Mbar T a b).map (phiE T) =
      contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) := by
  have h0 : ∀ l, listSum l (genE4 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) = 0 := fun l => by
    have := genE4_mem (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at this
    exact this l
  ext a b
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, contract_Sexp T genE4 h0 a b]
  have hJ : contract Jform (fun u => phiE T (teP u)) a b =
      contract Jform (fun u => algebraMap ℝ (KE m₁ m₂ m₃) (T.startOf u) * genE4 u) a b +
        contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) a b := by
    have e : contract Jform (fun u => algebraMap ℝ (KE m₁ m₂ m₃) (T.startOf u) * genE4 u) a b +
        contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) a b = contract Jform (wE T) a b := by
      simp only [contract, wE, ← Finset.sum_add_distrib, add_mul]
    rw [e]
    refine contract_J_congr _ _ (fun l => ?_) a b
    rw [Circle.listSum_apply]
    obtain ⟨a₀, ha₀⟩ := hm l
    rw [Finset.sum_congr rfl fun u hu => by rw [phiE_teP, (Finset.mem_filter.1 hu).2], ← Finset.mul_sum,
      ← map_sum, sum_eVec ha₀, map_one, mul_one]
  rw [add_assoc, ← hJ]
  simp only [Mbar, map_sum, map_add, map_mul, contract, phiE_piV, aeval_C]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [show phiE T (C (T.Sneg (F := ℂ) u a b)) = algebraMap ℂ _ (T.Sneg (F := ℂ) u a b) from aeval_C _ _,
      map_C_Sneg]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [show phiE T (C ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a b)) =
      algebraMap ℂ _ ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a b) from aeval_C _ _, map_C_altE]

theorem rank_M0_le (T : Trio m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank ≤
      (MbK T).rank := by
  classical
  obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero
    (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) _ le_rfl
  refine Fuchs.le_rank_of_det_submatrix_ne_zero _ r c ?_
  have h3 : (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 +
      contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).submatrix r c =
      ((Matrix.of fun a b => Mbar T a b).submatrix r c).map (phiE T).toRingHom := by
    ext i j
    exact (congrFun (congrFun (Mbar_map_phi T hm) (r i)) (c j)).symm
  rw [h3, Fuchs.det_map_ringHom] at hrc
  have h1 : ((Matrix.of fun a b => Mbar T a b).submatrix r c).det ≠ 0 := fun h => hrc (by rw [h, map_zero])
  have h2 : (MbK T).submatrix r c = ((Matrix.of fun a b => Mbar T a b).submatrix r c).map (algebraMap _ Kv) := by
    ext i j; rfl
  rw [h2, Fuchs.det_map_ringHom]
  exact algv_ne h1

/-! ## the block `J` -/

theorem det_blk_omega (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) :
    RegRed ((omJ T J).det / svE ^ J.card) (blkA J (MbK T)).det := by
  have h := mreg_det (n := J) (A := fun a b => contract (T.tauZ (zsE : Ks)) xsE a.1 b.1 / svE)
    (B := blkA J (MbK T)) (fun a b => regRed_omega_div T a.1 b.1)
  convert h using 1
  have e : (fun a b : J => contract (T.tauZ (zsE : Ks)) xsE a.1 b.1 / svE) = (svE : Ks)⁻¹ • omJ T J := by
    ext a b; simp [omJ, div_eq_inv_mul]
  rw [e, det_smul, Fintype.card_coe, inv_pow, div_eq_inv_mul]

/-- **a principal block nonsingular for `M̄` and for `ω`, of size `rank ω`** -/
theorem exists_J (T : Trio m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l) (hsc : T.ScalarTest) :
    ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (contract (T.tauZ (zsE : Ks)) xsE).rank ∧
      (blkA J (MbK T)).det ≠ 0 ∧ (omJ T J).det ≠ 0 ∧ J.card = (MbK T).rank := by
  classical
  obtain ⟨J, hJc, hJd⟩ := exists_principal_det_ne_zero (MbK T) (MbK_skew T)
  have hω : (omJ T J).det ≠ 0 := by
    intro h0
    have := det_blk_omega T J
    rw [h0, zero_div] at this
    exact hJd (regRed_unique this PI.regRed_zero)
  -- `rank ω ≥ |J|`
  have h1 : J.card ≤ (contract (T.tauZ (zsE : Ks)) xsE).rank := by
    have e := J.equivFin
    refine le_trans (le_of_eq (Fintype.card_fin J.card).symm) ?_
    rw [Fintype.card_fin]
    refine Fuchs.le_rank_of_det_submatrix_ne_zero _ (fun i => (J.equivFin.symm i).1) (fun i => (J.equivFin.symm i).1) ?_
    have : (contract (T.tauZ (zsE : Ks)) xsE).submatrix (fun i => (J.equivFin.symm i).1)
        (fun i => (J.equivFin.symm i).1) = (omJ T J).submatrix J.equivFin.symm J.equivFin.symm := by
      ext i j; rfl
    rw [this, det_submatrix_equiv_self]
    exact hω
  -- `rank ω ≤ rank M₀ ≤ rank M̄ = |J|`
  have h2 : (contract (T.tauZ (zsE : Ks)) xsE).rank ≤ J.card := by
    rw [rank_chart, hJc]
    exact le_trans hsc (rank_M0_le T hm)
  exact ⟨J, le_antisymm h1 h2, hJd, hω, hJc⟩

end S3.PB
