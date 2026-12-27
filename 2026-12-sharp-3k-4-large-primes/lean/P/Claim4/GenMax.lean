import P.Claim4.GenRank
import P.Claim4.LeafCore
import P.Claim4.Refined
import Mathlib.Algebra.CharP.Algebra

/-!
# The generic point is a maximal point of both families

Over `K = ℂ(x)` (`KE`): `ι_{genE4} S|_E` has maximal rank among all `ι_v S|_E`, `v ∈ E(K)` (`isMax_famE`), and
`ι_{genE4} S + ι_{genPt} J` has maximal rank among all `ι_v S + ι_w J`, `v ∈ E(K)`, `w ∈ D(K)`
(`isMax_simFamily`). These are the hypotheses `hmaxE`, `hmaxG` of `Trio.bE_le_gNum`.

Proof: both ranks are ranks of matrices linear in a point `y ∈ K^Idx`
(`fE y = (S(πy, πe_i, πe_j))`, `fG y = (S(πy, e_i, e_j) + J(y, e_i, e_j))`, `π` the projection onto `E` subtracting
list means, `π genPt = genE4`), with complex coefficients, so `rank_lin_le` applies. A point `(v, w)` is reached by
`y = w + (v − π w)`: `π y = v` and `J(y, ·, ·) = J(w, ·, ·)` because `J` vanishes on `E`.
-/

open Module Matrix Claim4 CommutingOps

noncomputable section

namespace Circle

instance genField_charZero {σ : Type*} : CharZero (GenField σ ℂ) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (GenField σ ℂ)).injective

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

/-- the coordinates of the list of `v` -/
abbrev sameList (v : Idx m₁ m₂ m₃) : Finset (Idx m₁ m₂ m₃) :=
  Finset.univ.filter (fun w => listOf w = listOf v)

/-- the projection onto `E` subtracting list means -/
def projE4 : (Idx m₁ m₂ m₃ → F) →ₗ[F] (Idx m₁ m₂ m₃ → F) where
  toFun y v := y v - (∑ w ∈ sameList v, y w) / ((sameList v).card : F)
  map_add' y z := by
    funext v; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c y := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

theorem projE_apply (y : Idx m₁ m₂ m₃ → F) (v : Idx m₁ m₂ m₃) :
    projE4 y v = y v - (∑ w ∈ sameList v, y w) / ((sameList v).card : F) := rfl

theorem genE4_eq_projE : (genE4 : Idx m₁ m₂ m₃ → GenField (Idx m₁ m₂ m₃) ℂ) = projE4 genPt := rfl

theorem projE_mem [CharZero F] (y : Idx m₁ m₂ m₃ → F) : projE4 y ∈ (zeroSum : Submodule F _) := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
  intro l
  rw [listSum_apply]
  simp only [projE_apply]
  rw [Finset.sum_sub_distrib]
  set S := Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)
  have h1 : ∀ v ∈ S, (∑ w ∈ sameList v, y w) / ((sameList v).card : F) =
      (∑ w ∈ S, y w) / (S.card : F) := by
    intro v hv
    simp only [sameList, (Finset.mem_filter.1 hv).2]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.1 hS]; simp
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hS), sub_self]

theorem projE_of_mem {v : Idx m₁ m₂ m₃ → F} (hv : v ∈ (zeroSum : Submodule F _)) : projE4 v = v := by
  funext a
  rw [projE_apply]
  have : ∑ w ∈ sameList a, v w = listSum (listOf a) v := rfl
  rw [this, listSum_eq_zero_of_mem hv, zero_div, sub_zero]

theorem projE_map {F' : Type*} [Field F'] (φ : F →+* F') (y : Idx m₁ m₂ m₃ → F) :
    projE4 (fun v => φ (y v)) = fun v => φ (projE4 y v) := by
  funext v
  simp only [projE_apply, map_sub, map_div₀, map_sum, map_natCast]

theorem altExtend_map {F' : Type*} [Field F'] (φ : F →+* F') (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (a b c : Idx m₁ m₂ m₃) : φ (altExtend g a b c) = altExtend (fun i j k => φ (g i j k)) a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;> simp [altExtend]

theorem tri_map {F' : Type*} [Field F'] (φ : F →+* F') (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F)
    (ξ u v : Idx m₁ m₂ m₃ → F) :
    φ (tri τ ξ u v) = tri (fun a b c => φ (τ a b c)) (fun a => φ (ξ a)) (fun a => φ (u a))
      (fun a => φ (v a)) := by
  rw [tri_apply', tri_apply']
  simp only [map_sum, map_mul]

theorem single_map {F' : Type*} [Field F'] (φ : F →+* F') (d : Idx m₁ m₂ m₃) :
    (fun a => φ ((Pi.single d (1 : F) : Idx m₁ m₂ m₃ → F) a)) = (Pi.single d (1 : F') : Idx m₁ m₂ m₃ → F') := by
  funext a
  by_cases h : a = d
  · subst h; simp
  · simp [h]

namespace Trio

variable (T : Trio m₁ m₂ m₃)

theorem Sexp_map {K : Type*} [Field K] [Algebra ℂ K] [Algebra ℝ K] [IsScalarTower ℝ ℂ K] :
    (fun a b c => algebraMap ℂ K (T.Sexp (F := ℂ) a b c)) = T.Sexp (F := K) := by
  funext a b c
  rw [Sexp, Sexp, altExtend_map]
  congr 1
  funext i j k
  exact (IsScalarTower.algebraMap_apply ℝ ℂ K _).symm

end Trio

theorem Jform_map {K : Type*} [Field K] (φ : F →+* K) :
    (fun a b c => φ (Jform (F := F) a b c)) = (Jform (F := K) : Idx m₁ m₂ m₃ → _ → _ → K) := by
  funext a b c
  rw [Jform, Jform, altExtend_map]
  simp

/-- rank of a restricted form through a projection onto the subspace -/
theorem finrank_range_compl₁₂ {D : Type*} [AddCommGroup D] [Module F D] [FiniteDimensional F D]
    (B : D →ₗ[F] D →ₗ[F] F) (W : Submodule F D) (π : D →ₗ[F] D) (hπ : ∀ y, π y ∈ W)
    (hπW : ∀ w ∈ W, π w = w) :
    finrank F (LinearMap.range (B.compl₁₂ π π)) = finrank F (LinearMap.range (B.domRestrict₁₂ W W)) := by
  let π' : D →ₗ[F] W := π.codRestrict W hπ
  have hs : Function.Surjective π' := fun w => ⟨w, Subtype.ext (hπW w w.2)⟩
  have hfac : B.compl₁₂ π π = π'.dualMap ∘ₗ (B.domRestrict₁₂ W W) ∘ₗ π' :=
    LinearMap.ext fun a => LinearMap.ext fun b => rfl
  rw [hfac, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hs)]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (LinearMap.dualMap_injective_of_surjective hs) _)).symm

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- the matrix of the `b_E` family at `y` (through `π`) -/
def fE [Algebra ℝ F] (y : Idx m₁ m₂ m₃ → F) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F :=
  Matrix.of fun i j => tri (T.Sexp (F := F)) (projE4 y) (projE4 (Pi.single i 1)) (projE4 (Pi.single j 1))

/-- the matrix of the simultaneous family at `y` -/
def fG [Algebra ℝ F] (y : Idx m₁ m₂ m₃ → F) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F :=
  Matrix.of fun i j => tri (T.Sexp (F := F)) (projE4 y) (Pi.single i 1) (Pi.single j 1) +
    tri Jform y (Pi.single i 1) (Pi.single j 1)

theorem fE_sum [Algebra ℝ F] (y : Idx m₁ m₂ m₃ → F) : T.fE y = ∑ d, y d • T.fE (Pi.single d 1) := by
  ext i j
  conv_lhs => rw [← (Pi.basisFun F (Idx m₁ m₂ m₃)).sum_repr y]
  simp only [fE, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, Pi.basisFun_repr, Pi.basisFun_apply]

theorem fG_sum [Algebra ℝ F] (y : Idx m₁ m₂ m₃ → F) : T.fG y = ∑ d, y d • T.fG (Pi.single d 1) := by
  ext i j
  conv_lhs => rw [← (Pi.basisFun F (Idx m₁ m₂ m₃)).sum_repr y]
  simp only [fG, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul,
    Finset.sum_add_distrib, mul_add]

variable {K : Type*} [Field K] [Algebra ℂ K] [Algebra ℝ K] [IsScalarTower ℝ ℂ K]

theorem fE_single_map (d : Idx m₁ m₂ m₃) :
    T.fE (F := K) (Pi.single d 1) = (T.fE (F := ℂ) (Pi.single d 1)).map (algebraMap ℂ K) := by
  ext i j
  simp only [fE, Matrix.of_apply, Matrix.map_apply, tri_map, T.Sexp_map, ← projE_map, single_map]

theorem fG_single_map (d : Idx m₁ m₂ m₃) :
    T.fG (F := K) (Pi.single d 1) = (T.fG (F := ℂ) (Pi.single d 1)).map (algebraMap ℂ K) := by
  ext i j
  simp only [fG, Matrix.of_apply, Matrix.map_apply, map_add, tri_map, T.Sexp_map, Jform_map, ← projE_map,
    single_map]

omit [Algebra ℂ K] [Algebra ℝ K] [IsScalarTower ℝ ℂ K] in
theorem tri_Jform_zeroSum_left {e : Idx m₁ m₂ m₃ → K} (he : e ∈ (zeroSum : Submodule K _))
    (a b : Idx m₁ m₂ m₃ → K) : tri (Jform (F := K)) e a b = 0 := by
  rw [tri_apply, contract_Jform_zeroSum he, Matrix.zero_mulVec, dotProduct_zero]

omit [Algebra ℂ K] [IsScalarTower ℝ ℂ K] in
theorem rank_fE_of_mem [CharZero K] (v : ESp K m₁ m₂ m₃) :
    (T.fE (v : Idx m₁ m₂ m₃ → K)).rank = finrank K (LinearMap.range (T.famE v)) := by
  have h : T.fE (v : Idx m₁ m₂ m₃ → K) =
      altGram ((tri (T.Sexp (F := K)) (v : Idx m₁ m₂ m₃ → K)).compl₁₂ projE4 projE4)
        (Pi.basisFun K (Idx m₁ m₂ m₃)) := by
    ext i j
    simp only [fE, altGram, Matrix.of_apply, Pi.basisFun_apply, LinearMap.compl₁₂_apply, projE_of_mem v.2]
  have h2 : T.famE v = (tri (T.Sexp (F := K)) (v : Idx m₁ m₂ m₃ → K)).domRestrict₁₂ zeroSum zeroSum :=
    LinearMap.ext fun a => LinearMap.ext fun b => rfl
  rw [h, rank_altGram_basis, h2]
  exact finrank_range_compl₁₂ (tri (T.Sexp (F := K)) (v : Idx m₁ m₂ m₃ → K)) zeroSum projE4 projE_mem
    (fun w hw => projE_of_mem hw)

omit [Algebra ℂ K] [IsScalarTower ℝ ℂ K] in
theorem fG_eq [CharZero K] (v : ESp K m₁ m₂ m₃) (w : Idx m₁ m₂ m₃ → K) :
    T.fG (w + ((v : Idx m₁ m₂ m₃ → K) - projE4 w)) =
      altGram (T.simFamily (v, w)) (Pi.basisFun K (Idx m₁ m₂ m₃)) := by
  have hp : projE4 (w + ((v : Idx m₁ m₂ m₃ → K) - projE4 w)) = v := by
    rw [map_add, map_sub, projE_of_mem v.2, projE_of_mem (projE_mem w)]; abel
  have hJ : ∀ a b, tri (Jform (F := K)) ((v : Idx m₁ m₂ m₃ → K) - projE4 w) a b = 0 :=
    tri_Jform_zeroSum_left (Submodule.sub_mem _ v.2 (projE_mem w))
  ext i j
  simp only [fG, altGram, Matrix.of_apply, Pi.basisFun_apply, simFamily_apply, hp, map_add,
    LinearMap.add_apply, hJ, add_zero]

theorem rank_fE_le (y : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) :
    (T.fE y).rank ≤ (T.fE (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank := by
  have h : ∀ z : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃,
      T.fE z = ∑ d, z d • (T.fE (F := ℂ) (Pi.single d 1)).map (algebraMap ℂ (KE m₁ m₂ m₃)) := by
    intro z; rw [T.fE_sum]; exact Finset.sum_congr rfl fun d _ => by rw [T.fE_single_map]
  rw [h, h]
  exact GenRank.rank_lin_le _ y

theorem rank_fG_le (y : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) :
    (T.fG y).rank ≤ (T.fG (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank := by
  have h : ∀ z : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃,
      T.fG z = ∑ d, z d • (T.fG (F := ℂ) (Pi.single d 1)).map (algebraMap ℂ (KE m₁ m₂ m₃)) := by
    intro z; rw [T.fG_sum]; exact Finset.sum_congr rfl fun d _ => by rw [T.fG_single_map]
  rw [h, h]
  exact GenRank.rank_lin_le _ y

/-- `ι_{genE4} S|_E` has maximal rank -/
theorem isMax_famE : IsMaxPoint (T.famE (F := KE m₁ m₂ m₃)) xE := by
  intro ξ
  rw [← rank_fE_of_mem, ← rank_fE_of_mem]
  have h : T.fE (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) = T.fE ((xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃) :
      Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) := by
    unfold fE; rw [projE_of_mem (xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃).2]; rfl
  rw [← h]
  exact T.rank_fE_le _

/-- `ι_{genE4} S + ι_{genPt} J` has maximal rank -/
theorem isMax_simFamily :
    IsMaxPoint (T.simFamily (F := KE m₁ m₂ m₃)) (xE, (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) := by
  rintro ⟨v, w⟩
  rw [← rank_altGram_basis _ (Pi.basisFun _ _), ← rank_altGram_basis _ (Pi.basisFun _ _), ← fG_eq,
    ← fG_eq]
  have h : (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) +
      (((xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃) : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) - projE4 genPt) = genPt := by
    rw [show ((xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃) : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) = projE4 genPt from rfl,
      sub_self, add_zero]
  rw [h]
  exact T.rank_fG_le _

end Trio

end Circle
