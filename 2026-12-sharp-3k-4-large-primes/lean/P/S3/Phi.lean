import P.S3.Block
import P.S3.Adapted
import P.S3.LineResidual
import P.Fuchs.Specialize
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The residual in the variables `(t, v, s = t p)` and the vector `Φ` (B3.1)

Since `τ(t) = J + t τ₁(t)`, `M(t,v,p) = ι_{v + e(tp)} τ₁(t) + ι_{ep} J`. In adapted coordinates the
`J`-term lives on the representative pairs. With `N(t,v,s) = Bmᵀ ι_{v+es} τ₁(t) Bm` (entire) and a
set `J` of non-representatives, the residual of `Bmᵀ M Bm` along `J` is
`schurRes J (N(t,v,tp)) + X(p)` on the representatives (`resM_rep`). Its representative block is
`X(p + Φ(t,v,tp))` with `Φ` read off from the skew residual of `N` (`Phi`), holomorphic where the
`J`-block of `N` is nonsingular (`contDiffAt_Phi`).
-/

open Matrix Circle Fuchs

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))

/-- `N(t, v, s) = Bmᵀ ι_{v + e s} τ₁(t) Bm` -/
def Nm (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (s : Fin 3 → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  (Bm hn)ᵀ * contract (tau1 T t) (v + eOf s) * Bm hn

/-- the `J`-term in adapted coordinates -/
def Xad (p : Fin 3 → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun a b =>
  if IsRep hn a ∧ IsRep hn b then ∑ l, p l * lcF l (listOf a) (listOf b) else 0

theorem eOf_smul (c : ℂ) (p : Fin 3 → ℂ) : (eOf (c • p) : Idx m₁ m₂ m₃ → ℂ) = c • eOf p := by
  simp only [eOf, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem eOf_add (p q : Fin 3 → ℂ) : (eOf (p + q) : Idx m₁ m₂ m₃ → ℂ) = eOf p + eOf q := by
  simp only [eOf, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem adapted_M (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) :
    (Bm hn)ᵀ * Mmat T t v p * Bm hn = Nm T hn t v (t • p) + Xad hn p := by
  have hτ : contract (T.tauExp t) (eOf p) =
      contract (Jform (F := ℂ)) (eOf p) + contract (tau1 T t) (eOf (t • p)) := by
    ext a b
    simp only [contract, Matrix.add_apply, tauExp_eq, eOf_smul, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by ring
  have hX : (Bm hn)ᵀ * contract (Jform (F := ℂ)) (eOf p) * Bm hn = Xad hn p := by
    ext a b; rw [adapted_J]; rfl
  rw [Mmat, hτ, Nm, contract_add_vec, ← hX]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- `J` avoids the representatives -/
def AvoidsRep (J : Finset (Idx m₁ m₂ m₃)) : Prop := ∀ a ∈ J, ¬ IsRep hn a

theorem Xad_out {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (p : Fin 3 → ℂ) :
    ∀ a b, a ∈ J ∨ b ∈ J → Xad hn p a b = 0 := by
  intro a b h
  simp only [Xad]
  rw [ite_eq_right_iff]
  intro h'
  exfalso
  revert h'
  rintro ⟨ha, hb⟩
  rcases h with h | h
  · exact hJ a h ha
  · exact hJ b h hb

/-- the residual of the adapted `M(t, v, p)` along `J` -/
def resM (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) :=
  schurRes J ((Bm hn)ᵀ * Mmat T t v p * Bm hn)

theorem blkA_adapted_M {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (t : ℂ)
    (v : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) :
    blkA J ((Bm hn)ᵀ * Mmat T t v p * Bm hn) = blkA J (Nm T hn t v (t • p)) := by
  rw [adapted_M, blkA_add_out J _ _ (Xad_out hn hJ p)]

theorem resM_eq {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (t : ℂ)
    (v : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) :
    resM T hn J t v p = schurRes J (Nm T hn t v (t • p)) +
      (Xad hn p).submatrix Subtype.val Subtype.val := by
  rw [resM, adapted_M, schurRes_add_out J _ _ (Xad_out hn hJ p)]

/-- the representatives as indices of the residual -/
def rJ {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (l : Fin 3) : {a // a ∉ J} :=
  ⟨rep hn l, fun h => hJ _ h (by unfold IsRep; rw [listOf_rep])⟩

theorem isRep_rep (l : Fin 3) : IsRep hn (rep hn l) := by unfold IsRep; rw [listOf_rep]

/-- `Φ(t, v, s)`: the representative block of the residual of `N` is `X(Φ)` -/
def Phi (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (s : Fin 3 → ℂ) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) : Fin 3 → ℂ :=
  let R := schurRes J (Nm T hn t v s)
  ![R (rJ hn hJ 1) (rJ hn hJ 2), R (rJ hn hJ 2) (rJ hn hJ 0), R (rJ hn hJ 0) (rJ hn hJ 1)]

theorem tau1_skew (t : ℂ) (u a b : Idx m₁ m₂ m₃) : tau1 T t u b a = -tau1 T t u a b :=
  altExtend_swap23' _ u a b

theorem Nm_skew (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (s : Fin 3 → ℂ) (a b : Idx m₁ m₂ m₃) :
    Nm T hn t v s b a = -Nm T hn t v s a b := by
  simp only [Nm, Matrix.mul_apply, transpose_apply, contract, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tau1_skew]; ring

theorem schurRes_Nm_rep (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (s : Fin 3 → ℂ) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) (i j : Fin 3) :
    schurRes J (Nm T hn t v s) (rJ hn hJ i) (rJ hn hJ j) = Xp (Phi T hn t v s hJ) i j := by
  have h := eq_Xp_of_skew (fun i j => schurRes J (Nm T hn t v s) (rJ hn hJ i) (rJ hn hJ j))
    (fun i j => schurRes_skew J _ (Nm_skew T hn t v s) _ _)
  exact congrFun (congrFun h i) j

theorem resM_rep {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (t : ℂ)
    (v : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) (i j : Fin 3) :
    resM T hn J t v p (rJ hn hJ i) (rJ hn hJ j) = Xp (p + Phi T hn t v (t • p) hJ) i j := by
  rw [resM_eq T hn hJ, Matrix.add_apply, schurRes_Nm_rep, submatrix_apply, Xp_add,
    Matrix.add_apply, add_comm]
  congr 1
  simp only [Xad, rJ, isRep_rep, and_self, ite_true, listOf_rep, Xp]

theorem resM_skew (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) (a b : {a // a ∉ J}) :
    resM T hn J t v p b a = -resM T hn J t v p a b := by
  refine schurRes_skew J _ (fun a b => ?_) a b
  have : ∀ a b, Mmat T t v p b a = -Mmat T t v p a b := fun a b => by
    simp only [Mmat, Matrix.add_apply, contract, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tau1_skew, show T.tauExp t u b a = -T.tauExp t u a b from altExtend_swap23' _ u a b]
    ring
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [this]; ring

/-- rank of `L_t` on the chart through the residual -/
theorem rank_Lt_eq_card_add {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) {t : ℂ} (ht : t ≠ 0)
    {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ _)) (p : Fin 3 → ℂ)
    (hA : (blkA J (Nm T hn t v (t • p))).det ≠ 0) :
    (T.Lt t (v + t • eOf p)).rank = J.card + (resM T hn J t v p).rank := by
  rw [rank_Lt_eq_rank_M T hv ht, resM, ← rank_eq_card_add_rank_schurRes]
  · have hB := isUnit_det_Bm hn
    rw [rank_mul_eq_left_of_isUnit_det _ _ hB, rank_mul_eq_right_of_isUnit_det _ _ (by
      rw [det_transpose]; exact hB)]
  · rw [blkA_adapted_M T hn hJ]; exact Ne.isUnit hA

/-! ### smoothness -/

theorem differentiable_tau1 (u a b : Idx m₁ m₂ m₃) : Differentiable ℂ (fun t => tau1 T t u a b) := by
  rcases u with i | j | k <;> rcases a with i' | j' | k' <;> rcases b with i'' | j'' | k'' <;>
    simp only [tau1, altExtend] <;>
    first
    | exact differentiable_const _
    | exact differentiable_phiE _
    | exact (differentiable_phiE _).neg

theorem contDiff_Nm (n : WithTop ℕ∞) (a b : Idx m₁ m₂ m₃) :
    ContDiff ℂ n (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) => Nm T hn x.1 x.2.1 x.2.2 a b) := by
  have hτ : ∀ u c d, ContDiff ℂ n (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) => tau1 T x.1 u c d) :=
    fun u c d => ((differentiable_tau1 T u c d).contDiff).comp contDiff_fst
  have hv : ∀ u, ContDiff ℂ n (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) => (x.2.1 + eOf x.2.2 : Idx m₁ m₂ m₃ → ℂ) u) := by
    intro u
    simp only [Pi.add_apply, eOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ((contDiff_apply (𝕜 := ℂ) (F' := fun _ : Idx m₁ m₂ m₃ => ℂ) u).comp (contDiff_fst.comp contDiff_snd)).add
      (ContDiff.sum fun l _ => ?_)
    exact ((contDiff_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) l).comp (contDiff_snd.comp contDiff_snd)).mul contDiff_const
  simp only [Nm, Matrix.mul_apply, transpose_apply, contract]
  refine ContDiff.sum fun d _ => (ContDiff.sum fun c _ => ?_).mul contDiff_const
  exact contDiff_const.mul (ContDiff.sum fun u _ => (hv u).mul (hτ u c d))

theorem contDiffAt_Phi {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (n : WithTop ℕ∞)
    (x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ)) (hx : (blkA J (Nm T hn x.1 x.2.1 x.2.2)).det ≠ 0) :
    ContDiffAt ℂ n (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) => Phi T hn x.1 x.2.1 x.2.2 hJ) x := by
  have h : ∀ a b, ContDiffAt ℂ n (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
      schurRes J (Nm T hn x.1 x.2.1 x.2.2) a b) x := fun a b =>
    contDiffAt_schurRes J (f := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) => Nm T hn x.1 x.2.1 x.2.2)
      (fun i j => (contDiff_Nm T hn n i j).contDiffAt) hx a b
  rw [contDiffAt_pi]
  intro l
  fin_cases l
  · exact h _ _
  · exact h _ _
  · exact h _ _

theorem continuous_blkA_det : Continuous (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
    (blkA J (Nm T hn x.1 x.2.1 x.2.2)).det) :=
  continuous_iff_continuousAt.mpr fun x =>
    (contDiffAt_det' (n := 0) (x := x)
      (f := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) => blkA J (Nm T hn x.1 x.2.1 x.2.2))
      (fun i j => (contDiff_Nm T hn 0 i.1 j.1).contDiffAt)).continuousAt

end S3
