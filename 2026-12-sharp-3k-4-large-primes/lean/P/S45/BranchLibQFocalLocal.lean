import P.S45.BranchLibQBase
import P.S45.BranchLibQLineImages
import P.S3.GMatTools
import P.S3.Chart
import P.S45.BranchLibQBeSpecial

/-!
# Kernel vectors along the rank-drop graph (B3.2, formulas)

w2-a6.tex Lemma `w2-normal`. In adapted coordinates (`Bm`) the scaled contraction is `Mt z q = Bmᵀ M(t,v,q) Bm`,
`z = (t, v)`. Its kernel, at points where it has rank `|J| = 2k` and nonsingular `J`-block, is spanned by the
columns of the polynomial matrix `blkK` (`kv z q e = Bm (blkK e)`), which are defined and smooth for all
`(z, q)`, including `t = 0`.

* `tri_y`, `tri_dir`: `τ(t)(y,·,·)` and `τ(t)(P,·,·)`, `P ∈ E`, in adapted coordinates (both `t` times a smooth matrix);
* `kv_ker`, `exists_kv`: kernel vectors;
* `contDiff_kv`: smoothness; `listSum_kv`: list sums at `t = 0`;
* `tri_Jform_eq`: `J = det(u, u, u)`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))

/-- the scaled contraction in adapted coordinates -/
def Mt (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (q : Fin 3 → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  (Bm hn)ᵀ * Mmat T z.1 z.2 q * Bm hn

/-- a zero-sum direction in adapted coordinates (scaled) -/
def Pt (t : ℂ) (P : Idx m₁ m₂ m₃ → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  (Bm hn)ᵀ * contract (tau1 T t) P * Bm hn

/-- the inclusion of `J` -/
def jv : J → Idx m₁ m₂ m₃ := Subtype.val

/-- kernel vectors -/
def kv (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (q : Fin 3 → ℂ) (e : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  Bm hn *ᵥ (Claim4.blkK (Mt T hn z q) (jv J) (jv J) *ᵥ e)

theorem kv_add (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (q : Fin 3 → ℂ) (e e' : Idx m₁ m₂ m₃ → ℂ) :
    kv T hn J z q (e + e') = kv T hn J z q e + kv T hn J z q e' := by
  simp only [kv, Matrix.mulVec_add]

theorem kv_smul (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (q : Fin 3 → ℂ) (c : ℂ) (e : Idx m₁ m₂ m₃ → ℂ) :
    kv T hn J z q (c • e) = c • kv T hn J z q e := by
  simp only [kv, Matrix.mulVec_smul]

theorem kv_sub (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (q : Fin 3 → ℂ) (e e' : Idx m₁ m₂ m₃ → ℂ) :
    kv T hn J z q (e - e') = kv T hn J z q e - kv T hn J z q e' := by
  simp only [kv, Matrix.mulVec_sub]

theorem Bm_surj (y : Idx m₁ m₂ m₃ → ℂ) : ∃ a, Bm hn *ᵥ a = y :=
  ⟨(1 + Nmat hn) *ᵥ y, by rw [mulVec_mulVec, Bm_mul_inv, one_mulVec]⟩

theorem dot_adapted (X : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (a b : Idx m₁ m₂ m₃ → ℂ) :
    (Bm hn *ᵥ a) ⬝ᵥ (X *ᵥ (Bm hn *ᵥ b)) = a ⬝ᵥ (((Bm hn)ᵀ * X * Bm hn) *ᵥ b) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm (Bm hn *ᵥ a), ← transpose_mulVec_dot',
    dotProduct_comm]
where
  transpose_mulVec_dot' : ∀ {X : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ} {h z : Idx m₁ m₂ m₃ → ℂ},
      (Xᵀ *ᵥ h) ⬝ᵥ z = h ⬝ᵥ (X *ᵥ z) := fun {X h z} => transpose_mulVec_dot X h z

/-- `τ(t)(y, ·, ·)` at `y = v + t e(q)`, `v ∈ E`, in adapted coordinates -/
theorem tri_y {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (q : Fin 3 → ℂ) (a b : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp z.1) (z.2 + z.1 • eOf q) (Bm hn *ᵥ a) (Bm hn *ᵥ b) = z.1 * (a ⬝ᵥ (Mt T hn z q *ᵥ b)) := by
  have h : contract (T.tauExp z.1) (z.2 + z.1 • eOf q) = z.1 • Mmat T z.1 z.2 q := Lt_eq_smul_M T hz z.1 q
  rw [tri_apply, h, smul_mulVec, dotProduct_smul, smul_eq_mul, dot_adapted hn, Mt]

/-- `τ(t)(P, ·, ·)` for `P ∈ E` in adapted coordinates -/
theorem tri_dir (t : ℂ) {P : Idx m₁ m₂ m₃ → ℂ} (hP : P ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (a b : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) P (Bm hn *ᵥ a) (Bm hn *ᵥ b) = t * (a ⬝ᵥ (Pt T hn t P *ᵥ b)) := by
  have h : contract (T.tauExp t) P = t • contract (tau1 T t) P := by
    have h1 : contract (T.tauExp t) (P + t • eOf 0) = t • Mmat T t P 0 := Lt_eq_smul_M T hP t 0
    have h0 : (eOf (0 : Fin 3 → ℂ) : Idx m₁ m₂ m₃ → ℂ) = 0 := by simp [eOf]
    have h2 : contract (T.tauExp t) (0 : Idx m₁ m₂ m₃ → ℂ) = 0 := by ext; simp [contract]
    rwa [h0, smul_zero, add_zero, Mmat, h0, h2, add_zero] at h1
  rw [tri_apply, h, smul_mulVec, dotProduct_smul, smul_eq_mul, dot_adapted hn, Pt]

section kernel

variable {J}
variable {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (ht : z.1 ≠ 0)
  {q : Fin 3 → ℂ} (hrank : (T.Lt z.1 (z.2 + z.1 • eOf q)).rank = J.card)
  (hδ : ((Mt T hn z q).submatrix (jv J) (jv J)).det ≠ 0)

include hz ht hrank in
theorem rank_Mt : (Mt T hn z q).rank = Fintype.card J := by
  have hB := isUnit_det_Bm hn
  rw [Fintype.card_coe, ← hrank, rank_Lt_eq_rank_M T hz ht, Mt, rank_mul_eq_left_of_isUnit_det _ _ hB,
    rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact hB)]

include hz ht hrank hδ in
theorem kv_ker (e : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp z.1) (z.2 + z.1 • eOf q) (kv T hn J z q e) = 0 := by
  have hA := alt3_tauExp T z.1
  refine LinearMap.ext fun b => ?_
  obtain ⟨b, rfl⟩ := Bm_surj hn b
  rw [hA.h23, kv, tri_y T hn hz, mulVec_mulVec, Claim4.mul_blkK hδ (rank_Mt T hn hz ht hrank)]
  simp

include hz ht hδ in
/-- every kernel vector is a `kv` -/
theorem exists_kv {k : Idx m₁ m₂ m₃ → ℂ} (hk : tri (T.tauExp z.1) (z.2 + z.1 • eOf q) k = 0) :
    ∃ e, k = kv T hn J z q e := by
  have hA := alt3_tauExp T z.1
  obtain ⟨a, rfl⟩ := Bm_surj hn k
  have h1 : Mt T hn z q *ᵥ a = 0 := by
    funext i
    have h2 := tri_y T hn hz q (Pi.single i 1) a
    rw [hA.h23, hk, LinearMap.zero_apply, neg_zero, single_one_dotProduct] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left ht
  refine ⟨((Mt T hn z q).submatrix (jv J) (jv J)).det⁻¹ • a, ?_⟩
  rw [kv, mulVec_smul, Claim4.blkK_mulVec_of_ker h1, smul_smul, inv_mul_cancel₀ hδ, one_smul]

end kernel

/-! ### smoothness -/

theorem contDiff_Mt (n : WithTop ℕ∞) (i j : Idx m₁ m₂ m₃) :
    ContDiff ℂ n (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => Mt T hn x.1 x.2 i j) := by
  have h : (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => Mt T hn x.1 x.2 i j) =
      fun x => Nm T hn x.1.1 x.1.2 (x.1.1 • x.2) i j + Xad hn x.2 i j := by
    funext x; rw [Mt, adapted_M]; rfl
  rw [h]
  refine ContDiff.add ?_ ?_
  · exact ContDiff.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) => Nm T hn x.1 x.2.1 x.2.2 i j)
      (f := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => (x.1.1, x.1.2, x.1.1 • x.2)) (contDiff_Nm T hn n i j)
      ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk
        ((contDiff_fst.comp contDiff_fst).smul contDiff_snd)))
  · simp only [Xad]
    split_ifs
    · exact ContDiff.sum fun l _ =>
        ((contDiff_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) l).comp contDiff_snd).mul contDiff_const
    · exact contDiff_const

theorem contDiff_Pt (n : WithTop ℕ∞) (P : Idx m₁ m₂ m₃ → ℂ) (i j : Idx m₁ m₂ m₃) :
    ContDiff ℂ n (fun t : ℂ => Pt T hn t P i j) := by
  simp only [Pt, Matrix.mul_apply, transpose_apply, contract]
  exact ContDiff.sum fun d _ => (ContDiff.sum fun c _ => contDiff_const.mul
    (ContDiff.sum fun u _ => contDiff_const.mul (differentiable_tau1 T u c d).contDiff)).mul contDiff_const

theorem contDiffAt_kv (n : WithTop ℕ∞) (e : Idx m₁ m₂ m₃ → ℂ)
    (x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ)) :
    ContDiffAt ℂ n (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => kv T hn J x.1 x.2 e) x := by
  rw [contDiffAt_pi]
  intro i
  simp only [kv, mulVec, dotProduct]
  refine ContDiffAt.sum fun a _ => contDiffAt_const.mul (ContDiffAt.sum fun b _ => ?_)
  exact (contDiffAt_blkK (f := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => Mt T hn x.1 x.2)
    (fun i j => (contDiff_Mt T hn n i j).contDiffAt) (jv J) (jv J) a b).mul contDiffAt_const

theorem continuousAt_tri {α : Type*} [TopologicalSpace α] {t : α → ℂ} {a b c : α → Idx m₁ m₂ m₃ → ℂ} {x : α}
    (ht : ContinuousAt t x) (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hc : ContinuousAt c x) :
    ContinuousAt (fun y => tri (T.tauExp (t y)) (a y) (b y) (c y)) x := by
  have hτ : ∀ u v w, ContinuousAt (fun y => T.tauExp (t y) u v w) x := fun u v w => by
    have h : Continuous (fun s : ℂ => T.tauExp s u v w) := by
      have : (fun s : ℂ => T.tauExp s u v w) = fun s => Jform u v w + s * tau1 T s u v w := by
        funext s; exact tauExp_eq T s u v w
      rw [this]
      exact continuous_const.add (continuous_id.mul (differentiable_tau1 T u v w).continuous)
    exact h.continuousAt.comp ht
  simp only [tri_apply']
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    ((((continuous_apply k).continuousAt.comp ha).mul
      ((continuous_apply i).continuousAt.comp hb)).mul ((continuous_apply j).continuousAt.comp hc)).mul (hτ k i j)

/-! ### `J` and the list sums at `t = 0` -/

include hn in
theorem tri_Jform_eVec (l m n : Fin 3) : tri (Jform (F := ℂ)) (eVec l : Idx m₁ m₂ m₃ → ℂ) (eVec m) (eVec n) =
    lcF l m n := by
  rw [tri_apply']
  simp only [eVec_eq_single hn, Jform_eq_lcF]
  rw [Finset.sum_eq_single (rep hn m), Finset.sum_eq_single (rep hn n), Finset.sum_eq_single (rep hn l)]
  · simp [listOf_rep]
  all_goals first
    | (intro b _ hb; simp [hb])
    | simp

theorem tri_Jform_E {a b c : Idx m₁ m₂ m₃ → ℂ} (h : a ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∨
    b ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∨ c ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    tri (Jform (F := ℂ)) a b c = 0 := by
  rcases h with h | h | h
  · exact Trio.tri_Jform_zeroSum_left h b c
  · exact tri_Jform_zeroSum a h c
  · rw [Jform, tri_altExtend_swap23, ← Jform, tri_Jform_zeroSum a h b, neg_zero]

/-- the vector of list sums -/
def us (a : Idx m₁ m₂ m₃ → ℂ) : Fin 3 → ℂ := fun l => listSum l a

include hn in
theorem tri_Jform_eq (a b c : Idx m₁ m₂ m₃ → ℂ) :
    tri (Jform (F := ℂ)) a b c = det3 (us a) (us b) (us c) := by
  have hd : ∀ a : Idx m₁ m₂ m₃ → ℂ, a = piE a + eOf (us a) := fun a => by
    rw [piE_apply]; exact (sub_add_cancel _ _).symm
  have h1 : tri (Jform (F := ℂ)) a b c = tri (Jform (F := ℂ)) (eOf (us a) : Idx m₁ m₂ m₃ → ℂ)
      (eOf (us b)) (eOf (us c)) := by
    conv_lhs => rw [hd a, hd b, hd c]
    simp only [map_add, LinearMap.add_apply, tri_Jform_E (Or.inl (piE_mem hn a)),
      tri_Jform_E (Or.inr (Or.inl (piE_mem hn b))), tri_Jform_E (Or.inr (Or.inr (piE_mem hn c))), zero_add]
  rw [h1]
  simp only [eOf, Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, tri_Jform_eVec hn, lcF, det3]
  simp
  ring

variable {J}

/-- list sums of the kernel vectors at `t = 0`: `δ` times the representative coordinates -/
theorem us_kv (hJ : AvoidsRep hn J) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (q : Fin 3 → ℂ) (e : Idx m₁ m₂ m₃ → ℂ) :
    us (kv T hn J z q e) = ((Mt T hn z q).submatrix (jv J) (jv J)).det • fun l => e (rep hn l) := by
  funext l
  have h1 : ∀ j, Claim4.blkA (Mt T hn z q) (jv J) (jv J) (rep hn l) j = 0 := by
    intro j
    simp only [Claim4.blkA, Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ).submatrix id (jv J) (rep hn l) a = 0 := by
      rw [submatrix_apply, Matrix.one_apply_ne]
      intro h
      exact hJ a.1 a.2 (by rw [show a.1 = rep hn l from h.symm]; exact isRep_rep hn l)
    rw [this, zero_mul]
  show listSum l (kv T hn J z q e) = _
  rw [kv, listSum_Bm, Claim4.blkK, sub_mulVec, Pi.sub_apply, smul_mulVec, one_mulVec, ← mulVec_mulVec]
  have h2 : (Claim4.blkA (Mt T hn z q) (jv J) (jv J) *ᵥ (Mt T hn z q *ᵥ e)) (rep hn l) = 0 := by
    simp only [mulVec, dotProduct, h1, zero_mul, Finset.sum_const_zero]
  rw [h2, sub_zero]; rfl

end S3Q
