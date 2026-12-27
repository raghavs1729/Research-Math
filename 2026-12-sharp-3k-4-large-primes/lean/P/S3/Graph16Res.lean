import P.S3.PhiZero
import P.S3.Principal
import P.S3.Graph16Lin

/-!
# S3/Graph16Res — `M(0, w, p)` at a generic `w ∈ E`: the hypotheses (K), (I) of `pencil_det`

At `t = 0`, `M(0, w, p) = ι_w S_exp + ι_{e p} J` (`M_zero`). For generic `w ∈ E` (the eliminated block `J` of
`GenericJ` nonsingular, the line property on the slice), the residual of the adapted `M(0, w, p)` along `J` is
`X(p + F(w))` on the representatives and `0` elsewhere, for EVERY `p` (`res_struct`, from `line_residual'`).
Hence (`kerU_iff`) the list sums of `ker M(0, w, p)` are exactly `ker X(p + F(w))`, for every `p`. From this and the
skewness of `M`, with `r = p + F(w)`:
* (K) `M ξ = F3 c ⟹ c = X(r) u(ξ)` (`hK_of`): shift `p` by `q` with `X(q) u(ξ) = −c`;
* (I) `F3 (X(r) w) ∈ im M` (`hI_of`): a kernel vector of `M(0, w, p + q)` with sums `r + q`;
* `rank M(0, w, p) ≥ |J| + 2` when `r ≠ 0` (`rank_ge`).
-/

open Matrix MvPolynomial Circle Fuchs

noncomputable section

namespace S3.G16

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

/-- list sums as a vector -/
def u3 (ξ : Idx m₁ m₂ m₃ → ℂ) : Fin 3 → ℂ := fun l => listSum l ξ

theorem F3_mulVec (c : Fin 3 → ℂ) : (F3 listOf : Matrix (Idx m₁ m₂ m₃) (Fin 3) ℂ) *ᵥ c = fun a => c (listOf a) := by
  funext a; simp [F3, mulVec, dotProduct]

theorem F3T_mulVec (ξ : Idx m₁ m₂ m₃ → ℂ) : (F3 listOf : Matrix (Idx m₁ m₂ m₃) (Fin 3) ℂ)ᵀ *ᵥ ξ = u3 ξ := by
  funext l
  simp only [mulVec, dotProduct, transpose_apply, F3, u3, ite_mul, one_mul, zero_mul]
  rw [show listSum l ξ = ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), ξ v from rfl, Finset.sum_filter]

theorem Xc_eq_Xp (p : Fin 3 → ℂ) : Xc p = Xp p := rfl

/-- `ι_ρ J ξ = F3 (X(u ρ) u ξ)` -/
theorem contractJ_mulVec (ρ ξ : Idx m₁ m₂ m₃ → ℂ) :
    contract (Jform (F := ℂ)) ρ *ᵥ ξ = F3 listOf *ᵥ (Xc (u3 ρ) *ᵥ u3 ξ) := by
  funext a
  rw [F3_mulVec]
  simp only [mulVec, dotProduct, contract_Jform_listSum, Xc, u3]
  rw [← Finset.sum_fiberwise Finset.univ listOf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show listSum j ξ = ∑ v ∈ Finset.univ.filter (fun v => listOf v = j), ξ v from rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(Finset.mem_filter.mp hb).2]

theorem u3_eOf (hn : Nonempty3 m₁ m₂ m₃) (q : Fin 3 → ℂ) : u3 (eOf q : Idx m₁ m₂ m₃ → ℂ) = q := funext fun l => listSum_eOf hn q l

theorem Mmat_add (w : Idx m₁ m₂ m₃ → ℂ) (p q : Fin 3 → ℂ) :
    Mmat T 0 w (p + q) = Mmat T 0 w p + contract (Jform (F := ℂ)) (eOf q) := by
  rw [M_zero, M_zero, eOf_add, contract_add_vec, add_assoc]

theorem Mmat_skew (w : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) (a b : Idx m₁ m₂ m₃) :
    Mmat T 0 w p b a = -Mmat T 0 w p a b := by
  simp only [Mmat, Matrix.add_apply, contract, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tau1_skew, show T.tauExp 0 u b a = -T.tauExp 0 u a b from altExtend_swap23' _ u a b]
  ring

/-- `ξ · M ξ = 0` -/
theorem dot_Mmat_self (w : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) (ξ : Idx m₁ m₂ m₃ → ℂ) :
    ξ ⬝ᵥ (Mmat T 0 w p *ᵥ ξ) = 0 := by
  have hT : (Mmat T 0 w p)ᵀ = -Mmat T 0 w p := by
    ext a b; rw [transpose_apply, Matrix.neg_apply]; exact Mmat_skew T w p a b
  have h : ξ ⬝ᵥ (Mmat T 0 w p *ᵥ ξ) = -(ξ ⬝ᵥ (Mmat T 0 w p *ᵥ ξ)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have h2 : (2 : ℂ) * (ξ ⬝ᵥ (Mmat T 0 w p *ᵥ ξ)) = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- solving `X(w) q = c` for `c ⊥ w`, `w ≠ 0` -/
theorem exists_Xc_solve {w c : Fin 3 → ℂ} (hw : w ≠ 0) (hc : c ⬝ᵥ w = 0) : ∃ q, Xc w *ᵥ q = c := by
  simp only [dotProduct, Fin.sum_univ_three] at hc
  by_cases h0 : w 0 = 0
  · by_cases h1 : w 1 = 0
    · have h2 : w 2 ≠ 0 := fun h2 => hw (funext fun i => by fin_cases i <;> simp [h0, h1, h2])
      have hc2 : c 2 = 0 := by
        have : c 2 * w 2 = 0 := by simpa [h0, h1] using hc
        exact (mul_eq_zero.1 this).resolve_right h2
      refine ⟨![-c 1 / w 2, c 0 / w 2, 0], ?_⟩
      rw [Xc_mulVec]; ext j; fin_cases j <;> simp [h0, h1, hc2] <;> (try field_simp) <;> first | linear_combination -hc | linear_combination -hc + c 0 * h0 | linear_combination -hc + c 0 * h0 + c 1 * h1 | linear_combination hc
    · refine ⟨![c 2 / w 1, 0, -c 0 / w 1], ?_⟩
      rw [Xc_mulVec]; ext j; fin_cases j <;> simp [h0] <;> (try field_simp) <;> first | linear_combination -hc | linear_combination -hc + c 0 * h0 | linear_combination -hc + c 0 * h0 + c 1 * h1 | linear_combination hc
  · refine ⟨![0, -c 2 / w 0, c 1 / w 0], ?_⟩
    rw [Xc_mulVec]; ext j; fin_cases j <;> simp <;> (try field_simp) <;> first | linear_combination -hc | linear_combination -hc + c 0 * h0 | linear_combination -hc + c 0 * h0 + c 1 * h1 | linear_combination hc

theorem Xc_add (p q : Fin 3 → ℂ) : Xc (p + q) = Xc p + Xc q := by
  ext i j; simp [Xc, add_mul, Finset.sum_add_distrib]

theorem Xc_swap (p q : Fin 3 → ℂ) : Xc p *ᵥ q = -(Xc q *ᵥ p) := by
  rw [Xc_mulVec, Xc_mulVec]; ext j; fin_cases j <;> simp <;> ring

/-! ## an abstract residual: zero off the representatives, `X(r)` on them -/

section Abstract

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem sum_reps (R : Fin 3 → κ) (hR : Function.Injective R) (f : κ → ℂ)
    (hf : ∀ b, b ∉ Set.range R → f b = 0) : ∑ b, f b = ∑ j, f (R j) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image R)) (fun b _ hb => hf b (fun ⟨j, hj⟩ =>
    hb (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩))), Finset.sum_image (fun i _ j _ h => hR h)]

theorem ker_reps_iff (R : Fin 3 → κ) (hR : Function.Injective R) (S : Matrix κ κ ℂ) (r : Fin 3 → ℂ)
    (hoff : ∀ a b, b ∉ Set.range R → S a b = 0) (hNR : ∀ a l, a ∉ Set.range R → S a (R l) = 0)
    (hRR : ∀ i j, S (R i) (R j) = Xc r i j) (c : Fin 3 → ℂ) :
    (∃ z : κ → ℂ, S *ᵥ z = 0 ∧ z ∘ R = c) ↔ Xc r *ᵥ c = 0 := by
  have hrow : ∀ z a, (S *ᵥ z) a = ∑ j, S a (R j) * z (R j) := fun z a =>
    sum_reps R hR (fun b => S a b * z b) (fun b hb => by rw [hoff a b hb, zero_mul])
  constructor
  · rintro ⟨z, hz, rfl⟩
    funext i
    have := congrFun hz (R i)
    rw [hrow] at this
    simp only [hRR, Pi.zero_apply] at this
    simpa [mulVec, dotProduct] using this
  · intro hc
    refine ⟨fun a => ∑ j, if a = R j then c j else 0, ?_, ?_⟩
    · have hzR : ∀ l, (∑ j, if R l = R j then c j else 0) = c l := fun l => by
        rw [Finset.sum_eq_single l (fun j _ hj => by rw [if_neg (fun h => hj (hR h).symm)]) (by simp)]
        simp
      funext a
      rw [hrow]
      simp only [hzR, Pi.zero_apply]
      by_cases ha : a ∈ Set.range R
      · obtain ⟨i, rfl⟩ := ha
        simp only [hRR]
        have := congrFun hc i
        simpa [mulVec, dotProduct] using this
      · simp [hNR a _ ha]
    · funext l
      simp only [Function.comp_apply]
      rw [Finset.sum_eq_single l (fun j _ hj => by rw [if_neg (fun h => hj (hR h).symm)]) (by simp)]
      simp

end Abstract

variable {T hn}

/-- **the residual at `t = 0`**, generic `w ∈ E` -/
theorem res_struct {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hA : (blkA J (Nm T hn 0 w 0)).det ≠ 0) (F : Fin 3 → ℂ) {q₃ : MvPolynomial (Fin 3) ℂ} (hq₃ : q₃ ≠ 0)
    (hline : ∀ p₃, eval p₃ q₃ ≠ 0 →
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) w +
            contract (Jform (F := ℂ)) (eOf p₃)))) = Submodule.span ℂ {fun l => p₃ l + F l}) :
    (∀ a b : {a // a ∉ J}, ¬ IsRep hn a.1 → ¬ IsRep hn b.1 → schurRes J (Nm T hn 0 w 0) a b = 0) ∧
    (∀ a l, a ∉ Set.range (rJ hn hJ) → schurRes J (Nm T hn 0 w 0) a (rJ hn hJ l) = 0) ∧
    (∀ i j, schurRes J (Nm T hn 0 w 0) (rJ hn hJ i) (rJ hn hJ j) = Xp F i j) := by
  set S₀ := schurRes J (Nm T hn 0 w 0)
  have hA' : IsUnit (blkA J (Nm T hn 0 w 0)).det := Ne.isUnit hA
  have hinj : Function.Injective (rJ hn hJ) := fun i j h => rep_injective hn (congrArg Subtype.val h)
  have hNN : ∀ a b : {a // a ∉ J}, ¬ IsRep hn a.1 → ¬ IsRep hn b.1 → S₀ a b = 0 := by
    intro a b ha hb
    refine schurRes_eq_zero_of_rank J _ hA' (fun a => ¬ IsRep hn a) hJ ?_ a b ha hb
    rw [hcard]; exact rank_NR_le_twoK T hn hw
  have hEE : ∀ a b, a ∉ Set.range (rJ hn hJ) → b ∉ Set.range (rJ hn hJ) → S₀ a b = 0 := by
    intro a b ha hb
    exact hNN a b (fun h => ha ⟨_, (eq_rJ_of_isRep hn hJ a h).symm⟩)
      (fun h => hb ⟨_, (eq_rJ_of_isRep hn hJ b h).symm⟩)
  have hres : ∀ p, S₀ + Matrix.of (fun a b : {a // a ∉ J} =>
      ∑ i, ∑ j, (if a = rJ hn hJ i ∧ b = rJ hn hJ j then Xp p i j else 0)) = resM T hn J 0 w p := by
    intro p
    rw [resM_eq T hn hJ, zero_smul, Xad_submatrix hn hJ]
  obtain ⟨h1, h2⟩ := line_residual' (rJ hn hJ) hinj S₀
    (fun a b => schurRes_skew J _ (Nm_skew T hn 0 w 0) a b) hEE F hq₃ (fun p hp c => by
      rw [hres p, ker_resM_iff T hn hJ 0 w p (by rwa [zero_smul]) c, M_zero, hline p hp]
      rfl)
  exact ⟨hNN, h1, h2⟩

theorem notRange_iff {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (a : {a // a ∉ J}) :
    a ∉ Set.range (rJ hn hJ) ↔ ¬ IsRep hn a.1 := by
  constructor
  · exact fun ha h => ha ⟨_, (eq_rJ_of_isRep hn hJ a h).symm⟩
  · rintro ha ⟨l, rfl⟩; exact ha (isRep_rep hn l)

/-- **the residual of `M(0, w, p)`, every `p`** -/
theorem resM_entries {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hA : (blkA J (Nm T hn 0 w 0)).det ≠ 0) (F : Fin 3 → ℂ) {q₃ : MvPolynomial (Fin 3) ℂ} (hq₃ : q₃ ≠ 0)
    (hline : ∀ p₃, eval p₃ q₃ ≠ 0 →
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) w +
            contract (Jform (F := ℂ)) (eOf p₃)))) = Submodule.span ℂ {fun l => p₃ l + F l}) (p : Fin 3 → ℂ) :
    (∀ a b, b ∉ Set.range (rJ hn hJ) → resM T hn J 0 w p a b = 0) ∧
    (∀ a l, a ∉ Set.range (rJ hn hJ) → resM T hn J 0 w p a (rJ hn hJ l) = 0) ∧
    (∀ i j, resM T hn J 0 w p (rJ hn hJ i) (rJ hn hJ j) = Xc (p + F) i j) := by
  obtain ⟨hNN, hNR, hRR⟩ := res_struct hJ hcard hw hA F hq₃ hline
  rw [resM_eq T hn hJ, zero_smul]
  set S₀ := schurRes J (Nm T hn 0 w 0)
  have hskew : ∀ a b, S₀ b a = -S₀ a b := fun a b => schurRes_skew J _ (Nm_skew T hn 0 w 0) a b
  have hX : ∀ a b : {a // a ∉ J}, ¬ IsRep hn a.1 ∨ ¬ IsRep hn b.1 →
      (Xad hn p).submatrix Subtype.val Subtype.val a b = 0 := by
    intro a b h
    simp only [submatrix_apply, Xad]
    rw [if_neg (fun h' => h.elim (fun h1 => h1 h'.1) (fun h2 => h2 h'.2))]
  refine ⟨fun a b hb => ?_, fun a l ha => ?_, fun i j => ?_⟩
  · rw [notRange_iff] at hb
    rw [Matrix.add_apply, hX a b (Or.inr hb), add_zero]
    by_cases ha : IsRep hn a.1
    · rw [eq_rJ_of_isRep hn hJ a ha, hskew, hNR b _ ((notRange_iff hJ b).2 hb), neg_zero]
    · exact hNN a b ha hb
  · rw [Matrix.add_apply, hNR a l ha, hX a _ (Or.inl ((notRange_iff hJ a).1 ha)), add_zero]
  · rw [Matrix.add_apply, hRR, Xc_add, Matrix.add_apply, add_comm]
    simp only [submatrix_apply, Xad, rJ, isRep_rep, and_self, if_true, listOf_rep, Xc]
    rfl

/-- **the list sums of `ker M(0, w, p)` are `ker X(p + F)`, for every `p`** -/
theorem kerU_iff {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hA : (blkA J (Nm T hn 0 w 0)).det ≠ 0) (F : Fin 3 → ℂ) {q₃ : MvPolynomial (Fin 3) ℂ} (hq₃ : q₃ ≠ 0)
    (hline : ∀ p₃, eval p₃ q₃ ≠ 0 →
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) w +
            contract (Jform (F := ℂ)) (eOf p₃)))) = Submodule.span ℂ {fun l => p₃ l + F l})
    (p c : Fin 3 → ℂ) :
    c ∈ Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Mmat T 0 w p).mulVecLin) ↔ Xc (p + F) *ᵥ c = 0 := by
  obtain ⟨h1, h2, h3⟩ := resM_entries hJ hcard hw hA F hq₃ hline p
  have hinj : Function.Injective (rJ hn hJ) := fun i j h => rep_injective hn (congrArg Subtype.val h)
  rw [← ker_resM_iff T hn hJ 0 w p (by rwa [zero_smul]) c]
  exact ker_reps_iff (rJ hn hJ) hinj _ (p + F) h1 h2 h3 c

/-- **rank of `M(0, w, p)`** -/
theorem rank_ge {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hA : (blkA J (Nm T hn 0 w 0)).det ≠ 0) (F : Fin 3 → ℂ) {q₃ : MvPolynomial (Fin 3) ℂ} (hq₃ : q₃ ≠ 0)
    (hline : ∀ p₃, eval p₃ q₃ ≠ 0 →
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) w +
            contract (Jform (F := ℂ)) (eOf p₃)))) = Submodule.span ℂ {fun l => p₃ l + F l})
    (p : Fin 3 → ℂ) (hr : p + F ≠ 0) : J.card + 2 ≤ (Mmat T 0 w p).rank := by
  obtain ⟨-, -, h3⟩ := resM_entries hJ hcard hw hA F hq₃ hline p
  have hA' : IsUnit (blkA J ((Bm hn)ᵀ * Mmat T 0 w p * Bm hn)).det := by
    rw [blkA_adapted_M T hn hJ, zero_smul]; exact Ne.isUnit hA
  have hrk := rank_eq_card_add_rank_schurRes J _ hA'
  have hB : ((Bm hn)ᵀ * Mmat T 0 w p * Bm hn).rank = (Mmat T 0 w p).rank := by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact isUnit_det_Bm hn),
      rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_Bm hn)]
  rw [← hB, hrk]
  refine Nat.add_le_add_left ?_ _
  change 2 ≤ (resM T hn J 0 w p).rank
  set r := p + F
  -- a nonsingular `2 × 2` block on two representatives
  have key : ∀ i j : Fin 3, (Xc r i j) * (Xc r j i) ≠ 0 →
      2 ≤ (resM T hn J 0 w p).rank := by
    intro i j hij
    set f : Fin 2 → {a // a ∉ J} := ![rJ hn hJ i, rJ hn hJ j]
    have hsub : ((resM T hn J 0 w p).submatrix f f).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [submatrix_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h3]
      have hii : Xc r i i = 0 := by fin_cases i <;> simp [Xc, Fin.sum_univ_three, Fuchs.lcF]
      have hjj : Xc r j j = 0 := by fin_cases j <;> simp [Xc, Fin.sum_univ_three, Fuchs.lcF]
      rw [hii, hjj, zero_mul, zero_sub, neg_ne_zero]; exact hij
    have := rank_submatrix_le (resM T hn J 0 w p) f f
    rw [rank_of_det_ne_zero hsub, Fintype.card_fin] at this
    exact this
  by_cases h0 : r 0 = 0
  · by_cases h1 : r 1 = 0
    · have h2 : r 2 ≠ 0 := fun h2 => hr (funext fun i => by
        fin_cases i
        · exact h0
        · exact h1
        · exact h2)
      refine key 0 1 ?_
      simp only [Xc, Fin.sum_univ_three, Fuchs.lcF]
      simp
      exact h2
    · refine key 0 2 ?_
      simp only [Xc, Fin.sum_univ_three, Fuchs.lcF]
      simp
      exact h1
  · refine key 1 2 ?_
    simp only [Xc, Fin.sum_univ_three, Fuchs.lcF]
    simp
    exact h0

variable (T) in
/-- **(K)** for `M(0, w, p)` -/
theorem hK_of {w : Idx m₁ m₂ m₃ → ℂ} {F : Fin 3 → ℂ} (hn : Nonempty3 m₁ m₂ m₃)
    (hker : ∀ p c, c ∈ Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Mmat T 0 w p).mulVecLin) ↔ Xc (p + F) *ᵥ c = 0)
    (p : Fin 3 → ℂ) (hr : p + F ≠ 0) (ξ : Idx m₁ m₂ m₃ → ℂ) (c : Fin 3 → ℂ)
    (h : Mmat T 0 w p *ᵥ ξ = F3 listOf *ᵥ c) : c = Xc (p + F) *ᵥ ((F3 listOf)ᵀ *ᵥ ξ) := by
  set r := p + F
  rw [F3T_mulVec]
  -- the step for `u ξ' ≠ 0`
  have step : ∀ ξ', Mmat T 0 w p *ᵥ ξ' = F3 listOf *ᵥ c → u3 ξ' ≠ 0 → c = Xc r *ᵥ u3 ξ' := by
    intro ξ' h' hu
    have hdot : c ⬝ᵥ u3 ξ' = 0 := by
      rw [← F3T_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, ← h', dot_Mmat_self]
    obtain ⟨q, hq⟩ := exists_Xc_solve hu hdot
    have hk : Mmat T 0 w (p + q) *ᵥ ξ' = 0 := by
      rw [Mmat_add, add_mulVec, h', contractJ_mulVec, u3_eOf hn, Xc_swap, hq, mulVec_neg, add_neg_cancel]
    have hmem : u3 ξ' ∈ Submodule.map (LinearMap.pi fun l : Fin 3 =>
        (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)) (LinearMap.ker (Mmat T 0 w (p + q)).mulVecLin) :=
      ⟨ξ', by simpa using hk, rfl⟩
    have h0 := (hker (p + q) (u3 ξ')).1 hmem
    rw [show p + q + F = r + q by simp only [r]; abel, Xc_add, add_mulVec, Xc_swap q, hq] at h0
    exact (add_neg_eq_zero.1 h0).symm
  by_cases hu : u3 ξ = 0
  · obtain ⟨ξ₀, hξ₀, hξ₀r⟩ := (hker p r).2 (Xc_mulVec_self r)
    have hk0 : Mmat T 0 w p *ᵥ ξ₀ = 0 := by simpa using hξ₀
    have hu0 : u3 ξ₀ = r := hξ₀r
    have := step (ξ + ξ₀) (by rw [mulVec_add, hk0, add_zero, h]) (by
      rw [show u3 (ξ + ξ₀) = u3 ξ + u3 ξ₀ from funext fun l => map_add _ _ _, hu, hu0, zero_add]; exact hr)
    rw [hu, mulVec_zero]
    rw [show u3 (ξ + ξ₀) = u3 ξ + u3 ξ₀ from funext fun l => map_add _ _ _, hu, hu0, zero_add,
      Xc_mulVec_self] at this
    exact this
  · exact step ξ h hu

variable (T) in
/-- **(I)** for `M(0, w, p)` -/
theorem hI_of {w : Idx m₁ m₂ m₃ → ℂ} {F : Fin 3 → ℂ} (hn : Nonempty3 m₁ m₂ m₃)
    (hker : ∀ p c, c ∈ Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Mmat T 0 w p).mulVecLin) ↔ Xc (p + F) *ᵥ c = 0)
    (p : Fin 3 → ℂ) (hr : p + F ≠ 0) (w₃ : Fin 3 → ℂ) :
    ∃ θ, Mmat T 0 w p *ᵥ θ = F3 listOf *ᵥ (Xc (p + F) *ᵥ w₃) := by
  set r := p + F
  obtain ⟨q, hq1, hq2⟩ : ∃ q, Xc r *ᵥ q = Xc r *ᵥ w₃ ∧ r + q ≠ 0 := by
    by_cases h : r + w₃ = 0
    · refine ⟨w₃ + r, by rw [mulVec_add, Xc_mulVec_self, add_zero], ?_⟩
      rw [← add_assoc, h, zero_add]; exact hr
    · exact ⟨w₃, rfl, h⟩
  obtain ⟨θ, hθ, hθr⟩ := (hker (p + q) (r + q)).2 (by
    rw [show p + q + F = r + q by simp only [r]; abel]; exact Xc_mulVec_self _)
  have hk : Mmat T 0 w (p + q) *ᵥ θ = 0 := by simpa using hθ
  have hu : u3 θ = r + q := hθr
  refine ⟨θ, ?_⟩
  rw [Mmat_add, add_mulVec, contractJ_mulVec, u3_eOf hn, hu, mulVec_add, Xc_mulVec_self, add_zero,
    add_eq_zero_iff_eq_neg] at hk
  rw [hk, ← hq1, Xc_swap q r, mulVec_neg, neg_neg]

end S3.G16
