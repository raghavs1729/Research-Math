import P.S3.GenericJ
import P.S3.LineGeneric

/-!
# `Φ(0, v, 0) = F(v)` on `E` (B3.1, focallocus.md l.37–40)

"At zero the residual vanishes except on the representatives, on which it is the skew matrix of
`p + F(v)`." With the eliminated block `J` of `GenericJ`:

* `Xad_submatrix`: the `J`-term on the residual's indices is the cross-product matrix on the
  representatives;
* `ker_resM_iff`: the kernel of the residual, read at the representatives, is the list-sum image of
  `ker M(0, v, p)` (`schurRes_mulVec_eq_zero_iff`, `listSum_Bm`);
* `Phi_zero_generic`: at generic `v = projE' x`, `line_residual'` with the line property gives
  `Φ(0,v,0) = F(v)`;
* `Phi_zero_eq_F`: the same at every `v ∈ E` where the `J`-block is nonsingular and the denominators
  of `F` do not vanish (density of the generic set and continuity of both sides).
-/

open Matrix MvPolynomial Circle Fuchs Filter Topology

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

theorem eq_rJ_of_isRep {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (a : {a // a ∉ J})
    (ha : IsRep hn a.1) : a = rJ hn hJ (listOf a.1) := Subtype.ext ha

theorem Xad_submatrix {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (p : Fin 3 → ℂ) :
    (Xad hn p).submatrix Subtype.val Subtype.val = Matrix.of (fun a b : {a // a ∉ J} =>
      ∑ i, ∑ j, (if a = rJ hn hJ i ∧ b = rJ hn hJ j then Xp p i j else 0)) := by
  ext a b
  simp only [submatrix_apply, Xad, of_apply]
  by_cases h : IsRep hn a.1 ∧ IsRep hn b.1
  · rw [if_pos h]
    symm
    rw [Finset.sum_eq_single (listOf a.1) ?_ (by simp)]
    rw [Finset.sum_eq_single (listOf b.1) ?_ (by simp)]
    · rw [if_pos ⟨eq_rJ_of_isRep hn hJ a h.1, eq_rJ_of_isRep hn hJ b h.2⟩]; rfl
    · intro j _ hj
      rw [if_neg]; rintro ⟨-, hb⟩
      apply hj; rw [hb]; exact (listOf_rep hn j).symm
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]; rintro ⟨ha, -⟩
      apply hi; rw [ha]; exact (listOf_rep hn i).symm
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; rintro ⟨ha, hb⟩
    apply h; rw [ha, hb]; exact ⟨isRep_rep hn i, isRep_rep hn j⟩

theorem ker_resM_iff {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (t : ℂ)
    (v : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ) (hA : (blkA J (Nm T hn t v (t • p))).det ≠ 0)
    (c : Fin 3 → ℂ) :
    (∃ z, resM T hn J t v p *ᵥ z = 0 ∧ z ∘ rJ hn hJ = c) ↔
      c ∈ Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Mmat T t v p).mulVecLin) := by
  have hA' : IsUnit (blkA J ((Bm hn)ᵀ * Mmat T t v p * Bm hn)).det := by
    rw [blkA_adapted_M T hn hJ]; exact Ne.isUnit hA
  have hBt : IsUnit (Bm hn)ᵀ.det := by rw [det_transpose]; exact isUnit_det_Bm hn
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxz⟩ := (schurRes_mulVec_eq_zero_iff J _ hA' z).mp hz
    refine ⟨Bm hn *ᵥ x, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
      have h1 : (Bm hn)ᵀ *ᵥ (Mmat T t v p *ᵥ (Bm hn *ᵥ x)) = 0 := by
        rw [mulVec_mulVec, mulVec_mulVec]; exact hx
      calc Mmat T t v p *ᵥ (Bm hn *ᵥ x)
          = (((Bm hn)ᵀ)⁻¹ * (Bm hn)ᵀ) *ᵥ (Mmat T t v p *ᵥ (Bm hn *ᵥ x)) := by
            rw [nonsing_inv_mul _ hBt, one_mulVec]
        _ = ((Bm hn)ᵀ)⁻¹ *ᵥ ((Bm hn)ᵀ *ᵥ (Mmat T t v p *ᵥ (Bm hn *ᵥ x))) := by
            rw [← mulVec_mulVec]
        _ = 0 := by rw [h1, mulVec_zero]
    · funext l
      show listSum l (Bm hn *ᵥ x) = z (rJ hn hJ l)
      rw [listSum_Bm, ← hxz]; rfl
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hy
    set x := (1 + Nmat hn) *ᵥ y
    have hBx : Bm hn *ᵥ x = y := by rw [mulVec_mulVec, Bm_mul_inv, one_mulVec]
    refine ⟨fun a => x a.1, ?_, ?_⟩
    · refine (schurRes_mulVec_eq_zero_iff J _ hA' _).mpr ⟨x, ?_, fun a => rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, hBx, hy, mulVec_zero]
    · funext l
      simp only [Function.comp_apply, LinearMap.pi_apply, rJ]
      rw [← listSum_Bm hn x l, hBx]

theorem Phi_eq_of_Xp {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (t : ℂ)
    (v : Idx m₁ m₂ m₃ → ℂ) (s F : Fin 3 → ℂ)
    (h : ∀ i j, schurRes J (Nm T hn t v s) (rJ hn hJ i) (rJ hn hJ j) = Xp F i j) :
    Phi T hn t v s hJ = F := by
  funext l
  simp only [Phi]
  fin_cases l <;> simp [h, Xp_apply]

/-- generic step -/
theorem Phi_zero_generic (Rsp : SeparatedResponse m₁ m₂ m₃) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) (hcard : J.card = twoK T) (x : Idx m₁ m₂ m₃ → ℂ)
    (hA : (blkA J (Nm T hn 0 (projE' x) 0)).det ≠ 0) {q₃ : MvPolynomial (Fin 3) ℂ} (hq₃ : q₃ ≠ 0)
    (hline : ∀ p₃, eval p₃ q₃ ≠ 0 →
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (projE' x) +
            contract (Jform (F := ℂ)) (eOf p₃)))) =
        Submodule.span ℂ {fun l => p₃ l + Rsp.F l (projE' x)}) :
    Phi T hn 0 (projE' x) 0 hJ = fun l => Rsp.F l (projE' x) := by
  set w := projE' x
  set S₀ := schurRes J (Nm T hn 0 w 0)
  have hA' : IsUnit (blkA J (Nm T hn 0 w 0)).det := Ne.isUnit hA
  have hinj : Function.Injective (rJ hn hJ) := fun i j h => rep_injective hn (congrArg Subtype.val h)
  have hEE : ∀ a b, a ∉ Set.range (rJ hn hJ) → b ∉ Set.range (rJ hn hJ) → S₀ a b = 0 := by
    intro a b ha hb
    have hna : ¬ IsRep hn a.1 := fun h => ha ⟨_, (eq_rJ_of_isRep hn hJ a h).symm⟩
    have hnb : ¬ IsRep hn b.1 := fun h => hb ⟨_, (eq_rJ_of_isRep hn hJ b h).symm⟩
    refine schurRes_eq_zero_of_rank J _ hA' (fun a => ¬ IsRep hn a) hJ ?_ a b hna hnb
    rw [hcard]; exact rank_NR_le_twoK T hn (projE'_mem x)
  have hres : ∀ p, S₀ + Matrix.of (fun a b : {a // a ∉ J} =>
      ∑ i, ∑ j, (if a = rJ hn hJ i ∧ b = rJ hn hJ j then Xp p i j else 0)) = resM T hn J 0 w p := by
    intro p
    rw [resM_eq T hn hJ, zero_smul, Xad_submatrix hn hJ]
  obtain ⟨-, hrep⟩ := line_residual' (rJ hn hJ) hinj S₀
    (fun a b => schurRes_skew J _ (Nm_skew T hn 0 w 0) a b) hEE
    (fun l => Rsp.F l w) hq₃ (fun p hp c => by
      rw [hres p, ker_resM_iff T hn hJ 0 w p (by rwa [zero_smul]) c, M_zero, hline p hp]
      rfl)
  exact Phi_eq_of_Xp T hn hJ 0 w 0 _ hrep

theorem continuous_projE' : Continuous (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) := by
  have : (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) = fun x => projZ ℂ *ᵥ x :=
    funext projE'_eq_projZ
  rw [this]; exact continuous_const.matrix_mulVec continuous_id

theorem continuousAt_F (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : eval v (Rsp.den l) ≠ 0) : ContinuousAt (Rsp.F l) v :=
  ((MvPolynomial.continuous_eval _).continuousAt).div
    ((MvPolynomial.continuous_eval _).continuousAt) hv

/-- **`Φ(0, v, 0) = F(v)`** on `E`, off the singular set -/
theorem Phi_zero_eq_F (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp)
    {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc₁ : c₁ ≠ 0)
    (hc₁A : ∀ x, eval x c₁ ≠ 0 → (blkA J (Nm T hn 0 (projE' x) 0)).det ≠ 0) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ (∀ x, eval x c ≠ 0 → ∀ l, eval (projE' x) (Rsp.den l) ≠ 0) ∧
      ∀ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), (blkA J (Nm T hn 0 v 0)).det ≠ 0 →
        (∀ l, eval v (Rsp.den l) ≠ 0) → Phi T hn 0 v 0 hJ = fun l => Rsp.F l v := by
  obtain ⟨c, hc, hcx⟩ := lineResponse_slice T Rsp hR hn
  have hgen : ∀ x, eval x c ≠ 0 → eval x c₁ ≠ 0 →
      Phi T hn 0 (projE' x) 0 hJ = fun l => Rsp.F l (projE' x) := by
    intro x hx hx₁
    obtain ⟨q₃, hq₃, h⟩ := hcx x hx
    exact Phi_zero_generic T hn Rsp hJ hcard x (hc₁A x hx₁) hq₃ fun p₃ hp => (h p₃ hp).2
  have hden : ∀ x, eval x c ≠ 0 → ∀ l, eval (projE' x) (Rsp.den l) ≠ 0 := by
    intro x hx
    obtain ⟨q₃, hq₃, h⟩ := hcx x hx
    obtain ⟨p₃, hp₃⟩ := exists_eval_ne_zero hq₃
    exact (h p₃ hp₃).1
  refine ⟨c, hc, hden, fun v hv hA hd => ?_⟩
  -- density
  have hS : Dense {x : Idx m₁ m₂ m₃ → ℂ | eval x (c * c₁) ≠ 0} := dense_eval_ne_zero (mul_ne_zero hc hc₁)
  set h : (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ := fun x =>
    Phi T hn 0 (projE' x) 0 hJ - fun l => Rsp.F l (projE' x)
  have hpv : projE' v = v := projE'_of_mem hv
  have hcont : ContinuousAt h v := by
    refine ContinuousAt.sub ?_ (continuousAt_pi.mpr fun l => ?_)
    · have h1 := (contDiffAt_Phi T hn hJ 0 ((0 : ℂ), v, (0 : Fin 3 → ℂ)) hA).continuousAt
      refine ContinuousAt.comp (g := fun y : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
        Phi T hn y.1 y.2.1 y.2.2 hJ) (f := fun x => ((0 : ℂ), projE' x, (0 : Fin 3 → ℂ))) ?_ ?_
      · simpa [hpv] using h1
      · exact (continuous_const.prodMk (continuous_projE'.prodMk continuous_const)).continuousAt
    · refine ContinuousAt.comp (g := Rsp.F l) ?_ continuous_projE'.continuousAt
      rw [hpv]; exact continuousAt_F Rsp l (hd l)
  by_contra hne
  have h0 : h v ≠ 0 := by
    intro h0; apply hne
    have := sub_eq_zero.mp h0
    simpa [h, hpv] using this
  obtain ⟨x, hx, hxS⟩ := hS.inter_nhds_nonempty (hcont.eventually_ne h0)
  apply hxS
  rw [Set.mem_setOf_eq, eval_mul] at hx
  simp only [h, hgen x (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx), sub_self]

end S3
