import P.S45.PoleT
import P.QC.QC2Resp

/-!
# S45/QPBBridge — the index bridge from `SDatum` (S45 encoding) to the encoding

For `Sep.QPerBranchK` (`P/S45/QOnePoleGlue.lean`): a datum `(κ, ι, ψb)` compatible with a root embedding for
the closed grid (`CompatTcl T Q clC κ ι ψb`, here unfolded) satisfies the compatibility with `QC2.psiK`:
`ψb (y) = ι (psiK QM Q hG y)` on `ℂ(z, x)` (`compat_psiK`). Pieces: `substT ∘ substTQ = substA` (`substT_substTQ_cl`),
`substA` on the closed grid is `psiH` (`substA_closed`). `T` is a unit for a valuation centred at a root of
unity and trivial on the constants (`val_TF_eq_one`).
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- `f(T, x)` after `z = T^Q` is `f(T^Q, x)` -/
theorem substT_substTQ_cl (cl : Fin 3 → Bool) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    substT T Q cl (substTQ Q f) = substA T Q cl f := by
  have : (substT T Q cl).comp (aeval (R := ℂ) (fun o : ZX m₁ m₂ m₃ =>
      Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a)))).toRingHom = substA T Q cl := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [substT, substA]
    · rcases o with _ | a <;> simp [substT, substA]
  exact congrArg (fun φ => φ f) this

/-- `substA` on the closed grid is `σ` (`psiH`) -/
theorem substA_closed (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    substA T Q (fun _ => true) f =
      algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃) (QC.sigmaH T Q f) := by
  have : substA T Q (fun _ => true) =
      (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)).comp (QC.sigmaH T Q) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [substA, QC.sigmaH, cC, cF]
    · rcases o with _ | a
      · simp only [substA, QC.sigmaH, TF, eval₂Hom_X', Option.elim, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        rw [← map_pow, LaurentPolynomial.T_pow, mul_one]
      · simp only [substA, QC.sigmaH, eval₂Hom_X', Option.elim, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_sum, map_mul, xA, pF, GA, cF]
        rfl
  exact congrArg (fun φ => φ f) this

/-- **the compatibility from the assembly's**: a datum compatible with a root embedding for the closed grid is
compatible with `QC2.psiK` on `ℂ(z, x)` -/
theorem compat_psiK (QM : QuarterModel m₁ m₂ m₃) (hG : ∀ l, QC.ListGrid QM Q l)
    {κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃} (hκ : IsRootEmb Q κ) {Ω : Type} [Field Ω]
    {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kbar m₁ m₂ m₃ →+* Ω}
    (hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      ψb (κ (algebraMap _ (Trio.KT m₁ m₂ m₃) f)) = ι (substT QM.T Q (fun _ => true) f)) :
    ∀ y : Kzx m₁ m₂ m₃, ψb (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) y) = ι (QC2.psiK QM Q hG y) := by
  have h : ψb.comp (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) = ι.comp (QC2.psiK QM Q hG) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) ?_
    refine RingHom.ext fun f => ?_
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← hκ, S3.IK.psiQ_algebraMap, hc, substT_substTQ_cl, substA_closed, QC2.psiK_alg]
  intro y
  exact congrArg (fun φ : Kzx m₁ m₂ m₃ →+* Ω => φ y) h

omit [NeZero Q] in
/-- **`T` is a unit** for a valuation trivial on the constants and centred at a root of unity -/
theorem val_TF_eq_one {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ) (hw : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (n : ℕ) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) : w (ι TF) = 1 := by
  have hz : w (ι (cC (zeta Q ^ n))) = 1 := by
    show w (ι (cF (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n)))) = 1
    refine hw _ ?_
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℂ (Fp m₁ m₂ m₃)).injective]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have e : ι TF = ι (TF - cC (zeta Q ^ n)) + ι (cC (zeta Q ^ n)) := by rw [← ι.map_add, sub_add_cancel]
  rw [e, Valuation.map_add_eq_of_lt_right w (by rw [hz]; exact hn), hz]

end Sep

end S45

end Circle
