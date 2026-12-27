import P.S3.GraphPtGlue
import P.S3.Graph16Main

/-!
# S3/GraphPtGlueR — `RGeneric` proved, and the glue without it

`rGeneric_of`: `r_l = p_l + F_l(πv)` is generically nonzero for every `l` (`D₀ r_l` is a polynomial in `(v, t)`
whose value changes by `D₀ ≠ 0` when `t_l` is increased by `1`). With `S3.hR` (`denP_ne`) this removes the input
`RGeneric` from `seedGlue`: **`seedGlue'`**.
-/

open MvPolynomial Circle S3 S3.PV S3.PI

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

theorem wOf_update (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (l : Fin 3) (x : ℂ) :
    wOf (Function.update pt (Sum.inr l) x) = wOf pt := by
  funext a
  simp only [wOf, piV, red0_polarSubE, map_sub, map_mul, map_sum, eval_X, eval_C]
  simp [Function.update]

theorem rGeneric_of (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hD : ∀ l, denP Rsp l ≠ 0) :
    RGeneric T Rsp := by
  have hD0 : D0 Rsp ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hD l
  have hden : ∀ pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, eval pt (D0 Rsp) ≠ 0 → ∀ l, eval (wOf pt) (Rsp.den l) ≠ 0 := by
    intro pt h l hl
    apply h
    rw [D0, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [eval_denP, hl])
  have hrn : ∀ l, rnumP T Rsp l ≠ 0 := by
    intro l h
    obtain ⟨pt, hpt⟩ := MvPolynomial.exists_eval_ne_zero' hD0
    set pt' := Function.update pt (Sum.inr l) (pt (Sum.inr l) + 1) with hpt'
    have hw : wOf pt' = wOf pt := wOf_update pt l _
    have hD' : eval pt' (D0 Rsp) = eval pt (D0 Rsp) := by
      simp only [D0, map_prod, eval_denP, hw]
    have e1 := eval_rnum T Rsp pt (hden pt hpt) l
    have e2 := eval_rnum T Rsp pt' (hden pt' (by rw [hD']; exact hpt)) l
    rw [h, map_zero] at e1 e2
    have hp : pOf T pt' l = pOf T pt l + 1 := by
      have a1 : ∀ a, eval pt' (piV a) = eval pt (piV a) := fun a => congrFun hw a
      simp only [pOf, pP, map_sub, map_sum, map_mul, eval_X, eval_C, a1]
      simp only [hpt', Function.update_self]
      ring
    rw [hD', hp, hw] at e2
    apply hpt
    linear_combination e1 - e2
  refine ⟨D0 Rsp * ∏ l, rnumP T Rsp l, mul_ne_zero hD0 (Finset.prod_ne_zero_iff.2 fun l _ => hrn l), ?_⟩
  intro vt hvt l h
  rw [map_mul, map_prod] at hvt
  have h0 : eval vt (D0 Rsp) ≠ 0 := fun h' => hvt (by rw [h', zero_mul])
  apply hvt
  rw [Finset.prod_eq_zero (Finset.mem_univ l) (by rw [eval_rnum T Rsp vt (hden vt h0) l, h, mul_zero]), mul_zero]

/-- **the glue of the seed**, without the input `RGeneric` -/
theorem seedGlue' (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem) (hbr : BranchValExists)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n)
    (hd : ∀ s, 1 ≤ ED.d s)
    (hchart : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
      ChartNearZero MM.T S3.Rsp G) : SeedGlue MM S3 ED sℓ :=
  seedGlue hHol hU hstrip hbr MM S3 ED sℓ hd hchart
    (rGeneric_of MM.T S3.Rsp fun l => denP_ne MM.T (nonempty3_of_MM MM) S3.Rsp S3.hR l)

end S3.GPt

#print axioms S3.GPt.seedGlue'
