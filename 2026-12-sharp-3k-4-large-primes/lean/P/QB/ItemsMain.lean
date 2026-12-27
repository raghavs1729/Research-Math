import P.QB.ReducedMain
import P.QB.ItemProps

/-!
# QB/ItemsMain — the quarter theorem (small counts) from the three item propositions

Combines `S3Item`, `CoverItem` and `UpperWidthItem` with the reduction in `ReducedMain.lean`.
-/

noncomputable section

namespace Circle.QB

/-- **Q40 assembly** from the three items and Q39 (proved) -/
theorem quarter_assembly_of_itemProps (h3 : S3Item) (hc : CoverItem) (hw : UpperWidthItem)
    (hQU : QuarterUnitaryRankBound) {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) :
    ∃ d : ℕ, 0 < d ∧ ∀ l : Fin 3, InArc (dil d (QM.T.listSet l)) (1 / 2) := by
  obtain ⟨S3⟩ := h3 hQU QM
  obtain ⟨d, hd, hF⟩ := hc hQU QM S3
  refine ⟨d, hd, fun l => ?_⟩
  obtain ⟨F, hOnly, hIrr, hLP, hH, -, hW, h6⟩ := hF l
  exact quarter_reduced' QM d hd l F hOnly hLP hH hIrr.ne_zero h6 (hW ▸ hw hQU QM S3 l)

/-- **The quarter theorem (small counts)** from `QuarterUnitaryRankBound` and the three items -/
theorem quarterTheoremSmall_of_itemProps (h3 : S3Item) (hc : CoverItem) (hw : UpperWidthItem)
    (hQU : QuarterUnitaryRankBound) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_assembly fun QM => quarter_assembly_of_itemProps h3 hc hw hQU QM

end Circle.QB
