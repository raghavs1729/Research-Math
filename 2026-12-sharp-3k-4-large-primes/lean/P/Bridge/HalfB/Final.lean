import P.Bridge.HalfB.Outliers

/-!
# Block `HalfB`: the half turn, final form

`no_halfTurn_final`: 2.0 (`¬ HalfTurn F` for every failure sequence) from exactly these hypotheses,
each provided in `Assemble/B3.lean`:

* `[PlanHyps]` — the seven fields in `PlanHyps.lean`: `rigid_rational`, `diam_pair`,
  `loss_ge_two`, `loss_ne_two`, `four_runs`, `no_earlier_containing_two`, `density_window`.
* `LimitFormsStmt` — the first half, from `limitForms_final` via `Assemble/B3.lean`.
* `HighSparseStmt` — the first half: proved there as `HalfA.highSparse_proved (hdp : DiamPairStmt)
  (hL3 : LossGeThreeStmt)`; both follow from `[PlanHyps]`
  (`PlanHyps.diam_pair`, and `BridgePlan.HalfB.loss_ge_three` from `loss_ge_two`, `loss_ne_two`).
* `IntegerLemma` — proved in `Cited/IntegerLemma.lean` as
  `BridgePlan.Cited.integerLemma (hI : IntThreeKFour)`, whose body is that of `IntegerLemma` word for
  word, so `Cited.integerLemma hI` closes it by unfolding; `IntThreeKFour` is a field of
  `LowDensityHyps`.

Everything else of the second half — SEAM, QONE, `q ≥ 2` from Lemma integer, TAILPRICE, CONTAINED,
HALFTURN, the cut construction, and Lemma w8b-outliers (`outliers_proved`: clusters, boundedW,
populated/groups, oneside, twosides) — is proved here.
-/

namespace BridgePlan.HalfB

open HalfAI

/-- **2.0, final form of the second half.** -/
theorem no_halfTurn_final [PlanHyps] (hA : LimitFormsStmt) (hHS : HighSparseStmt) (hI : IntegerLemma)
    (F : FailSeq) : ¬ HalfTurn F :=
  no_halfTurn_reduced5 hA hHS hI F

end BridgePlan.HalfB
