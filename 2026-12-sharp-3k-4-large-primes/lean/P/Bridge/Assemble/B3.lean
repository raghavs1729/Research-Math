import P.Bridge.Assemble.B1
import P.Bridge.Assemble.B2
import P.Bridge.Assemble.Endpoint
import P.Bridge.HalfA
import P.Bridge.HalfB.Final
import P.Bridge.Finite.Runs
import P.Bridge.Cited.IntegerLemma

/-!
# Block B3 (half turn) for the assembly: `no_halfTurn`

The second half's `HalfB.no_halfTurn_final` (`HalfB/Final.lean`) gives 2.0 from the first half's
`LimitFormsStmt` (`limitForms_A`, the first half’s `limitForms_final`) and `HighSparseStmt` (proved:
`HalfA.highSparse_proved`) and the integer lemma (`Cited.integerLemma`). It takes the seven
statements it uses as the class `HalfB.PlanHyps`, discharged by `planHyps_A`.

The second half uses its verbatim copy `HalfB.HalfAI` of the first half's interface, so its
`HighSparseStmt` and `LimitFormsStmt` are different constants from the first half's. They are
transported here along the field-by-field identification `toAI`/`ofAI` of the two `LiftCfg`
structures.
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.Assemble

open LowDensity

/-- The first half's lifted trio as the second half's copy. -/
def toAI {p : ℕ} (c : HalfA.LiftCfg p) : HalfB.HalfAI.LiftCfg p :=
  ⟨c.S, c.L, c.q, c.sub, c.zero_mem, c.L_mem, c.L_lt, c.avoid⟩

/-- The second half's copy as the first half's lifted trio. -/
def ofAI {p : ℕ} (c : HalfB.HalfAI.LiftCfg p) : HalfA.LiftCfg p :=
  ⟨c.S, c.L, c.q, c.sub, c.zero_mem, c.L_mem, c.L_lt, c.avoid⟩

theorem limitForms_AI (h : HalfA.LimitFormsStmt) : HalfB.HalfAI.LimitFormsStmt := by
  intro F hF
  obtain ⟨c, hS, hq, hQ⟩ := h F hF
  exact ⟨fun n => toAI (c n), ⟨hS.lift, hS.diam, hS.size, hS.qsmall⟩, hq, hQ⟩

theorem highSparse_AI (h : HalfA.HighSparseStmt) : HalfB.HalfAI.HighSparseStmt := by
  intro F c hS hC N d h1 h2 h3 h4 h5
  exact h F (fun n => ofAI (c n)) ⟨hS.lift, hS.diam, hS.size, hS.qsmall⟩ hC N d h1 h2 h3 h4 h5

/-- `HalfA.DiamPairStmt` (= 1.5(c)) from `Prop211`. -/
theorem diamPair_A (L : LowDensityHyps) : HalfA.DiamPairStmt :=
  fun p _ A B C h d hd n m hB hC => diam_pair' (L.prop211 p) A B C h d hd n m hB hC

/-- The seven input statements used by the second half. -/
theorem planHyps_A (L : LowDensityHyps) (H : OpenHyps) : HalfB.PlanHyps where
  rigid_rational := fun _ _ _ _ _ h hr f g hfg => rigid_rational_A L h hr f g hfg
  diam_pair := fun p _ A B C h d hd n m hB hC => diam_pair' (L.prop211 p) A B C h d hd n m hB hC
  loss_ge_two := fun _ _ _ _ _ h hab hbc hr U' V' hU hV => loss_ge_two_A L H h hab hbc hr U' V' hU hV
  loss_ne_two := fun _ _ _ _ _ h hab hbc hr U' V' hU hV => loss_ne_two_A L H h hab hbc hr U' V' hU hV
  four_runs := fun p _ A B C h hr d hd => fourRunsR10_A L p A B C h hr d hd
  no_earlier_containing_two := fun p _ _ _ _ _ _ _ h h' hr hB hC =>
    no_earlier_containing_two' (L.prop211 p) h h' hr hB hC
  density_window := density_window' L.trioT63

theorem highSparse_A (L : LowDensityHyps) (H : OpenHyps) : HalfA.HighSparseStmt :=
  HalfA.highSparse_proved (diamPair_A L) (loss_ge_three_A L H)

/-- LIMITFORMS + THREERESIDUES with ENDPOINT (the first half’s `limitForms_final`), no field. -/
theorem limitForms_A (L : LowDensityHyps) (H : OpenHyps) : HalfA.LimitFormsStmt :=
  HalfA.limitForms_final (diamPair_A L) (loss_ge_three_A L H)
    (fun p _ _ _ _ h hr f g hf hg =>
      no_integer_iso'' (L.prop211 p) L.intThreeKFour vosperAll_A h hr f g hf hg)
    (exchangeStmt_A L.prop211) (exchangeGain_A L.prop211) (intThreeK_A L.intThreeKFour)
    (fun p _ A B C h hr d hd => fourRunsR10_A L p A B C h hr d hd)
    (fun _ _ X' n hn hX' d hd hdn => Finite.runs_le_zruns_proof X' n hn hX' d hd hdn)

/-- **2.0** (`no_halfTurn`, Step C2) from the open statements of B2, B3 and the low-density theorems. -/
theorem no_halfTurn_A (L : LowDensityHyps) (H : OpenHyps) (F : FailSeq) : ¬ HalfTurn F :=
  haveI : HalfB.PlanHyps := planHyps_A L H
  HalfB.no_halfTurn_final (limitForms_AI (limitForms_A L H)) (highSparse_AI (highSparse_A L H))
    (Cited.integerLemma L.intThreeKFour) F

end BridgePlan.Assemble
