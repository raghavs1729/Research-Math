import P.Bridge.Assemble.B3
import P.Bridge.Assemble.B7
import P.Bridge.Windows.Remote12
import P.Bridge.Windows.FoldMain
import P.Bridge.Windows.EqAbsFinal
import P.Bridge.WindowsStatements

/-!
# Block B5 (windows, Step C4) for the assembly

The semicircle exclusion at four follows from `Windows.no_semicircles_at_four'`, with its three
inputs supplied: `¬ HalfTurn F` (`no_halfTurn_A`), the two-diameter bound (`diamPairW_A`) and
`no_integer_iso''`. Above four use `Above.Fold.no_windows_above_four_of''`, `Above.equalAbsStmt`.
-/

namespace BridgePlan.Assemble

open LowDensity

/-- **4.2–4.7**: the specified statement, at a given `F`. -/
theorem no_semicircles_A (L : LowDensityHyps) (H : OpenHyps) (F : FailSeq) :
    BridgePlan.no_semicircles_at_fourStatement F :=
  Windows.no_semicircles_at_four' (no_halfTurn_A L H F) (Windows.pairDiam_of_diamPair (diamPairW_A L) F)
    (fun p _ _ _ _ h hr f g hf hg =>
      no_integer_iso'' (L.prop211 p) L.intThreeKFour vosperAll_A h hr f g hf hg)

/-- **4.1**: the specified statement. -/
theorem no_windows_above_four_A (L : LowDensityHyps) :
    BridgePlan.no_windows_above_fourStatement := by
  intro F hG hα χ
  have hPD := Windows.pairDiam_of_diamPair (diamPairW_A L) F
  exact Above.Fold.no_windows_above_four_of'' hG hα hPD Above.equalAbsStmt χ

end BridgePlan.Assemble
