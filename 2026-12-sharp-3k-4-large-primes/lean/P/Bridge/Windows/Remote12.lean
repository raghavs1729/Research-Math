import P.Bridge.Windows.Remote11

/-!
# 4.2–4.7 `no_semicircles_at_four`

`no_semicircles_at_four'`: at `α = 1/4` no character puts the three cores in closed semicircles, from
the three inputs of other blocks of the bridge: `¬ HalfTurn F` (2.0 `no_halfTurn`, block B3),
`PairDiam F` (from 1.5 `diam_pair`, block B1, via `pairDiam_of_diamPair`) and `NoIntIsoStmt`
(1.5(b) `no_integer_iso`, block B1). The three remote statements are now theorems
(`remoteStmt`, `remoteStmtB1`, `remoteStmtB2`).
-/

namespace BridgePlan.Windows

variable {F : FailSeq}

/-- **4.2–4.7** from the inputs of blocks B1 and B3. -/
theorem no_semicircles_at_four' (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hG : GoodLimit F) (hα : hG.α = 1 / 4) (χ : Character hG.L.G) :
    ¬ ∀ i : Fin 3, InWindow (χ.χ '' hG.Cr.core i) (1 / 2) :=
  no_semicircles_at_four_of5 hHT hPD hNI remoteStmt remoteStmtB1 remoteStmtB2 hG hα χ

end BridgePlan.Windows
