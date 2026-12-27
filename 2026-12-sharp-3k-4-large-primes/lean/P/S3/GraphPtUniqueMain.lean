import P.S3.GraphPtUnique
import P.S3.GraphPtFactor

/-!
# S3/GraphPtUniqueMain — the uniqueness clause of B3.16 at points (`GraphPtUnique`), proved

`graphPtUnique_proof : GraphPtUnique MM S3 ED` for every `MM`, `S3`, `ED` (hypothesis `PencilNondeg` at the point is
part of the statement, see GraphPtUniqueStmt.lean).
-/

noncomputable section

namespace S3.GPt

open Circle

variable {m₁ m₂ m₃ : ℕ}

theorem factorAt {T : Trio m₁ m₂ m₃} (ED : EigenData T) : FactorAt ED :=
  fun Y hY J hJ p Lam hLam => branchVal_factor_eval ED Y hY J hJ p Lam hLam

/-- **the uniqueness clause of B3.16 at points** -/
theorem graphPtUnique_proof (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) :
    GraphPtUnique MM S3 ED :=
  graphPtUnique_of_factor S3 (factorAt ED)

end S3.GPt
