import P.S45.Canon
import P.S45.DistChart

/-!
# S45/DistCanon — B4.3u in the form `ConormalUnique` (`S45/Canon.lean`), as consumed by
`poleOrder_final` and `mixed_zero_final` (`S45/PoleFinal.lean`: hypothesis `hU`)

A leaf on the Galois side (`Canon` imports `GalCanon`); compile with `lake env lean -o` after `Canon`.
-/

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **B4.3u** (`hU` of `poleOrder_final`, `mixed_zero_final`) from the chart input (N) at one `s₀ ∈ Δ` -/
theorem conormalUnique_hU (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ)
    (N : DistNormal ED s₀) : ∀ t ∈ Δ, ConormalUnique ED t :=
  conormalUnique_of_chart MM S3 ED Δ hΔ hs₀ N

end S45

end Circle
