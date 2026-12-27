import P.S45.AlgBranchCore
import P.S45.DistBranch

/-!
# S45/AlgBranch — proof of `AlgBranchThm`

The statement of `P/S45/DistBranch.lean`, verbatim, from `AlgBranch.branches` (`σ = ZX`, `K = ℂ(z,x)`,
`L = K̄`). `sqrt_instance`: the check of the statement on one function, a square root of a coordinate.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

/-- **`AlgBranchThm` holds** for all list sizes -/
theorem algBranchThm (m₁ m₂ m₃ : ℕ) : AlgBranchThm m₁ m₂ m₃ := by
  intro k f U hU hne
  exact AlgBranch.branches (K := Kzx m₁ m₂ m₃) f hU hne

/-- the simple case: a square root of the coordinate `o` has a holomorphic branch on an open subset of any
nonempty open set, and the branch satisfies `F² = o` -/
theorem sqrt_instance (m₁ m₂ m₃ : ℕ) (o : ZX m₁ m₂ m₃) (s : Kbar m₁ m₂ m₃)
    (hs : s ^ 2 = algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt o))
    (U : Set (ZX m₁ m₂ m₃ → ℂ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ F : (ZX m₁ m₂ m₃ → ℂ) → ℂ,
      DifferentiableOn ℂ F V ∧ ∀ p ∈ V, F p ^ 2 = p o := by
  obtain ⟨V, hVU, hV, hVne, F, hF, h⟩ := algBranchThm m₁ m₂ m₃ 1 (fun _ => s) U hU hne
  refine ⟨V, hVU, hV, hVne, F 0, hF 0, fun p hp => ?_⟩
  have := (h (X (Sum.inr 0) ^ 2 - X (Sum.inl o))).2 (by simp [hs]) p hp
  simpa [sub_eq_zero] using this

end S45

end Circle
