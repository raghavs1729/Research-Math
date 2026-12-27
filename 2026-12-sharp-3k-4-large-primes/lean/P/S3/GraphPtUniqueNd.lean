import P.S3.GraphPtUniqueMain
import P.S3.PencilNondegPt
import P.S3.FocalExists

/-!
# S3/GraphPtUniqueNd — the uniqueness clause of B3.16 at nondegenerate chart points

`GraphPtUnique` (GraphPtUniqueStmt.lean, proved in GraphPtUniqueMain.lean) with its hypothesis `PencilNondeg`
discharged at the chart points where `NondegPt` holds (`τ ≢ 0` on `K_y³`, B3.5) and `ν(w) ≠ 0`
(`pencilNondeg_of_nu`). Extra hypothesis: claim (1), `twoR = twoK + 2`.

**Statement finding.** The consumer's copy `Circle.S45.TG.GraphPtUnique` (
TanGraphPtAdapt.lean) asks for the uniqueness at every chart point `G.Pt t v`; what is proved is the form below,
at the points with `NondegPt` (an open set of chart parameters containing chart points: `exists_sub_nondeg`,
`generic_block`, ChartKernel.lean). `GraphEigenAll` asks only for some open set of chart parameters.
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- the uniqueness clause at nondegenerate chart points, without `PencilNondeg` -/
def GraphPtUniqueNd (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → NondegPt MM.T G t v → w ∈ G.Kker MM.T t v →
      G.nu t v w ≠ 0 →
      MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptOf MM.T t (G.y t v + w)) Lam →
        ∀ s s', 1 ≤ ED.d s → 1 ≤ ED.d s' →
          ∑ a, Lam s a * Zt MM.T t (G.y t v) a = 0 → ∑ a, Lam s' a * Zt MM.T t (G.y t v) a = 0 → s = s'

/-- **the uniqueness clause of B3.16 at nondegenerate chart points** -/
theorem graphPtUniqueNd_proof (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hc1 : twoR MM.T = twoK MM.T + 2) : GraphPtUniqueNd MM S3 ED := by
  intro G hG hsep
  obtain ⟨cZ, hcZ, H⟩ := graphPtUnique_proof MM S3 ED G hG hsep
  exact ⟨cZ, hcZ, fun t v w hpt hnd hw hν =>
    H t v w hpt hw (pencilNondeg_of_nu (nonempty3_of_MM MM) hG hsep hpt hnd hc1 hν)⟩

end S3.GPt
