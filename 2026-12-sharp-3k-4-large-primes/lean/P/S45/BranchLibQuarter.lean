import P.S45.BranchLibQCharts3Van
import P.S45.BranchLibQTanMain
import P.Circle.QStatements
import P.S45.AlgBranchHol

/-!
# S45/BranchLibQuarter — the quarter forms of Theorem A's fields `charts` and `tangency`

`ChartsHypT T S3` and `TangencyT T S3`: copies of the statements (
`P/QE2/Blocks.lean`; same bodies as `S5c.ChartsHyp`, `S5c.TangencyB39` with `MM.T` replaced by a trio `T`).

* `chartsHypT_quarter`: `ChartsHypT QM.T S3` for a `QuarterModel` from `QuarterUnitaryRankBound`;
* `tangencyT_quarter`: `TangencyT QM.T S3` from `HolFDeriv`, `GaussLinearFibre`, `StripTheorem` (trio-free library
  inputs, as in the circle) and the quarter facts `b_D = b_E`, `twoR = twoK + 2` (`quarter_bD_eq_bE`,
  `quarter_claim1`).

Proof: the circle proofs `S3.charts_proof`, `S3.tangencyB39_proof` use the matched
minimum only through `MM.T`, `MM.counts` and `UnitaryRankBound` at `MM`; they are copied (`P/S45/BranchLibQ*.lean`,
namespace `S3Q`) with `MatchedMinimum` replaced by `TrioN` (`T`, `counts`, `rank`), and applied to
`⟨QM.T, counts, rank⟩`.
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

variable {m₁ m₂ m₃ : ℕ}

/-- copy of `ChartsHypT` -/
def ChartsHypT (T : Trio m₁ m₂ m₃) (S3 : S3Data T) : Prop :=
  Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
    ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart T S3.Rsp G ∧
      AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀) ∧
      ∀ l, ∀ pt ∈ G.graphPoints T, evalZX pt (S3.f l) = 0

/-- copy of `TangencyT` -/
def TangencyT (T : Trio m₁ m₂ m₃) (S3 : S3Data T) : Prop :=
  ∀ (l : Fin 3) (z : ℂ), z ≠ 0 → ∀ x : Idx m₁ m₂ m₃ → ℂ, evalZX (z, x) (S3.f l) = 0 →
    (contract (T.tauZ z) x).rank = twoR T → ∀ h : Idx m₁ m₂ m₃ → ℂ,
      contract (T.tauZ z) x *ᵥ h = 0 →
      ∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
        evalZX (z, x) (MvPolynomial.pderiv (some a) (S3.f l)) * h a = 0

/-- the `TrioN` of a quarter model -/
def quarterN (QM : QuarterModel m₁ m₂ m₃) (hr : twoR QM.T ≤ twoK QM.T + 2) : TrioN m₁ m₂ m₃ :=
  ⟨QM.T, ⟨by have := QM.counts.1; omega, by have := QM.counts.2.1; omega, by have := QM.counts.2.2; omega⟩, hr⟩

/-- **`charts` at one quarter** -/
theorem chartsHypT_quarter (hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) :
    ChartsHypT QM.T S3 :=
  S3Q.charts_proof trivial (quarterN QM (hQU QM)) S3

/-- **`tangency` at one quarter** -/
theorem tangencyT_quarter (hHol : S3Q.HolFDeriv) (hGauss : S3Q.GaussLinearFibre) (hstrip : StripTheorem)
    (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (hb4 : bDs QM.T = bEs QM.T)
    (hc1 : twoR QM.T = twoK QM.T + 2) : TangencyT QM.T S3 :=
  S3Q.tangencyB39_proof hHol hGauss trivial hstrip (quarterN QM hc1.le) S3 hb4 hc1

end BranchLib

end S45

end Circle

/-- `S3Q.HolFDeriv` (text of `S3.HolFDeriv`) is proved (`AlgBranch.holFDeriv`) -/
example : S3Q.HolFDeriv := Circle.S45.AlgBranch.holFDeriv
