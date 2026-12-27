/-
Statement of the numeric certificate allowing either filter at each parameter point:
degree 4 (`Refutes3`) or degree 3 (`RefutesDeg3`).
-/
import LowDensity.CertStatement3
import LowDensity.Filter4

namespace LowDensityLib.Cert

noncomputable section

/-- upper bound for |(S-S) + S| / |Y-Y|. -/
def eW3 (side : Bool) (u t w z : ℝ) : ℝ := stepG side u t w z (eE side u t w z)
/-- upper bound for |(Y-Y) + (S-S) + S| / |Y-Y|. -/
def eH3 (side : Bool) (u t w z : ℝ) : ℝ :=
  stepG side u t w z (stepG side u t w z (stepG side u t w z 1))

/-- The degree-3 engine inequality fails at the point: `τ = 1/z`, `ν = |V|/s = v/σ`. -/
def RefutesDeg3 (K₀ : ℝ) (q : ℝ) (side : Bool) (u t w z : ℝ) : Prop :=
  ∃ W H : ℝ, eW3 side u t w z ≤ W ∧ eH3 side u t w z ≤ H ∧ 0 < W ∧ W < H ∧
    H * (nBound K₀ side t w z + (1 - nBound K₀ side t w z) / cheb3 q ^ 2) <
      1 + (max 0 (innerMassDeg3 q (cLow side u t w z) (1 / z)
        ((yv side t).2 / sig u t w) * H - W)) ^ 2 / (W * (H - W))

def CertFor4 (K₀ : ℝ) (q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (side : Bool) (u t w z : ℝ), Dom u t w z → cLow side u t w z ≤ 1 →
    Refutes3 K₀ (q u t w) side u t w z ∨ RefutesDeg3 K₀ (q u t w) side u t w z

end

end LowDensityLib.Cert
