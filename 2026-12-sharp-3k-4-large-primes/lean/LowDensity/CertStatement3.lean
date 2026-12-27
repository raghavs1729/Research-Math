/-
Statement of the numeric certificate with the improved inner-mass bound (`innerMass3`, τ = 1/z).
-/
import LowDensity.CertStatement2
import LowDensity.Filter3

namespace LowDensityLib.Cert

noncomputable section

/-- As `Refutes`, with inner mass `innerMass3 q cLow (1/z)`. -/
def Refutes3 (K₀ : ℝ) (q : ℝ) (side : Bool) (u t w z : ℝ) : Prop :=
  ∃ W H : ℝ, eW side u t w z ≤ W ∧ eH side u t w z ≤ H ∧ 0 < W ∧ W < H ∧
    H * (nBound K₀ side t w z + (1 - nBound K₀ side t w z) / cheb4 q ^ 2) <
      1 + (max 0 (innerMass3 q (cLow side u t w z) (1 / z) * H - W)) ^ 2 / (W * (H - W))

def CertFor3 (K₀ : ℝ) (q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (side : Bool) (u t w z : ℝ), Dom u t w z → cLow side u t w z ≤ 1 →
    Refutes3 K₀ (q u t w) side u t w z

end

end LowDensityLib.Cert
