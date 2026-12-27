/-
Statement of the numeric certificate for milestone 2: spectral ratio
  q = 1 - max(17/16, 1 + (t-1)²/(t² + 2(t-1))) / σ      (COVARIANCE and SHELL (1)).
-/
import LowDensity.CertStatement

namespace LowDensityLib.Cert

noncomputable section

def qFull (u t w : ℝ) : ℝ :=
  1 - max (17 / 16) (1 + (t - 1) ^ 2 / (t ^ 2 + 2 * (t - 1))) / sig u t w

/-- The certificate for a general constant `K₀` and spectral ratio function `q`. -/
def CertFor (K₀ : ℝ) (q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (side : Bool) (u t w z : ℝ), Dom u t w z → cLow side u t w z ≤ 1 →
    Refutes K₀ (q u t w) side u t w z

def CertFull1200 : Prop := CertFor 1200 qFull
def CertFull1040 : Prop := CertFor 1040 qFull

end

end LowDensityLib.Cert
