/-
Statement of the numeric certificate on the line of excess r = 0.

For r = 0 one has R = 3, so the parameter w = 1 - R/a equals 1 - 3u with u = 1/a, and the sizes
satisfy 3 ≤ a ≤ b ≤ 8, i.e. 1/8 ≤ u ≤ 1/3 and t = b/a ≤ 8u.  Only the basic spectral ratio
`qBasic` is used (it is valid for every a).
-/
import LowDensity.CertStatement4

namespace LowDensityLib.Cert

noncomputable section

/-- The parameter domain on the line `w = 1 - 3u`. -/
structure DomZ (u t z : ℝ) : Prop where
  u_ge : 1 / 8 ≤ u
  u_le : u ≤ 1 / 3
  t_ge : 1 ≤ t
  t_le : t ≤ 2
  t_u : t ≤ 8 * u
  z_ge : 2 - u ≤ z
  z_le : z * t ≤ sig u t (1 - 3 * u) ^ 2

/-- The certificate on the line `w = 1 - 3u`: at each point the degree-4 or the degree-3 engine
inequality fails, with the basic spectral ratio. -/
def CertZero (K₀ : ℝ) : Prop :=
  ∀ (side : Bool) (u t z : ℝ), DomZ u t z → cLow side u t (1 - 3 * u) z ≤ 1 →
    Refutes3 K₀ (qBasic u t (1 - 3 * u)) side u t (1 - 3 * u) z ∨
    RefutesDeg3 K₀ (qBasic u t (1 - 3 * u)) side u t (1 - 3 * u) z

end

end LowDensityLib.Cert
