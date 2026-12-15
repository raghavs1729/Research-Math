/-
Statement of the numeric certificate (step S19 of PROOF-OUTLINE).  Real variables
  u = 1/a,  t = b/a,  w = 1 - R/a,  z = |Y - Y| / |Y|,
`side = true`: (Y, V) = (B, A), i.e. (y, v) = (t, 1);  `side = false`: (Y, V) = (A, B).
All formulas are the degree-4, k = 3 specialisation of working note SHELL certificate,
with N = p ≥ K₀ R (no p² branch).  `qBasic` is DENSITY (3): q = 1 - a/s.
-/
import LowDensity.Filter

namespace LowDensity.Cert

noncomputable section

/-- σ = s/a. -/
def sig (u t w : ℝ) : ℝ := 2 + t - w - 3 * u
def yv (side : Bool) (t : ℝ) : ℝ × ℝ := if side then (t, 1) else (1, t)
/-- ρ = (r+1)/a. -/
def rho (u w : ℝ) : ℝ := 1 - w - 2 * u
/-- slope for adding `V` in the presence of `Y`. -/
def slope (u w h : ℝ) : ℝ := 1 + rho u w / (h - u)
/-- (s - x|Y|)/a = v - u x. -/
def icpt (u w h h' : ℝ) : ℝ := h' - u * slope u w h

/-- upper bound for |S - S| / |Y - Y|. -/
def eE (side : Bool) (u t w z : ℝ) : ℝ :=
  let y := (yv side t).1; let v := (yv side t).2
  let x := slope u w y
  x ^ 2 + (x + 1) * icpt u w y v / (y * z)

/-- one step `n ↦ G(n)` in units of |Y - Y|. -/
def stepG (side : Bool) (u t w z n : ℝ) : ℝ :=
  let y := (yv side t).1; let v := (yv side t).2
  let x := slope u w y; let j := slope u w v
  x * j * n + (x * icpt u w v y + icpt u w y v) / (y * z)

/-- upper bound for |2(S-S)| / |Y-Y|. -/
def eW (side : Bool) (u t w z : ℝ) : ℝ := stepG side u t w z (stepG side u t w z (eE side u t w z))
/-- upper bound for |(Y-Y) + 2(S-S)| / |Y-Y|. -/
def eH (side : Bool) (u t w z : ℝ) : ℝ :=
  stepG side u t w z (stepG side u t w z (stepG side u t w z (stepG side u t w z 1)))

/-- lower bound for the pair probability, SHELL (2) with k = 3 and m ≥ z|V|. -/
def cLow (side : Bool) (u t w z : ℝ) : ℝ :=
  let y := (yv side t).1; let v := (yv side t).2
  ((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2

def qBasic (u t w : ℝ) : ℝ := 1 - 1 / sig u t w

/-- d/N with N = K₀ R. -/
def nBound (K₀ : ℝ) (side : Bool) (t w z : ℝ) : ℝ := (yv side t).1 * z / (K₀ * (1 - w))

/-- The parameter domain. -/
structure Dom (u t w z : ℝ) : Prop where
  u_pos : 0 < u
  u_le : u ≤ 1 / 4
  t_ge : 1 ≤ t
  t_le : t ≤ 2
  w_ge : 0 ≤ w
  w_le : w ≤ 2 / 3
  w_u : w ≤ 1 - 4 * u
  z_ge : 2 - u ≤ z
  z_le : z * t ≤ sig u t w ^ 2

/-- What the certificate asserts at a point, for a spectral ratio `q`: there are bounds
`W ≥ eW`, `H ≥ eH`, `0 < W < H` for which the engine inequality fails. -/
def Refutes (K₀ : ℝ) (q : ℝ) (side : Bool) (u t w z : ℝ) : Prop :=
  ∃ W H : ℝ, eW side u t w z ≤ W ∧ eH side u t w z ≤ H ∧ 0 < W ∧ W < H ∧
    H * (nBound K₀ side t w z + (1 - nBound K₀ side t w z) / cheb4 q ^ 2) <
      1 + (max 0 (innerMass q (cLow side u t w z) * H - W)) ^ 2 / (W * (H - W))

/-- TARGET (basic spectral bound, K₀ = 3000). -/
def CertBasic3000 : Prop :=
  ∀ (side : Bool) (u t w z : ℝ), Dom u t w z → cLow side u t w z ≤ 1 →
    Refutes 3000 (qBasic u t w) side u t w z

end

end LowDensity.Cert
