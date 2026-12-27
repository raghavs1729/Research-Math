import P.Circle.S3Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Circle/Chart — objects at a point of a focal chart (focalcentral.md l.11–61, focalpole.md l.20–45)

Definitions only, at a chart point `(t, v)`, `v ∈ E`, `t` small. Conventions:
* `G_i = −p_i` (focalcentral.md l.17); `dG i` is the derivative in `v` of `v ↦ G_i(t,v)`, `d2G i` the
  second derivative (both via `fderiv ℂ`).
* `projL i z = π_i z_i = z_i − e_i u_i(z_i)` (list-`i` part, zero-sum projection).
* `nu z = (u_i(z) + t·dG_i(π_i z_i))_i ∈ ℂ³`; `Ttan = ker nu`; `Kker = ker L_t(y)` (for `t ≠ 0`; the
  continuation to `t = 0` is not defined here); `H0 = Kker ⊓ Ttan`.
* `det3 a b c` is the determinant of three vectors of `ℂ³`; `theta ρ` is `(τ(t) − ρ det(ν·,ν·,ν·))/t`.
* `ωth ρ z p = θ(y, z, p)`; an operator `A` *represents* `h` if `ωth (A z) p = θ(h, z, p)` for all `z, p`
  (well defined modulo `Kker`, which `ωth` kills when the statements' hypotheses hold).
* `Theta ρ i z p = ρ · d²G_i(π_i z_i, π_i p_i)`.
-/

open Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the trilinear form `τ(t)(a, b, c)` -/
def tau3 (T : Trio m₁ m₂ m₃) (t : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, a i * b j * c k * T.tauExp t i j k

namespace FocalChart

variable (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)

/-- `dG_i(t, v)` -/
def dG (i : Fin 3) : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ := -fderiv ℂ (fun v' => G.p t v' i) v

/-- `d²G_i(t, v)` -/
def d2G (i : Fin 3) : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ :=
  -fderiv ℂ (fun v' => fderiv ℂ (fun v'' => G.p t v'' i) v') v

/-- `π_i z_i` -/
def projL (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ := fun a =>
  if listOf a = i then z a - eVec i a * listSum i z else 0

/-- the normal map `ν` -/
def nu (z : Idx m₁ m₂ m₃ → ℂ) : Fin 3 → ℂ := fun i => listSum i z + t * G.dG t v i (projL i z)

/-- tangent space `T = ker ν` -/
def Ttan : Set (Idx m₁ m₂ m₃ → ℂ) := {z | G.nu t v z = 0}

/-- kernel `K = ker L_t(y)` -/
def Kker : Set (Idx m₁ m₂ m₃ → ℂ) := {h | T.Lt t (G.y t v) *ᵥ h = 0}

/-- `H₀ = K ∩ T` -/
def H0 : Set (Idx m₁ m₂ m₃ → ℂ) := G.Kker T t v ∩ G.Ttan t v

/-- determinant of three vectors of `ℂ³` -/
def det3 (a b c : Fin 3 → ℂ) : ℂ := (Matrix.of ![a, b, c]).det

/-- `θ = (τ(t) − ρ det(ν·, ν·, ν·)) / t` -/
def theta (ρ : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  (tau3 T t a b c - ρ * det3 (G.nu t v a) (G.nu t v b) (G.nu t v c)) / t

/-- `ω(z, p) = θ(y, z, p)` -/
def ωth (ρ : ℂ) (z p : Idx m₁ m₂ m₃ → ℂ) : ℂ := G.theta T t v ρ (G.y t v) z p

/-- `A` represents `A_h`: `ω(A z, p) = θ(h, z, p)` -/
def Represents (ρ : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) (A : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) :
    Prop :=
  ∀ z p, G.ωth T t v ρ (A z) p = G.theta T t v ρ h z p

/-- `Θ_i(z, p) = ρ d²G_i(π_i z, π_i p)` -/
def Theta (ρ : ℂ) (i : Fin 3) (z p : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  ρ * G.d2G t v i (projL i z) (projL i p)

end FocalChart

end Circle
