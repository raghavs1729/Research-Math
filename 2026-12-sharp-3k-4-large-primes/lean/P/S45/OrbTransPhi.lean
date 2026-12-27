import P.Claim4.Statement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Polynomial.Basic

/-!
# S45/OrbTransPhi — block (B2/B3) of `Iso3.OrbitLinesTransfer`: the polynomial encoding of the line clause

Over any commutative ring `R`: for an array `τ`, vectors `x` (the point) and `w` (a kernel vector), values
`c_t` (of the eigenforms on `w`), exponents `d`, a set of coordinates `J` and an index `s`,

  `ω_J = (ι_x τ)|_J`, `δ = det ω_J`, `A = adj(ω_J) (ι_w τ)|_J` (`= δ ω_J⁻¹ L(w)_J`),
  `Q = ∏_{t ≠ s} (A − c_t δ)^{2 d_t}`, `Π = adj(ω_J) (ι_x τ)|_{J × D}` (`= δ ·` the projection to `ℂ^J` along
  `ker ι_x τ`), `Ψ = Q Π`, and `PhiR α β = (Ψ e_α)ᵀ ω_J (Ψ e_β)`.

`PhiR` is natural in `R` (`PhiR_map`) and depends on `(c, d, s)` only up to a permutation of the indices
(`PhiR_perm`).
-/

open Matrix Polynomial

noncomputable section

namespace Circle

namespace S45

namespace OrbTrans

variable {m₁ m₂ m₃ : ℕ} {R : Type*} [CommRing R] {n : ℕ}

/-- `(ι_x τ)_{vw} = Σ_u x_u τ(u, v, w)` over a commutative ring -/
def ctr (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R :=
  fun v w => ∑ u, x u * τ u v w

/-- the `J × J` block of `ι_x τ` -/
def blk (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) : Matrix J J R :=
  fun a b => ctr τ x a.1 b.1

/-- `A = adj(ω_J) L(w)_J` -/
def Aop (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x w : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) : Matrix J J R :=
  (blk τ x J).adjugate * blk τ w J

/-- `∏_{t ≠ s} (X − c_t δ)^{2 d_t}` -/
def pencilPoly (c : Fin n → R) (δ : R) (d : Fin n → ℕ) (s : Fin n) : Polynomial R :=
  ∏ t ∈ Finset.univ.erase s, (X - C (c t * δ)) ^ (2 * d t)

/-- `Π = adj(ω_J) (ι_x τ)|_{J × D}` -/
def Pim (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) : Matrix J (Idx m₁ m₂ m₃) R :=
  (blk τ x J).adjugate * (Matrix.of fun (a : J) (v : Idx m₁ m₂ m₃) => ctr τ x a.1 v)

/-- `Ψ = Q Π` -/
def Psim (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x w : Idx m₁ m₂ m₃ → R)
    (c : Fin n → R) (d : Fin n → ℕ) (J : Finset (Idx m₁ m₂ m₃)) (s : Fin n) :
    Matrix J (Idx m₁ m₂ m₃) R :=
  Polynomial.aeval (Aop τ x w J) (pencilPoly c (blk τ x J).det d s) * Pim τ x J

/-- **the encoding**: `PhiR α β = (Ψ e_α)ᵀ ω_J (Ψ e_β)` -/
def PhiR (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x w : Idx m₁ m₂ m₃ → R)
    (c : Fin n → R) (d : Fin n → ℕ) (J : Finset (Idx m₁ m₂ m₃)) (s : Fin n) (α β : Idx m₁ m₂ m₃) : R :=
  ∑ a : J, ∑ b : J, Psim τ x w c d J s a α * blk τ x J a b * Psim τ x w c d J s b β

end OrbTrans

end S45

end Circle
