import P.S3.GraphPtCut

/-!
# S3/GraphPtSeedDefs — block B1 of the seed : the pencil matrix `τ(Y − X·x)_J` over `𝕂[X]`

`pencilMat T Y J` is the `J × J` block of the contraction of `τ(z)` by `Y − X · x` (`Y` a vector of polynomials in
`(z, x)`, `X` the polynomial variable), with entries in `𝕂[X]`, `𝕂 = ℂ(z, x)`.
-/

open Circle

noncomputable section

namespace S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃

/-- the block `J × J` of `ι_{Y − X x} τ(z)` over `𝕂[X]` -/
def pencilMat (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (J : Finset (Idx m₁ m₂ m₃)) : Matrix J J (Polynomial K) :=
  Matrix.of fun a b => ∑ u, (Polynomial.C (algebraMap _ K (Y u)) -
    Polynomial.X * Polynomial.C (genPt (some u) : K)) *
      Polynomial.C (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K) u a.1 b.1)

end S3.GPt
