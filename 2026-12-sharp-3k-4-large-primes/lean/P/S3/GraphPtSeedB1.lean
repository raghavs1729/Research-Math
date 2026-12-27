import P.S3.GraphPtSeedFactor
import P.S3.GraphPtSeedEval
import P.S3.GraphPtSeedRank

/-!
# S3/GraphPtSeedB1 — block B1 of the seed at one point

`seedB1`: at a bundle point `(t, v, w)` with `rank L_t(y) = 2k < rank ω` and the conclusion of
`Circle.S45.PtFacts.eigen_K` (named hypothesis `hE`: `τ(h₀ + βw, k, ·) = β τ(y + w, k, ·)` for `k ∈ K_y`), for every
polynomial kernel field `Y` with `Y(p) = Z_t(h₀ + βw)`, every presentation `N = D · ∏_s (X − λ_s(Y))^{2 d_s}`
(product over ALL eigenforms) and every polynomial `E = z^m · det ω_J`: `E(p) · N(p)(β) = 0`.

This is (R) for the product over all orbits, without branch values. It is NOT `RootSeed`: the factor of the orbit
of `sℓ` is not singled out (blocks B1-on-the-bundle and B2).
-/

open Circle

noncomputable section

namespace S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- **B1 at a point**: `β` is a root of the product of all orbit polynomials of `Y` at `p` -/
theorem seedB1 {T : Trio m₁ m₂ m₃} (ED : EigenData T) (G : FocalChart m₁ m₂ m₃) (t : ℂ)
    (v w h₀ : Idx m₁ m₂ m₃ → ℂ) (β : ℂ)
    (hrk : (T.Lt t (G.y t v)).rank = twoK T) (hlt : twoK T < (omegaGen T).rank)
    (hE : ∀ k ∈ G.Kker T t v, Matrix.mulVec (T.Lt t (h₀ + β • w)) k =
      β • Matrix.mulVec (T.Lt t (G.y t v + w)) k)
    (Y : Idx m₁ m₂ m₃ → R) (hY : PolyKernelField T Y)
    (hg : ∀ a, MvPolynomial.eval (ptOf T t (G.y t v + w)) (Y a) = G16.Zt T t (h₀ + β • w) a)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (D E : R) (m : ℕ) (N : Polynomial R)
    (hN : (N.map (algebraMap R K)).map (algebraMap K Kb) =
      Polynomial.C (algebraMap K Kb (algebraMap R K D)) *
        ∏ s, (Polynomial.X - Polynomial.C (ED.lam s (toBar fun a => algebraMap _ K (Y a)))) ^ (2 * ED.d s))
    (hEq : algebraMap R K E =
      (genPt (none : ZX m₁ m₂ m₃) : K) ^ m * (Matrix.of fun a b : J => omegaGen T a.1 b.1).det) :
    MvPolynomial.eval (ptOf T t (G.y t v + w)) E *
      (N.map (MvPolynomial.eval (ptOf T t (G.y t v + w)))).eval β = 0 := by
  set p := ptOf T t (G.y t v + w) with hp
  have hp0 : p none = Complex.exp t := rfl
  have hpne : p none ≠ 0 := by rw [hp0]; exact Complex.exp_ne_zero t
  set e := expBound T * J.card
  have hinjK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hinjB : Function.Injective (algebraMap K Kb) := (algebraMap K Kb).injective
  -- the identity over `𝕂[X]`
  have h1 : Polynomial.C (Matrix.of fun a b : J => omegaGen T a.1 b.1).det * N.map (algebraMap R K) =
      Polynomial.C (algebraMap R K D) * (pencilMat T Y J).det := by
    apply Polynomial.map_injective _ hinjB
    have hdet : algebraMap K Kb (Matrix.of fun a b : J => omegaGen T a.1 b.1).det =
        (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)).det := by
      rw [RingHom.map_det]; rfl
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hN,
      factor_poly ED Y hY J hJ, hdet]
    ring
  -- the identity over `ℂ[z,x][X]`
  have h2 : Polynomial.C (MvPolynomial.X none ^ e * E) * N =
      Polynomial.C (D * MvPolynomial.X none ^ m) * (pencilMatP T Y J).det := by
    apply Polynomial.map_injective _ hinjK
    have hx : algebraMap R K (MvPolynomial.X none) = (genPt (none : ZX m₁ m₂ m₃) : K) := rfl
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, pencilMatP_map]
    simp only [map_mul, map_pow, hx, hEq, Polynomial.C_mul, Polynomial.C_pow] at h1 ⊢
    linear_combination (Polynomial.C (genPt (none : ZX m₁ m₂ m₃) : K) ^ e *
      Polynomial.C (genPt (none : ZX m₁ m₂ m₃) : K) ^ m) * h1
  -- evaluate at `(p, β)`
  have h3 := congrArg (fun P : Polynomial R => (P.map (MvPolynomial.eval p)).eval β) h2
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, map_mul, map_pow, MvPolynomial.eval_X] at h3
  rw [pencilMatP_eval T Y J p hpne β] at h3
  have hminor : (Matrix.of fun a b : J => contract (T.tauZ (p none))
      (fun c => MvPolynomial.eval p (Y c) - β * p (some c)) a.1 b.1).det = 0 := by
    have := minor_zero_of_eigenK T G t v w h₀ β hrk hE J (by rw [hJ]; exact hlt)
    rw [hp0]
    simp only [hg]
    exact this
  rw [hminor, mul_zero, mul_zero] at h3
  have h4 : p none ^ e ≠ 0 := pow_ne_zero _ hpne
  rw [mul_assoc] at h3
  exact (mul_eq_zero.mp h3).resolve_left h4

end S3.GPt
