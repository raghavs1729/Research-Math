import P.Circle.S4Defs
import Mathlib.Algebra.Polynomial.Roots

/-!
# Circle/S5Defs — objects of PROOF.md §5 (focalroots.md, graphroots.md)

Definitions only. Conventions:
* A **coefficient window** for list `l` assigns to each arc `a` of `l` integers `lo a ≤ hi a`
  (focalroots.md l.20–23: `[L_v, U_v] ⊂ [Q b_v, Q e_v]`, differing from `Q b_v`, `Q e_v` by `O(1)`).
* A **digit family** `X(T)` on the window: `X_a(T) = Σ_{u=lo a}^{hi a} ξ_{a,u} T^u` with coefficients
  `ξ : Idx → ℤ → ℂ` (only `u ∈ [lo a, hi a]` used). Exponents are nonnegative in every use
  (starts lie in `[0,1)`), so `X_a ∈ ℂ[T]`; negative `u` are cut off by `Int.toNat` and excluded
  by the hypothesis `0 ≤ lo a` in the statements.
* `rootPoly Q f X = f(T^Q, X(T)) ∈ ℂ[T]`; `jacPoly Q f l X Y = d_{x_l} f(T^Q, X(T))[Y(T)]`.
* `ωAt T z x` is `ι_x τ_z` at a complex point (`z ≠ 0`).
-/

open Polynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the Laurent (here: polynomial) family `X_a(T) = Σ_{u ∈ [lo a, hi a]} ξ a u T^u` -/
def digitFamily (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) (a : Idx m₁ m₂ m₃) : ℂ[X] :=
  ∑ u ∈ Finset.Icc (lo a) (hi a), C (ξ a u) * X ^ u.toNat

/-- `f(T^Q, X(T))` -/
def rootPoly (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) : ℂ[X] :=
  MvPolynomial.aeval (fun o => Option.elim o (X ^ Q) Xf) f

/-- `d_{x_l} f(T^Q, X(T))[Y(T)]` -/
def jacPoly (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3) (Xf Y : Idx m₁ m₂ m₃ → ℂ[X]) :
    ℂ[X] :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    rootPoly Q (MvPolynomial.pderiv (some a) f) Xf * Y a

/-- nonzero roots of a polynomial, as a finset -/
def nzRoots (P : ℂ[X]) : Finset ℂ := P.roots.toFinset.filter (· ≠ 0)

/-- `ι_x τ_z` at a complex point -/
def omegaAt (T : Trio m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  contract (T.tauZ z) x

/-- evaluate a family of polynomials at a point -/
def evalFamily (Xf : Idx m₁ m₂ m₃ → ℂ[X]) (t : ℂ) : Idx m₁ m₂ m₃ → ℂ := fun a => (Xf a).eval t

end Circle
