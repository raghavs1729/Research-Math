import Mathlib
import P.QC.LaurentDeg

/-!
# QD/QSectAlg — frozen algebra statements for `lem:w3-section` (a)

Three self-contained statements (Mathlib + `QC/LaurentDeg` only), each proved in its own file:

* `WindowSectionStmt` (S1, `QSectWin.lean`): a family of `r ≥ 1` Laurent vectors whose Plücker vector has degree `≥ 0`
  for the windows `[B_a, E_a]` has a nonzero Laurent combination with coordinate `a` supported in `[B_a, E_a]`
  ("a bundle of degree `≥ 0` on `ℙ¹` has a nonzero global section"; elementary proof by reduction of a basis at `0`
  and at `∞`, no splitting theorem). Source: `w3-norm.tex` l.73–74 (only one section of the untwisted bundle is
  needed here: its multiples by `1, T, …, T^k` give `k + 1` independent sections of the twisted bundle).
* `SiegelStmt`, `SiegelNumStmt` (S2, `QSectSiegel.lean`): a linear system with coefficients of degree `≤ c` in `ℂ[p]`
  whose solution space over `ℂ(p)` has dimension `≥ m` has a nonzero solution of degree `≤ b` in `ℂ[p]` as soon as
  `(N − m) n_{b+c} < N n_b`; and such a `b` exists depending only on `c`, the number of variables and a lower bound
  for `m / N`. Source: `w3-norm.tex` l.76–84 (the count, with a spanning set of rows in place of generic points).
* `BaseChangeStmt` (S3, `QSectBC.lean`): a subspace is cut out by finitely many linear equations, and the same
  equations cut out its extension of scalars along a field homomorphism.
-/

open Polynomial LaurentPolynomial

noncomputable section

namespace Circle.QSect

open Circle.QC

/-- Plücker coordinate (the tree's `QC.plk`, unfolded) -/
def pl {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {r : ℕ} (w : Fin r → ι → R)
    (I : {I : Finset ι // I.card = r}) : R :=
  (Matrix.of fun j k : Fin r => w j (I.1.equivFin.symm (k.cast I.2.symm))).det

/-- **S1**: degree `≥ 0` gives a nonzero section in the windows -/
def WindowSectionStmt : Prop :=
  ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ), 0 < r →
    ∀ (w : Fin r → ι → K[T;T⁻¹]) (B E : ι → ℤ),
    (∃ I : {I : Finset ι // I.card = r}, pl w I ≠ 0) →
    (∀ I I' : {I : Finset ι // I.card = r}, pl w I ≠ 0 → pl w I' ≠ 0 →
      0 ≤ (lo (pl w I) - ∑ v ∈ I.1, B v) + (∑ v ∈ I'.1, E v - hi (pl w I'))) →
    ∃ g : Fin r → K[T;T⁻¹], (∃ a, ∑ j, g j * w j a ≠ 0) ∧
      ∀ a, ∀ k ∈ (∑ j, g j * w j a).coeff.support, B a ≤ k ∧ k ≤ E a

/-- **S2**: Siegel's lemma over `ℂ[p]` -/
def SiegelStmt : Prop :=
  ∀ (σ : Type) [Fintype σ] (R N : Type) [Fintype R] [Fintype N] [DecidableEq N] (c b m : ℕ)
    (E : Matrix R N (MvPolynomial σ ℂ)), (∀ i j, (E i j).totalDegree ≤ c) →
    (∃ v : Fin m → N → FractionRing (MvPolynomial σ ℂ),
        LinearIndependent (FractionRing (MvPolynomial σ ℂ)) v ∧
        ∀ k i, ∑ j, algebraMap _ (FractionRing (MvPolynomial σ ℂ)) (E i j) * v k j = 0) →
    (Fintype.card N - m) * Nat.choose (b + c + Fintype.card σ) (Fintype.card σ) <
      Fintype.card N * Nat.choose (b + Fintype.card σ) (Fintype.card σ) →
    ∃ Y : N → MvPolynomial σ ℂ, Y ≠ 0 ∧ (∀ j, (Y j).totalDegree ≤ b) ∧ ∀ i, ∑ j, E i j * Y j = 0

/-- **S2'**: the degree `b` of Siegel's lemma depends only on `c`, the number of variables and `ρ ≤ m / N` -/
def SiegelNumStmt : Prop :=
  ∀ (s c : ℕ) (ρ : ℝ), 0 < ρ → ∃ b : ℕ, ∀ N m : ℕ, 0 < N → ρ * N ≤ m →
    (N - m) * Nat.choose (b + c + s) s < N * Nat.choose (b + s) s

/-- **S3**: equations of a subspace and of its extension of scalars -/
def BaseChangeStmt : Prop :=
  ∀ (K F : Type) [Field K] [Field F] (ψ : K →+* F) (ι : Type) [Fintype ι] [DecidableEq ι]
    (𝒰 : Submodule K (ι → K)),
    ∃ (t : ℕ) (n : Fin t → ι → K), (∀ h, h ∈ 𝒰 ↔ ∀ i, ∑ a, n i a * h a = 0) ∧
      ∀ y : ι → F, y ∈ Submodule.span F ((fun (h : ι → K) a => ψ (h a)) '' (𝒰 : Set (ι → K))) ↔
        ∀ i, ∑ a, ψ (n i a) * y a = 0

end Circle.QSect
