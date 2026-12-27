import P.Circle.Line
import P.Circle.B2Statements
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Circle/S3Defs — objects of PROOF.md §3 (BLUEPRINT-35 B3.1–B3.18)

Definitions only. Conventions (added to those of `Defs`, `Generic`, `Tensor`, `Line`):

* **Exponential coordinates** (BLUEPRINT-35 "Fixed notation"): `L_t(y) = ι_y τ(t)` with `τ(t)` the
  exponential tensor (entries `exp(t(b_i+b_j+b_k−K))`). Full arc coordinates are `(z, x)` with
  `z = e^t`, `x_v = e^{t b_v} y_v` (the start shift of PROOF.md l.212–213; B2.0a).
* **Unit vectors** `eVec l`: the first coordinate of list `l` (so `u_l(eVec l) = 1` when list `l` is
  nonempty).
* **Focal graph data (B3.1).** `FocalChart` packages a base point `v₀ ∈ E`, radii and a function
  `p(t, v) ∈ ℂ³`; the *properties* (holomorphy, `p(0,v) = −F(v)`, rank `2k` off `t = 0`, locality) are
  the content of `focalGraph_exists` in `S3Statements.lean`, not fields here.
* **Points of the graph** in full arc coordinates: `graphPoints`.
* **Projected equations (B3.8)**: `f ∈ ℂ[z][x]` (variables `ZX`, `none = z`), in the variables of list
  `l` and `z` only; *Laurent-primitive* = not divisible by `z` and by no `z − c`, `c ≠ 0`; it is the
  projected equation if the polynomials in `(z, x_l)` vanishing on the projected graph are exactly its
  multiples (ideal-theoretic Zariski closure, M9).
* **Joint eigenforms (U18, B3.10).** Over `K̄ = AlgebraicClosure ℂ(z,x)`: `EigenData` is the factor
  data of `pfaffianSquareFactor` (LineStatements) at the generic point, with linear forms `lam s` on
  `K̄^D` restricted to vectors of `H`. The **active set** of a subspace `𝒰 ⊆ H` is the set of `s` with
  `lam s` not identically zero on `𝒰`. A **Galois orbit** is a set of indices whose forms are permuted
  transitively by `K̄ ≃ₐ[ℂ(z,x)] K̄` (acting on the values at `ℂ(z,x)`-rational vectors).
-/

open Matrix Module

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the exponential tensor `τ(t)` -/
def Trio.tauExp (T : Trio m₁ m₂ m₃) (t : ℂ) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
  altExtend fun i j k => Complex.exp (t * ((T.A.b i + T.B.b j + T.C.b k - T.K i j k : ℝ) : ℂ))

/-- `L_t(y) = ι_y τ(t)` -/
def Trio.Lt (T : Trio m₁ m₂ m₃) (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  contract (T.tauExp t) y

/-- the first coordinate of list `l` (zero if the list is empty) -/
def eVec (l : Fin 3) : Idx m₁ m₂ m₃ → ℂ := fun a =>
  match l, a with
  | 0, Sum.inl i => if i.val = 0 then 1 else 0
  | 1, Sum.inr (Sum.inl j) => if j.val = 0 then 1 else 0
  | 2, Sum.inr (Sum.inr k) => if k.val = 0 then 1 else 0
  | _, _ => 0

/-- data of a focal chart (B3.1); properties are stated in `S3Statements` -/
structure FocalChart (m₁ m₂ m₃ : ℕ) where
  v₀ : Idx m₁ m₂ m₃ → ℂ
  ε : ℝ
  ρ : ℝ
  p : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ

/-- `y(t, v) = v + t Σ_l p_l(t,v) e_l` -/
def FocalChart.y (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  v + t • ∑ l, G.p t v l • eVec l

/-- points of the graph in full arc coordinates `(z, x) = (e^t, e^{t b} y)`, `0 < |t| < ε`,
`v ∈ E` with `‖v − v₀‖ < ρ` -/
def FocalChart.graphPoints (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) :
    Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) :=
  {pt | ∃ t v, 0 < ‖t‖ ∧ ‖t‖ < G.ε ∧ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧
    ‖v - G.v₀‖ < G.ρ ∧
    pt = (Complex.exp t, fun a => Complex.exp (t * (T.startOf a : ℂ)) * G.y t v a)}

/-- evaluate a polynomial in `(z, x)` at a point -/
def evalZX (pt : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : ℂ :=
  MvPolynomial.eval (fun o => Option.elim o pt.1 pt.2) f

/-- `f` involves only `z` and the variables of list `l` -/
def OnlyList (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∀ c ∈ f.support, ∀ a : Idx m₁ m₂ m₃, c (some a) ≠ 0 → listOf a = l

/-- Laurent-primitive in `z`: divisible neither by `z` nor by any `z − c`, `c ≠ 0` -/
def LaurentPrimitive (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ¬ (MvPolynomial.X none ∣ f) ∧ ∀ c : ℂ, c ≠ 0 → ¬ (MvPolynomial.X none - MvPolynomial.C c ∣ f)

/-- homogeneous in the `x` variables (`z` has weight zero) -/
def HomogX (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∃ d : ℕ, ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = d

/-- `f` is the projected equation of `X ⊆ ℂ^× × D` on list `l`: among polynomials in `(z, x_l)`,
those vanishing on `X` are exactly the multiples of `f` -/
def IsProjEq (X : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    Prop :=
  OnlyList l f ∧ ∀ g, OnlyList l g → ((∀ pt ∈ X, evalZX pt g = 0) ↔ f ∣ g)

/-- the generic contraction `ω(z,x)` over `ℂ(z,x)` -/
def omegaGen (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kzx m₁ m₂ m₃) :=
  contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃)) (fun v => genPt (some v))

/-- the generic kernel `H = ker ω` -/
def Hgen (T : Trio m₁ m₂ m₃) : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :=
  LinearMap.ker (omegaGen T).mulVecLin

/-- `K̄` -/
abbrev Kbar (m₁ m₂ m₃ : ℕ) := AlgebraicClosure (Kzx m₁ m₂ m₃)

/-- vectors over `ℂ(z,x)` viewed over `K̄` -/
def toBar (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃ :=
  fun a => algebraMap _ _ (h a)

/-- joint eigenform data at the generic point (commuting.md (1), squared; B3.10) -/
structure EigenData (T : Trio m₁ m₂ m₃) where
  n : ℕ
  lam : Fin n → (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) →ₗ[Kbar m₁ m₂ m₃] Kbar m₁ m₂ m₃
  d : Fin n → ℕ
  distinct : ∀ s s', s ≠ s' → ∃ h ∈ Hgen T, lam s (toBar h) ≠ lam s' (toBar h)
  at_x : ∀ s, lam s (toBar (fun v => genPt (some v))) = 1
  sum_d : ∑ s, 2 * d s = (omegaGen T).rank
  factor : ∀ (J : Finset (Idx m₁ m₂ m₃)), J.card = (omegaGen T).rank → ∀ h ∈ Hgen T,
    (Matrix.of fun a b : J =>
        algebraMap _ (Kbar m₁ m₂ m₃) (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1)).det =
      (Matrix.of fun a b : J => algebraMap _ (Kbar m₁ m₂ m₃) (omegaGen T a.1 b.1)).det *
        ∏ s, lam s (toBar h) ^ (2 * d s)

/-- active set of a subspace `𝒰 ⊆ H` -/
def EigenData.active {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Set (Fin ED.n) :=
  {s | ∃ Y ∈ 𝒰, ED.lam s (toBar Y) ≠ 0}

/-- a single Galois orbit of eigenforms -/
def EigenData.IsOrbit {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Set (Fin ED.n)) : Prop :=
  Δ.Nonempty ∧ ∀ s ∈ Δ, ∀ s' ∈ Δ, ∃ σ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃,
    ∀ h ∈ Hgen T, ED.lam s' (toBar h) = σ (ED.lam s (toBar h))

/-- polynomial kernel fields: `Y ∈ ℂ[z,x]^D` with `ω(z,x) Y = 0` -/
def PolyKernelField (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T

end Circle
