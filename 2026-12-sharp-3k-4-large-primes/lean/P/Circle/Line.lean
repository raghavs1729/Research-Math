import P.Circle.Overlap
import P.Circle.B1Statements
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import P.Circle.Generic

/-!
# Circle/Line — separated responses `F_X` and gradients `α_X` (gradientoverlap.md l.21–40, 175–184)

Definitions only (no proofs needed). Conventions:
* A **separated response** is a triple of rational functions `F_l = num_l / den_l` on `D`, each in the
  variables of list `l` only, `num_l` homogeneous of degree `d_l + 1` and `den_l` of degree `d_l`
  (homogeneous of degree one). `IsLineResponse MM R` says that for generic `v ∈ E` and `p` the list-sum
  projection of the kernel of the local test is the line of `(u_l(p) + F_l(v))_l`
  (= the conclusion of `lineStructure`).
* **Gradients** (gradientoverlap.md l.25–30): `α_{l,a}(v) = ∂_a F_l(v) − c·b_a` for `a` in list `l`,
  where `b_a` is the lifted start of arc `a` and `c = 1` in the increment-zero case used by PROOF.md
  (gradientoverlap.md l.29: "c = 1 in the first case"). Gradients are taken in all coordinates; they
  matter only modulo constant vectors on each list (differences of rows, l.48–50).
* **Line coordinates** at a run frequency `s`: `r_l(s) = u_l(p(s)) + F_l(v(s))` (l.175–177), with the
  grid data `v(s)`, `p(s)` of `Overlap.lean` (powers counted from the lifted starts).
* Digit coefficients of a frequency-side input `x` are recovered by the inverse transform `digitsOf`.
-/

open MvPolynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- a separated, homogeneous-of-degree-one rational response -/
structure SeparatedResponse (m₁ m₂ m₃ : ℕ) where
  num : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ
  den : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ
  den_ne : ∀ l, den l ≠ 0
  local_vars : ∀ l, ∀ c ∈ (num l).support ∪ (den l).support, ∀ a, c a ≠ 0 → listOf a = l
  homog : ∀ l, ∃ d : ℕ, MvPolynomial.IsHomogeneous (num l) (d + 1) ∧ MvPolynomial.IsHomogeneous (den l) d

namespace SeparatedResponse

variable (Rsp : SeparatedResponse m₁ m₂ m₃)

/-- `F_l(v)` -/
def F (l : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ) : ℂ := eval v (Rsp.num l) / eval v (Rsp.den l)

/-- `∂_a F_l(v)` by the quotient rule -/
def grad (l : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) : ℂ :=
  (eval v (pderiv a (Rsp.num l)) * eval v (Rsp.den l) -
    eval v (Rsp.num l) * eval v (pderiv a (Rsp.den l))) / eval v (Rsp.den l) ^ 2

end SeparatedResponse

/-- lifted start of the arc indexed by `a` -/
def Trio.startOf (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℝ
  | Sum.inl i => T.A.b i
  | Sum.inr (Sum.inl j) => T.B.b j
  | Sum.inr (Sum.inr k) => T.C.b k

/-- `α_{l,a}(v) = ∂_a F_l(v) − c · b_a` -/
def alpha (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (c : ℂ) (l : Fin 3)
    (v : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) : ℂ :=
  Rsp.grad l v a - c * (T.startOf a : ℂ)

/-- projection to `E` -/
def projE' (x : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ := fun v =>
  x v - (∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf v), x w) /
    ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card : ℂ)

/-- the line property of `lineStructure` for a given response -/
def IsLineResponse (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  Generically (σ := Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) (K := ℂ) fun xp =>
    let v := projE' (fun a => xp (Sum.inl a))
    let p := fun a => xp (Sum.inr a)
    (∀ l, eval v (Rsp.den l) ≠ 0) ∧
    Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) v + contract Jform p))) =
      Submodule.span ℂ {fun l => listSum l p + Rsp.F l v}

/-- inverse transform: digit coefficients of a frequency-side vector -/
def digitsOf (Q : ℕ) [NeZero Q] (x : ZMod Q → ℂ) : ZMod Q → ℂ :=
  fun u => (1 / (Q : ℂ)) * ∑ s : ZMod Q, x s * (zeta Q)⁻¹ ^ (s.val * u.val)

end Circle
