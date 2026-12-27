import P.Circle.Grid
import P.Circle.Tensor

/-!
# Circle/Overlap — objects of the overlap argument (gradientoverlap.md, quadraticsection.md)

Definitions only. Conventions as in `Grid.lean`; in addition:
* **Extensions.** `IsExt Q R X0 x l f Y` : `Y ∈ V_l` and `Y = f · x_l` on `Ω` (quadraticsection.md l.16).
* **Evaluation vectors.** Instead of the functionals `u_s` (defined only up to scalars,
  quadraticsection.md l.19–25; UNCLEAR U8) we use the evaluation vectors of one list,
  `evalVec … l f = (Y_l^f(s))_{s ∈ S}`. Since `Y_l^f(s) = r_l(s) u_s(f)` with `r_l(s) ≠ 0` generically
  (gradientoverlap.md l.136–140), the space `U` of PROOF.md l.143–157 is a diagonal rescaling of
  `evalSpace … l`; coordinate units, dimensions of `U` and `U²` are unchanged by it.
* **Grid data at a frequency** (gradientoverlap.md l.70–73), for an arc list `X` with the digits of arc
  `i` given as a `Finset ℤ` of representatives `I i`:
  `v_i(s) = Σ_{u ∈ I_i} x_u ζ^{su}`, `p_X(s) = Σ_i Σ_{u ∈ I_i} (u/Q − b_i) x_u ζ^{su}`.
-/

noncomputable section

namespace Circle

open Complex

variable (Q : ℕ) [NeZero Q] (R : ℕ)

/-- `Y` extends `f · x_l` from `Ω` inside `V_l` -/
def IsExt (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ) (l : Fin 3)
    (f Y : ZMod Q → ℂ) : Prop :=
  Y ∈ Vspace Q (X0 l) ∧ ∀ s ∈ Omega Q R, Y s = f s * x l s

/-- evaluation vector of the extension on the run (zero if no extension exists) -/
def evalVec (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ) (l : Fin 3)
    (f : ZMod Q → ℂ) : Srun Q R → ℂ :=
  open Classical in
  if h : ∃ Y, IsExt Q R X0 x l f Y then fun s => h.choose s.1 else 0

/-- the space `U` (for list `l`): span of evaluation vectors of all multipliers -/
def evalSpace (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ) (l : Fin 3) :
    Submodule ℂ (Srun Q R → ℂ) :=
  Submodule.span ℂ ((evalVec Q R X0 x l) '' (multipliers Q R X0 x : Set (ZMod Q → ℂ)))

/-- `U²`: span of pointwise products -/
def evalSquare (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ) (l : Fin 3) :
    Submodule ℂ (Srun Q R → ℂ) :=
  Submodule.span ℂ {w | ∃ a ∈ evalSpace Q R X0 x l, ∃ b ∈ evalSpace Q R X0 x l, w = a * b}

/-- grid data `v_i(s)` of one list: arc `i` has digit representatives `I i` -/
def vData {m : ℕ} (I : Fin m → Finset ℤ) (xl : ZMod Q → ℂ) (s : ZMod Q) : Fin m → ℂ :=
  fun i => ∑ u ∈ I i, xl u * zeta Q ^ (s.val * (u : ZMod Q).val)

/-- grid data `p_X(s)` of one list -/
def pData {m : ℕ} (X : ArcList m) (I : Fin m → Finset ℤ) (xl : ZMod Q → ℂ) (s : ZMod Q) : ℂ :=
  ∑ i, ∑ u ∈ I i, ((u : ℂ) / Q - X.b i) * xl u * zeta Q ^ (s.val * (u : ZMod Q).val)

end Circle
