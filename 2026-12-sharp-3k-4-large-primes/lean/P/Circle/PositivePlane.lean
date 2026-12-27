import P.Circle.S4Defs

/-!
# Circle/PositivePlane — the positive plane `𝒰_Q` (fielddescent.md l.77–256)

Definitions only. This replaces the existence-only interface of U17 by a concrete object.

**Construction, following fielddescent.md.**
* Grid of order `Q`, `q = e^{2πi/Q}`, `T_s = q^s`; digits of arc `a` (`digitsOfArc`): closed or open
  per list (parameter `closed`; PROOF.md: closed, closed, open; QUARTER.md: all closed).
* Inputs (l.92–103): `x_a(T,p) = Σ_{a'} p_{a'} Σ_{u ∈ digits a} q^{j(a') u} T^u / D'_l(q^u)` for `a'` in the
  list `l` of `a`, `j(a')` its position, `D'_l` the derivative of the monic polynomial with roots `q^u`
  at the digits of list `l`. `xAt s a`, `xDerAt s a` are `x_a(T_s, p)` and `∂_T x_a(T_s, p)` as linear
  polynomials in `p` (variables indexed by `Idx`: `p_{a'}` is `p_{X,j}`).
* Sections (l.145–212): output coefficients `c a u` polynomial in `p` of multidegree `d_F + 1` on the
  own list and `d_F` on the others, for digits `u` of arc `a`; output `Y_a(T,p) = Σ_u c a u · T^u`,
  `y_l = Σ_{a ∈ l} Y_a`. Value conditions, as polynomial identities in `p`:
  - on `Ω' = {⌊aQ⌋+1, …, Q}`: `y_l u_{l'}(x) = y_{l'} u_l(x)` (outputs proportional to the input sums);
  - on `S = {1, …, ⌊aQ⌋ − L}`: `y_l r_{l'} = y_{l'} r_l` after clearing denominators, with the response
    `r_l = t_l + F_l(v) − Σ_{a ∈ l} b_a v_a` in the coordinates (5): `v = x(T_s,p)`,
    `t_l = (Σ_{a∈l} ∂_T x_a(T_s,p)) / (Q T_s^{Q−1})`.
  - twist `k` (sections of `ℋ_Q(−k·∞)`): `c a u = 0` unless `u + k ≤` some digit of arc `a`.
  `GammaSet` is the set of these sections.
* Fields in `x` (l.250–256): over `K_T = ℂ(T, x)` (the type `Kzx`, its variable `none` read as `T`),
  `p = (G(T)ᵗ)⁻¹ x` (block diagonal `G`), `fieldX c a = Σ_u c a u (p) T^u`. `GammaSpan` is their
  `K_T`-span: the generic fibre of the twisted bundle in the variables `x`.
* Descent (l.250–256): `posPlane` is the `ℂ(z, x)`-span of the polynomial fields `Y(z,x)` whose
  substitution `z = T^Q` lies in `GammaSpan`. For the twist `k` at a Harder–Narasimhan drop
  (`B3.12`), this is `𝒰_Q` of PROOF.md l.226–235.

The choice of the twist (`k ≥ ηQ` at a degree gap) is part of the statement `positivePlane_orbit`,
not of the definition.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- position of an arc within its list -/
def jIndex : Idx m₁ m₂ m₃ → ℕ
  | Sum.inl i => i.val
  | Sum.inr (Sum.inl j) => j.val
  | Sum.inr (Sum.inr k) => k.val

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)

/-- digits of arc `a` on the grid of order `Q` -/
def digitsOfArc (a : Idx m₁ m₂ m₃) : Finset ℤ :=
  if closed (listOf a) then Finset.Icc ⌈(Q : ℝ) * T.startOf a⌉ ⌊(Q : ℝ) * T.endOf a⌋
  else Finset.Ioo ⌊(Q : ℝ) * T.startOf a⌋ ⌈(Q : ℝ) * T.endOf a⌉

/-- all digits of list `l` -/
def digitsOfList (l : Fin 3) : Finset ℤ :=
  (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l).biUnion (T.digitsOfArc Q closed)

/-- `D'_l(q^u) = ∏_{u' ≠ u} (q^u − q^{u'})` over the digits of list `l` -/
def Dprime (l : Fin 3) (u : ℤ) : ℂ :=
  ∏ u' ∈ (T.digitsOfList Q closed l).erase u, (zeta Q ^ u - zeta Q ^ u')

/-- coefficient of `p_{a'}` in `x_a(T_s, p)` -/
def gAt (s : ℕ) (a' a : Idx m₁ m₂ m₃) : ℂ :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q closed a,
      zeta Q ^ ((jIndex a' : ℤ) * u) * (zeta Q ^ (s : ℤ)) ^ u / T.Dprime Q closed (listOf a) u
  else 0

/-- coefficient of `p_{a'}` in `∂_T x_a(T_s, p)` -/
def gDerAt (s : ℕ) (a' a : Idx m₁ m₂ m₃) : ℂ :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q closed a,
      zeta Q ^ ((jIndex a' : ℤ) * u) * (u : ℂ) * (zeta Q ^ (s : ℤ)) ^ (u - 1) /
        T.Dprime Q closed (listOf a) u
  else 0

/-- `x_a(T_s, p)` as a linear polynomial in `p` -/
def xAt (s : ℕ) (a : Idx m₁ m₂ m₃) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ a', MvPolynomial.C (T.gAt Q closed s a' a) * MvPolynomial.X a'

/-- `∂_T x_a(T_s, p)` -/
def xDerAt (s : ℕ) (a : Idx m₁ m₂ m₃) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ a', MvPolynomial.C (T.gDerAt Q closed s a' a) * MvPolynomial.X a'

end Trio

/-- sum over list `l` of a vector of polynomials -/
def lsum (l : Fin 3) (v : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), v a

/-- multihomogeneous of multidegree `deg` (one degree per list) -/
def MultiHomog (f : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (deg : Fin 3 → ℕ) : Prop :=
  ∀ c ∈ f.support, ∀ l : Fin 3,
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), c a = deg l

/-- the substitution `z = T^Q` on polynomials in `(z, x)` -/
def substTQ (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  aeval (fun o => Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a))) f

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
  (closed : Fin 3 → Bool) (L dF k : ℕ)

/-- output sum `y_l(T_s, p)` of a section `c` -/
def yAt (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (s : ℕ) (l : Fin 3) :
    MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    ∑ u ∈ T.digitsOfArc Q closed a, c a u * MvPolynomial.C ((zeta Q ^ (s : ℤ)) ^ u)

/-- numerator and denominator of the response `r_l = t_l + F_l(v) − b·v` at `T_s`
(the response is `rNum / den_l(v)`) -/
def rNum (s : ℕ) (l : Fin 3) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  let v := T.xAt Q closed s
  let t := lsum l (T.xDerAt Q closed s) * MvPolynomial.C (1 / ((Q : ℂ) * (zeta Q ^ (s : ℤ)) ^ (Q - 1)))
  let bv := lsum l (fun a => MvPolynomial.C ((T.startOf a : ℝ) : ℂ) * v a)
  t * aeval v (Rsp.den l) + aeval v (Rsp.num l) - bv * aeval v (Rsp.den l)

def rDen (s : ℕ) (l : Fin 3) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  aeval (T.xAt Q closed s) (Rsp.den l)

/-- the sections of `ℋ_Q(−k·∞)` (fielddescent.md l.145–212) -/
def GammaSet : Set (Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :=
  {c | (∀ a u, c a u ≠ 0 → u ∈ T.digitsOfArc Q closed a ∧
          ∃ u' ∈ T.digitsOfArc Q closed a, u + k ≤ u') ∧
       (∀ a u, MultiHomog (c a u) (fun l => if l = listOf a then dF + 1 else dF)) ∧
       (∀ s ∈ Finset.Icc (⌊T.A.mass * Q⌋₊ + 1) Q, ∀ l l' : Fin 3,
          T.yAt Q closed c s l * lsum l' (T.xAt Q closed s) =
            T.yAt Q closed c s l' * lsum l (T.xAt Q closed s)) ∧
       (∀ s ∈ Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l l' : Fin 3,
          T.yAt Q closed c s l * T.rNum Rsp Q closed s l' * T.rDen Rsp Q closed s l =
            T.yAt Q closed c s l' * T.rNum Rsp Q closed s l * T.rDen Rsp Q closed s l')}

/-- `K_T = ℂ(T, x)`: the type `Kzx` with its variable `none` read as `T` -/
abbrev KT (m₁ m₂ m₃ : ℕ) := Kzx m₁ m₂ m₃

/-- the variable `T` and the variables `x` in `K_T` -/
def varT : KT m₁ m₂ m₃ := genPt (none : ZX m₁ m₂ m₃)
def varX : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃ := fun a => genPt (some a)

/-- the block-diagonal matrix `G(T)` over `K_T` (`x = Gᵗ p`) -/
def Gmat : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (KT m₁ m₂ m₃) := fun a' a =>
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q closed a,
      algebraMap ℂ _ (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q closed (listOf a) u) * varT ^ u
  else 0

/-- `p = (Gᵗ)⁻¹ x` -/
def pOfX : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃ := (Matrix.transpose (T.Gmat Q closed))⁻¹ *ᵥ varX

/-- the field of a section in the variables `x`: `Y_a(T, x) = Σ_u c a u (p(T,x)) T^u` -/
def fieldX (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃ :=
  fun a => ∑ u ∈ T.digitsOfArc Q closed a, aeval (T.pOfX Q closed) (c a u) * varT ^ u

/-- the generic fibre of `ℋ_Q(−k·∞)` in the variables `x` -/
def GammaSpan : Submodule (KT m₁ m₂ m₃) (Idx m₁ m₂ m₃ → KT m₁ m₂ m₃) :=
  Submodule.span _ (T.fieldX Q closed '' T.GammaSet Rsp Q closed L dF k)

/-- **the positive plane** `𝒰_Q` (for the twist `k`): the `ℂ(z,x)`-span of the polynomial fields
`Y(z, x)` with `Y(T^Q, x) ∈ GammaSpan` -/
def posPlane : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :=
  Submodule.span _ {Y' | ∃ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
    Y' = (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∧
    (fun a => algebraMap _ (KT m₁ m₂ m₃) (substTQ Q (Y a))) ∈ T.GammaSpan Rsp Q closed L dF k}

end Trio

end Circle
