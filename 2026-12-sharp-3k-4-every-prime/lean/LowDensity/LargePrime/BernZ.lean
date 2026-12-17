/-
# `BernZ`: a verified Bernstein positivity checker for trivariate integer polynomials

A computable checker, meant to be evaluated by the kernel (`decide +kernel`: no compiled code,
no extra axioms), proving that an integer polynomial in three variables is positive on a box with
rational corners.

## Data representation

* A polynomial is a dense array `p : Arr3 = List (List (List ℤ))`, `p[i][j][k]` being the
  coefficient of `x^i y^j z^k`; its value is `eval3 p x y z = Σ_{i,j,k} p[i][j][k] x^i y^j z^k`
  (nested Horner evaluation; `simp [eval3]; ring` turns it into an explicit polynomial, see
  `polyData_eval`).  Ragged arrays are allowed: `checkBox` first pads `p` with zeros to a
  rectangular array (`rect`, `eval3_rect`); the degrees are read off the padded shape.
* A box `b : Box3 = ⟨a0, h0, a1, h1, a2, h2, D⟩` (all integers) is
  `[a0/D, (a0+h0)/D] × [a1/D, (a1+h1)/D] × [a2/D, (a2+h2)/D]`; the checker requires `D > 0` and
  `h0, h1, h2 > 0`.  Membership is `b.Mem x y z` (with real divisions; `Box3.mem_iff` gives the
  multiplied-out form).  `PosOn p b` means `∀ x y z, b.Mem x y z → 0 < eval3 p x y z`.

## Algorithm

Along an axis with degree `n`, the coefficient list `c` of `P(U, V) = Σ c_k U^k V^(n-k)` is
replaced by the coefficients (of `u^i v^(n-i)`) of `Q(u, v) = P((A+H) u + A v, D (u + v))`.  At
`u = t`, `v = 1 - t` this is `Σ_k c_k (A + H t)^k D^(n-k) = D^n · Σ_k c_k ((A + H t)/D)^k`, so the
coefficients of `Q` are the scaled Bernstein coefficients of the polynomial on `[A/D, (A+H)/D]`.
This is done by two integer Horner passes: `shiftL` (`P(A w + H u, D w)`, with the precomputed
powers `dpow D n = [D^n, …, D, 1]`) and `bernL` (`w ↦ u + v`, additions only, no binomials).
The same generic code (`Ops`) runs on scalars (axis `z`), on rows viewed as vectors (axis `y`)
and on planes viewed as vectors (axis `x`), so no transposition is needed.  If all resulting
coefficients are positive, then `p > 0` on the box: `D^(n0+n1+n2) · p(x, y, z)` is a sum of
nonnegative Bernstein terms, at least one of which is positive.

The proofs and the kernel evaluation use the same functions.  The proof uses the homogeneous
evaluation `hevN n l u v = Σ_k l_k u^k v^(n-k)` with an explicit degree; it is linear under padded
list addition, so the tensor-product argument is one generic per-axis lemma (`hevN_axisT`)
applied three times (`ev3_bern3`).

## Main results

* `checkBox_sound : checkBox p b = true → PosOn p b`;
* `cover_sound : cover p n ax b = true → PosOn p b` (bisection with fuel `n`, splitting along the
  axes `ax, ax+1, ax+2, …` (mod 3); `D` is doubled at each split);
* splitting a big certificate into several kernel theorems: `PosOn.split`, or the slicing API
  `coverSlice` / `coverSlice_sound` / `SliceOK.trans` / `SliceOK.posOn` (`frontier d ax b` lists
  the `2^d` sub-boxes at depth `d`; `leaves p n ax b` counts leaves and `checkBox` calls, for
  planning with `#eval`);
* two variables: `Box2`, `eval2`, `PosOn2`, `checkBox2`, `cover2`, `checkBox2_sound`,
  `cover2_sound`, `PosOn2.split`, implemented by the 3D checker with degree `0` in `z`
  (`lift2`, `eval3_lift2`).

Typical use:
```
theorem h : cover p 30 0 ⟨a0, h0, a1, h1, a2, h2, D⟩ = true := by decide +kernel
example : PosOn p ⟨a0, h0, a1, h1, a2, h2, D⟩ := cover_sound h
```

## Cost

For degree `4` in each variable, one `checkBox` call costs about 0.2 s of kernel time and 25–30 MB
of kernel memory.  Memory is released only between declarations, so a big cover should be split into
theorems of at most a few dozen `checkBox` calls (`coverSlice`).  Lean may kernel-check several
theorems of a file in parallel (one per thread); `set_option Elab.async false` makes it
sequential.  The test polynomial below needs 222 leaves (443 `checkBox` calls) on `rootBox`; with
11 slices of `frontier 7 0 rootBox` (at most 64 calls each, 500 calls in total) the whole box
is certified in about 110 s of kernel time with a peak of 3.7 GB (sequential).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LowDensity.BernZ

/-! ## The computable checker -/

/-- Linear operations on a "vector" type `V` used by the generic Horner schemes below:
`lin a x b y` stands for `a • x + b • y`. -/
structure Ops (V : Type) where
  add : V → V → V
  smul : ℤ → V → V
  lin : ℤ → V → ℤ → V → V

namespace Ops

variable {V : Type} (o : Ops V)

/-- Pointwise sum of two lists of vectors (the shorter one is padded with zeros). -/
def addL : List V → List V → List V
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => o.add a b :: addL p q

/-- Pointwise `a • l₁ + b • l₂` (the shorter list is padded with zeros). -/
def linL (a b : ℤ) : List V → List V → List V
  | [], q => q.map (o.smul b)
  | x :: p, [] => (x :: p).map (o.smul a)
  | x :: p, y :: q => o.lin a x b y :: linL a b p q

/-- Coefficients `1, …, m+1` of the binary form `(a u + b w) · (prev :: f)`
(`m = f.length`; coefficient `i` is the one of `u^i w^(m+1-i)`). -/
def mulAux (a b : ℤ) : V → List V → List V
  | prev, [] => [o.smul a prev]
  | prev, y :: ys => o.lin a prev b y :: mulAux a b y ys

/-- `shiftL A H l (dpow D n)` (with `l.length = n + 1`): the coefficients of the binary form
`P(A w + H u, D w)` (in `u^i w^(n-i)`), where `P(U, V) = Σ_k l_k U^k V^(n-k)`.  Head-first
Horner scheme. -/
def shiftL (A H : ℤ) : List V → List ℤ → List V
  | [], _ => []
  | _ :: _, [] => []
  | x :: l, w :: ws =>
    match shiftL A H l ws with
    | [] => [o.smul w x]
    | y :: ys => o.lin w x A y :: o.mulAux H A y ys

/-- Auxiliary for `bernStep`. -/
def bernAux (x : V) : V → List V → List V
  | prev, [] => [o.add prev x]
  | prev, y :: ys => o.add prev y :: bernAux x y ys

/-- One step of the tail-first Horner scheme for `w ↦ u + v`: from the form `F` of degree
`m - 1` (`m = acc.length`) to `(u + v) F + x u^m`. -/
def bernStep (acc : List V) (x : V) : List V :=
  match acc with
  | [] => [x]
  | y :: ys => y :: o.bernAux x y ys

/-- Bernstein step: the coefficients of `Q(u, v) = P(u, u + v)`, where
`P(u, w) = Σ_k l_k u^k w^(n-k)`; only additions. -/
def bernL (l : List V) : List V := l.foldl o.bernStep []

/-- The transformation along one axis, for the interval `[A/D, (A+H)/D]`
(`dp = dpow D n`, `n + 1` the length of the lists along that axis). -/
def axisT (A H : ℤ) (dp : List ℤ) (l : List V) : List V := o.bernL (o.shiftL A H l dp)

/-- Lists of vectors are vectors (pointwise operations, padding with zeros). -/
def lift : Ops (List V) := ⟨o.addL, fun k l => l.map (o.smul k), fun a x b y => o.linL a b x y⟩

end Ops

/-- Integer scalars. -/
def intOps : Ops ℤ := ⟨Int.add, Int.mul, fun a x b y => Int.add (Int.mul a x) (Int.mul b y)⟩

/-- Rows (lists of integers) as vectors. -/
abbrev rowOps : Ops (List ℤ) := intOps.lift

/-- Planes (lists of rows) as vectors. -/
abbrev planeOps : Ops (List (List ℤ)) := rowOps.lift

/-- `ipow D n = D ^ n`. -/
def ipow (D : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => Int.mul D (ipow D n)

/-- `dpow D n = [D^n, D^(n-1), …, D, 1]`. -/
def dpow (D : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => ipow D (n + 1) :: dpow D n

/-- The box `[a0/D, (a0+h0)/D] × [a1/D, (a1+h1)/D] × [a2/D, (a2+h2)/D]`. -/
structure Box3 where
  a0 : ℤ
  h0 : ℤ
  a1 : ℤ
  h1 : ℤ
  a2 : ℤ
  h2 : ℤ
  D : ℤ
deriving Repr, DecidableEq

/-- Dense coefficient arrays: `p[i][j][k]` is the coefficient of `x^i y^j z^k`. -/
abbrev Arr3 := List (List (List ℤ))

/-- `p` has shape `(n0+1) × (n1+1) × (n2+1)`. -/
def isRect (n0 n1 n2 : ℕ) (p : Arr3) : Bool :=
  p.length == n0 + 1 && p.all fun P => P.length == n1 + 1 && P.all fun r => r.length == n2 + 1

/-- All entries are positive. -/
def allPos (p : Arr3) : Bool := p.all fun P => P.all fun r => r.all fun c => decide (0 < c)

/-- The scaled Bernstein coefficients of `p` (of degrees `n0, n1, n2`) on the box `b`. -/
def bern3 (n0 n1 n2 : ℕ) (b : Box3) (p : Arr3) : Arr3 :=
  planeOps.axisT b.a0 b.h0 (dpow b.D n0)
    (p.map fun P => rowOps.axisT b.a1 b.h1 (dpow b.D n1)
      (P.map (intOps.axisT b.a2 b.h2 (dpow b.D n2))))

/-- The positivity check on one box, for an array of shape `(n0+1) × (n1+1) × (n2+1)`. -/
def checkBoxN (n0 n1 n2 : ℕ) (p : Arr3) (b : Box3) : Bool :=
  decide (0 < b.D) && decide (0 < b.h0) && decide (0 < b.h1) && decide (0 < b.h2) &&
    isRect n0 n1 n2 p && (let B := bern3 n0 n1 n2 b p; allPos B && isRect n0 n1 n2 B)

/-- Maximal length of the lists in `l`. -/
def maxLen {α : Type} (l : List (List α)) : ℕ := l.foldr (fun r m => max r.length m) 0

/-- `l` padded with `z` to length at least `n`. -/
def padTo {α : Type} (z : α) (n : ℕ) (l : List α) : List α := l ++ List.replicate (n - l.length) z

/-- Maximal row length in `p`. -/
def maxRow (p : Arr3) : ℕ := (p.map maxLen).foldr max 0

/-- `p` padded with zeros to a rectangular array of shape `p.length × maxLen p × maxRow p`
(same polynomial, see `eval3_rect`). -/
def rect (p : Arr3) : Arr3 :=
  p.map fun P => padTo (List.replicate (maxRow p) 0) (maxLen p) (P.map (padTo 0 (maxRow p)))

/-- The positivity check on one box (any array: it is first padded to a rectangular one). -/
def checkBox (p : Arr3) (b : Box3) : Bool :=
  checkBoxN (p.length - 1) (maxLen p - 1) (maxRow p - 1) (rect p) b

/-- Bisection along axis `ax % 3` (the denominator `D` is doubled). -/
def splitBox (b : Box3) (ax : ℕ) : Box3 × Box3 :=
  match ax % 3 with
  | 0 => (⟨2 * b.a0, b.h0, 2 * b.a1, 2 * b.h1, 2 * b.a2, 2 * b.h2, 2 * b.D⟩,
          ⟨2 * b.a0 + b.h0, b.h0, 2 * b.a1, 2 * b.h1, 2 * b.a2, 2 * b.h2, 2 * b.D⟩)
  | 1 => (⟨2 * b.a0, 2 * b.h0, 2 * b.a1, b.h1, 2 * b.a2, 2 * b.h2, 2 * b.D⟩,
          ⟨2 * b.a0, 2 * b.h0, 2 * b.a1 + b.h1, b.h1, 2 * b.a2, 2 * b.h2, 2 * b.D⟩)
  | _ => (⟨2 * b.a0, 2 * b.h0, 2 * b.a1, 2 * b.h1, 2 * b.a2, b.h2, 2 * b.D⟩,
          ⟨2 * b.a0, 2 * b.h0, 2 * b.a1, 2 * b.h1, 2 * b.a2 + b.h2, b.h2, 2 * b.D⟩)

/-- Adaptive cover with fuel `n`, splitting along `ax`, `ax + 1`, … (mod 3). -/
def cover (p : Arr3) : ℕ → ℕ → Box3 → Bool
  | 0, _, b => checkBox p b
  | n + 1, ax, b =>
    checkBox p b || (cover p n (ax + 1) (splitBox b ax).1 && cover p n (ax + 1) (splitBox b ax).2)

/-- For planning (`#eval`): `(number of leaves, number of checkBox calls)` of `cover p n ax b`
(the leaves count includes the failing ones at fuel `0`). -/
def leaves (p : Arr3) : ℕ → ℕ → Box3 → ℕ × ℕ
  | 0, _, _ => (1, 1)
  | n + 1, ax, b =>
    if checkBox p b then (1, 1) else
      let l := leaves p n (ax + 1) (splitBox b ax).1
      let r := leaves p n (ax + 1) (splitBox b ax).2
      (l.1 + r.1, l.2 + r.2 + 1)

/-- The `2^d` sub-boxes at depth `d` of the bisection of `b` starting with axis `ax`, each with
the axis along which it is split next. -/
def frontier : ℕ → ℕ → Box3 → List (ℕ × Box3)
  | 0, ax, b => [(ax, b)]
  | d + 1, ax, b => frontier d (ax + 1) (splitBox b ax).1 ++ frontier d (ax + 1) (splitBox b ax).2

/-- `cover p n` run from the frontier nodes number `i, …, j-1` of `frontier d ax b`. -/
def coverSlice (p : Arr3) (n d ax : ℕ) (b : Box3) (i j : ℕ) : Bool :=
  (((frontier d ax b).drop i).take (j - i)).all fun q => cover p n q.1 q.2

/-! ### Two variables -/

/-- The box `[a0/D, (a0+h0)/D] × [a1/D, (a1+h1)/D]`. -/
structure Box2 where
  a0 : ℤ
  h0 : ℤ
  a1 : ℤ
  h1 : ℤ
  D : ℤ
deriving Repr, DecidableEq

/-- The 3D box with `z ∈ [0, 1/D]`. -/
def Box2.to3 (b : Box2) : Box3 := ⟨b.a0, b.h0, b.a1, b.h1, 0, 1, b.D⟩

/-- A bivariate array `q[i][j]` (coefficient of `x^i y^j`) as a trivariate one of degree `0`
in `z`. -/
def lift2 (q : List (List ℤ)) : Arr3 := q.map fun r => r.map fun c => [c]

/-- The positivity check on one box, two variables. -/
def checkBox2 (q : List (List ℤ)) (b : Box2) : Bool := checkBox (lift2 q) b.to3

/-- Bisection along axis `ax % 2`. -/
def splitBox2 (b : Box2) (ax : ℕ) : Box2 × Box2 :=
  match ax % 2 with
  | 0 => (⟨2 * b.a0, b.h0, 2 * b.a1, 2 * b.h1, 2 * b.D⟩,
          ⟨2 * b.a0 + b.h0, b.h0, 2 * b.a1, 2 * b.h1, 2 * b.D⟩)
  | _ => (⟨2 * b.a0, 2 * b.h0, 2 * b.a1, b.h1, 2 * b.D⟩,
          ⟨2 * b.a0, 2 * b.h0, 2 * b.a1 + b.h1, b.h1, 2 * b.D⟩)

/-- Adaptive cover with fuel `n`, two variables, splitting along `ax`, `ax + 1`, … (mod 2). -/
def cover2 (q : List (List ℤ)) : ℕ → ℕ → Box2 → Bool
  | 0, _, b => checkBox2 q b
  | n + 1, ax, b =>
    checkBox2 q b ||
      (cover2 q n (ax + 1) (splitBox2 b ax).1 && cover2 q n (ax + 1) (splitBox2 b ax).2)

/-! ## Semantics -/

/-- Horner evaluation `Σ_k l_k x^k`. -/
noncomputable def peval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x * peval l x

@[simp] theorem peval_nil (x : ℝ) : peval [] x = 0 := rfl

@[simp] theorem peval_cons (a : ℝ) (l : List ℝ) (x : ℝ) : peval (a :: l) x = a + x * peval l x :=
  rfl

/-- The value `Σ_{i,j,k} p[i][j][k] x^i y^j z^k` of a trivariate array. -/
noncomputable def eval3 (p : Arr3) (x y z : ℝ) : ℝ :=
  peval (p.map fun P => peval (P.map fun r => peval (r.map fun c : ℤ => (c : ℝ)) z) y) x

/-- The value `Σ_{i,j} q[i][j] x^i y^j` of a bivariate array. -/
noncomputable def eval2 (q : List (List ℤ)) (x y : ℝ) : ℝ :=
  peval (q.map fun r => peval (r.map fun c : ℤ => (c : ℝ)) y) x

/-- Membership in a box (real coordinates). -/
def Box3.Mem (b : Box3) (x y z : ℝ) : Prop :=
  (b.a0 : ℝ) / b.D ≤ x ∧ x ≤ ((b.a0 : ℝ) + b.h0) / b.D ∧
  (b.a1 : ℝ) / b.D ≤ y ∧ y ≤ ((b.a1 : ℝ) + b.h1) / b.D ∧
  (b.a2 : ℝ) / b.D ≤ z ∧ z ≤ ((b.a2 : ℝ) + b.h2) / b.D

/-- Membership in a 2D box (real coordinates). -/
def Box2.Mem (b : Box2) (x y : ℝ) : Prop :=
  (b.a0 : ℝ) / b.D ≤ x ∧ x ≤ ((b.a0 : ℝ) + b.h0) / b.D ∧
  (b.a1 : ℝ) / b.D ≤ y ∧ y ≤ ((b.a1 : ℝ) + b.h1) / b.D

/-- `p` is positive on the box `b`. -/
def PosOn (p : Arr3) (b : Box3) : Prop := ∀ x y z : ℝ, b.Mem x y z → 0 < eval3 p x y z

/-- `q` is positive on the box `b`. -/
def PosOn2 (q : List (List ℤ)) (b : Box2) : Prop := ∀ x y : ℝ, b.Mem x y → 0 < eval2 q x y

/-- Homogeneous evaluation with an explicit degree: `hevN n l u v = Σ_k l_k u^k v^(n-k)`. -/
noncomputable def hevN : ℕ → List ℝ → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | n, x :: xs, u, v => x * v ^ n + u * hevN (n - 1) xs u v

@[simp] theorem hevN_nil (n : ℕ) (u v : ℝ) : hevN n [] u v = 0 := rfl

@[simp] theorem hevN_cons (n : ℕ) (x : ℝ) (xs : List ℝ) (u v : ℝ) :
    hevN n (x :: xs) u v = x * v ^ n + u * hevN (n - 1) xs u v := rfl

/-! ## Facts about `hevN` -/

theorem hevN_map_mul {α : Type} (f : α → ℝ) (c u v : ℝ) :
    ∀ (l : List α) (n : ℕ), hevN n (l.map fun a => c * f a) u v = c * hevN n (l.map f) u v
  | [], n => by simp
  | a :: l, n => by
    simp only [List.map_cons, hevN_cons, hevN_map_mul f c u v l]
    ring

theorem hevN_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    ∀ (l : List ℝ) (n : ℕ), l.length = n + 1 → (∀ x ∈ l, 0 < x) → 0 < hevN n l u v
  | [], n, h, _ => by simp at h
  | [x], n, h, hp => by
    have hn : n = 0 := by simp at h; omega
    subst hn
    simpa using hp x (by simp)
  | x :: y :: l, n, h, hp => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    have ih := hevN_pos hu hv huv (y :: l) m (by simp at h ⊢; omega)
      (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    have hx : 0 < x := hp x (by simp)
    rw [hevN_cons, Nat.add_sub_cancel]
    rcases hu.lt_or_eq with hu' | hu'
    · have h1 : 0 < u * hevN m (y :: l) u v := mul_pos hu' ih
      have h2 : 0 ≤ x * v ^ (m + 1) := by positivity
      linarith
    · have hv' : 0 < v := by rw [← hu'] at huv; linarith
      have h1 : 0 < x * v ^ (m + 1) := by positivity
      rw [← hu', zero_mul, add_zero]
      exact h1

/-- Dehomogenisation: `Σ_k l_k (c x)^k c^(n-k) = c^n Σ_k l_k x^k`. -/
theorem hevN_dehom (c x : ℝ) :
    ∀ (l : List ℝ) (n : ℕ), l.length ≤ n + 1 → hevN n l (c * x) c = c ^ n * peval l x
  | [], n, _ => by simp
  | a :: l, 0, h => by
    obtain rfl : l = [] := by simpa using h
    simp
  | a :: l, n + 1, h => by
    rw [hevN_cons, Nat.add_sub_cancel, hevN_dehom c x l n (by simp at h; omega), peval_cons]
    ring

theorem hevN_snoc (U W x : ℝ) :
    ∀ l : List ℝ, hevN l.length (l ++ [x]) U W = W * hevN (l.length - 1) l U W + x * U ^ l.length
  | [] => by simp
  | y :: l => by
    simp only [List.cons_append, List.length_cons, hevN_cons, Nat.add_sub_cancel, hevN_snoc U W x l]
    ring

/-! ## The generic Horner schemes compute what they should -/

/-- `E` is a linear map from `V` (with the operations of `o`) to `ℝ`. -/
structure IsLin {V : Type} (o : Ops V) (E : V → ℝ) : Prop where
  add : ∀ x y, E (o.add x y) = E x + E y
  smul : ∀ k x, E (o.smul k x) = k * E x
  lin : ∀ a x b y, E (o.lin a x b y) = a * E x + b * E y

theorem isLin_int : IsLin intOps (fun c : ℤ => (c : ℝ)) where
  add x y := by show ((x + y : ℤ) : ℝ) = x + y; push_cast; ring
  smul k x := by show ((k * x : ℤ) : ℝ) = k * x; push_cast; ring
  lin a x b y := by show ((a * x + b * y : ℤ) : ℝ) = a * x + b * y; push_cast; ring

section Generic

variable {V : Type} {o : Ops V} {E : V → ℝ}

theorem hevN_map_smul (hE : IsLin o E) (k : ℤ) (u v : ℝ) :
    ∀ (l : List V) (n : ℕ), hevN n ((l.map (o.smul k)).map E) u v = k * hevN n (l.map E) u v
  | [], n => by simp
  | x :: l, n => by
    simp only [List.map_cons, hevN_cons, hE.smul, hevN_map_smul hE k u v l]
    ring

theorem hevN_addL (hE : IsLin o E) (u v : ℝ) :
    ∀ (l₁ l₂ : List V) (n : ℕ),
      hevN n ((o.addL l₁ l₂).map E) u v = hevN n (l₁.map E) u v + hevN n (l₂.map E) u v
  | [], q, n => by simp [Ops.addL]
  | a :: p, [], n => by simp [Ops.addL]
  | a :: p, b :: q, n => by
    simp only [Ops.addL, List.map_cons, hevN_cons, hE.add, hevN_addL hE u v p q]
    ring

theorem hevN_linL (hE : IsLin o E) (a b : ℤ) (u v : ℝ) :
    ∀ (l₁ l₂ : List V) (n : ℕ),
      hevN n ((o.linL a b l₁ l₂).map E) u v = a * hevN n (l₁.map E) u v + b * hevN n (l₂.map E) u v
  | [], q, n => by simp only [Ops.linL, hevN_map_smul hE]; simp
  | x :: p, [], n => by simp only [Ops.linL, hevN_map_smul hE]; simp
  | x :: p, y :: q, n => by
    simp only [Ops.linL, List.map_cons, hevN_cons, hE.lin, hevN_linL hE a b u v p q]
    ring

/-- Lists of vectors, evaluated homogeneously in degree `n`, form a linear space. -/
theorem IsLin.lift (hE : IsLin o E) (n : ℕ) (u v : ℝ) :
    IsLin o.lift (fun l => hevN n (l.map E) u v) where
  add l₁ l₂ := hevN_addL hE u v l₁ l₂ n
  smul k l := hevN_map_smul hE k u v l n
  lin a l₁ b l₂ := hevN_linL hE a b u v l₁ l₂ n

theorem length_mulAux (a b : ℤ) :
    ∀ (prev : V) (f : List V), (o.mulAux a b prev f).length = f.length + 1
  | _, [] => rfl
  | _, y :: ys => by simp [Ops.mulAux, length_mulAux a b y ys]

theorem hevN_mulAux (hE : IsLin o E) (a b : ℤ) (u w : ℝ) :
    ∀ (prev : V) (f : List V) (m : ℕ), f.length ≤ m →
      hevN m ((o.mulAux a b prev f).map E) u w =
        a * E prev * w ^ m + (a * u + b * w) * hevN (m - 1) (f.map E) u w
  | prev, [], m, _ => by simp [Ops.mulAux, hE.smul]
  | prev, y :: ys, m, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at h; omega⟩
    have ih := hevN_mulAux hE a b u w y ys m (by simp at h; omega)
    simp only [Ops.mulAux, List.map_cons, hevN_cons, hE.lin, Nat.add_sub_cancel, ih]
    ring

theorem length_dpow (D : ℤ) : ∀ n, (dpow D n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [dpow, length_dpow D n]

theorem ipow_eq (D : ℤ) : ∀ n, ipow D n = D ^ n
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by
    show D * ipow D n = D ^ (n + 1)
    rw [ipow_eq D n]
    ring

theorem length_shiftL (A H : ℤ) :
    ∀ (l : List V) (ws : List ℤ), l.length ≤ ws.length → (o.shiftL A H l ws).length = l.length
  | [], ws, _ => by simp [Ops.shiftL]
  | x :: l, [], h => by simp at h
  | x :: l, w :: ws, h => by
    have ih := length_shiftL A H l ws (by simp at h; omega)
    rcases hs : o.shiftL A H l ws with _ | ⟨y, ys⟩
    · rw [hs] at ih
      simp [Ops.shiftL, hs, ← ih]
    · rw [hs] at ih
      simp [Ops.shiftL, hs, length_mulAux, ← ih]

theorem hevN_shiftL (hE : IsLin o E) (A H D : ℤ) (u W : ℝ) :
    ∀ (l : List V) (n : ℕ), l.length = n + 1 →
      hevN n ((o.shiftL A H l (dpow D n)).map E) u W = hevN n (l.map E) (A * W + H * u) (D * W)
  | [], n, h => by simp at h
  | [x], n, h => by
    have hn : n = 0 := by simp at h; omega
    subst hn
    simp [Ops.shiftL, dpow, hE.smul]
  | x :: x' :: l, n, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    have hl : (x' :: l).length = n + 1 := by simp at h ⊢; omega
    have ih := hevN_shiftL hE A H D u W (x' :: l) n hl
    have hlen := length_shiftL (o := o) A H (x' :: l) (dpow D n) (by rw [length_dpow, hl])
    rcases hs : o.shiftL A H (x' :: l) (dpow D n) with _ | ⟨y, ys⟩
    · rw [hs] at hlen; simp at hlen
    rw [hs] at ih hlen
    have hys : ys.length ≤ n := by simp at hlen hl; omega
    have lhs : hevN (n + 1) ((o.shiftL A H (x :: x' :: l) (dpow D (n + 1))).map E) u W =
        (ipow D (n + 1) * E x + A * E y) * W ^ (n + 1) +
          u * (H * E y * W ^ n + (H * u + A * W) * hevN (n - 1) (ys.map E) u W) := by
      simp only [dpow, Ops.shiftL, hs, List.map_cons, hevN_cons, Nat.add_sub_cancel, hE.lin]
      rw [hevN_mulAux hE H A u W y ys n hys]
    have rhs : hevN (n + 1) ((x :: x' :: l).map E) (A * W + H * u) (D * W) =
        E x * (D * W) ^ (n + 1) +
          (A * W + H * u) * (E y * W ^ n + u * hevN (n - 1) (ys.map E) u W) := by
      rw [List.map_cons, hevN_cons, Nat.add_sub_cancel, ← ih, List.map_cons, hevN_cons]
    rw [lhs, rhs, ipow_eq]
    push_cast
    ring

theorem length_bernAux (x : V) :
    ∀ (prev : V) (f : List V), (o.bernAux x prev f).length = f.length + 1
  | _, [] => rfl
  | _, y :: ys => by simp [Ops.bernAux, length_bernAux x y ys]

theorem length_bernStep (acc : List V) (x : V) : (o.bernStep acc x).length = acc.length + 1 := by
  cases acc <;> simp [Ops.bernStep, length_bernAux]

theorem length_foldl_bernStep :
    ∀ (l acc : List V), (l.foldl o.bernStep acc).length = acc.length + l.length
  | [], acc => by simp
  | x :: l, acc => by
    simp only [List.foldl_cons, length_foldl_bernStep l, length_bernStep, List.length_cons]
    omega

theorem length_bernL (l : List V) : (o.bernL l).length = l.length := by
  simp [Ops.bernL, length_foldl_bernStep]

theorem hevN_bernAux (hE : IsLin o E) (x : V) (u v : ℝ) :
    ∀ (prev : V) (f : List V),
      hevN f.length ((o.bernAux x prev f).map E) u v =
        E prev * v ^ f.length + (u + v) * hevN (f.length - 1) (f.map E) u v + E x * u ^ f.length
  | prev, [] => by simp [Ops.bernAux, hE.add]
  | prev, y :: ys => by
    simp only [Ops.bernAux, List.map_cons, hevN_cons, List.length_cons, Nat.add_sub_cancel, hE.add,
      hevN_bernAux hE x u v y ys]
    ring

theorem hevN_bernStep (hE : IsLin o E) (u v : ℝ) (acc : List V) (x : V) :
    hevN acc.length ((o.bernStep acc x).map E) u v =
      (u + v) * hevN (acc.length - 1) (acc.map E) u v + E x * u ^ acc.length := by
  cases acc with
  | nil => simp [Ops.bernStep]
  | cons y ys =>
    simp only [Ops.bernStep, List.map_cons, hevN_cons, List.length_cons, Nat.add_sub_cancel,
      hevN_bernAux hE x u v y ys]
    ring

theorem hevN_foldl_bern (hE : IsLin o E) (u v : ℝ) :
    ∀ (l acc : List V) (pre : List ℝ), acc.length = pre.length →
      hevN (pre.length - 1) (acc.map E) u v = hevN (pre.length - 1) pre u (u + v) →
      hevN (pre.length + l.length - 1) ((l.foldl o.bernStep acc).map E) u v =
        hevN (pre.length + l.length - 1) (pre ++ l.map E) u (u + v)
  | [], acc, pre, _, h => by simpa using h
  | x :: l, acc, pre, hlen, h => by
    have key := hevN_foldl_bern hE u v l (o.bernStep acc x) (pre ++ [E x])
      (by simp [length_bernStep, hlen])
      (by
        rw [show (pre ++ [E x]).length - 1 = pre.length by simp, ← hlen,
          hevN_bernStep hE u v acc x, hlen, h, hevN_snoc])
    have e1 : (pre ++ [E x]).length + l.length - 1 = pre.length + (x :: l).length - 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have e2 : (pre ++ [E x]) ++ l.map E = pre ++ (x :: l).map E := by simp
    rw [e1, e2] at key
    simpa only [List.foldl_cons] using key

theorem hevN_bernL (hE : IsLin o E) (u v : ℝ) (l : List V) :
    hevN (l.length - 1) ((o.bernL l).map E) u v = hevN (l.length - 1) (l.map E) u (u + v) := by
  have := hevN_foldl_bern hE u v l [] [] rfl rfl
  simpa [Ops.bernL] using this

/-- The one-axis transformation, evaluated homogeneously:
`Q(u, v) = P(A (u+v) + H u, D (u+v))`. -/
theorem hevN_axisT (hE : IsLin o E) (A H D : ℤ) (n : ℕ) (l : List V) (u v : ℝ)
    (hl : l.length = n + 1) :
    hevN n ((o.axisT A H (dpow D n) l).map E) u v =
      hevN n (l.map E) (A * (u + v) + H * u) (D * (u + v)) := by
  have hs : (o.shiftL A H l (dpow D n)).length = n + 1 := by
    rw [length_shiftL _ _ _ _ (by rw [length_dpow, hl]), hl]
  have := hevN_bernL hE u v (o.shiftL A H l (dpow D n))
  rw [hs, Nat.add_sub_cancel] at this
  rw [Ops.axisT, this, hevN_shiftL hE A H D u (u + v) l n hl]

end Generic

/-! ## The tensor argument -/

theorem isRect_iff {n0 n1 n2 : ℕ} {p : Arr3} :
    isRect n0 n1 n2 p = true ↔
      p.length = n0 + 1 ∧ ∀ P ∈ p, P.length = n1 + 1 ∧ ∀ r ∈ P, r.length = n2 + 1 := by
  simp [isRect, List.all_eq_true]

theorem allPos_iff {p : Arr3} : allPos p = true ↔ ∀ P ∈ p, ∀ r ∈ P, ∀ c ∈ r, 0 < c := by
  simp [allPos, List.all_eq_true]

/-- Nested homogeneous evaluation of an array of shape `(n0+1) × (n1+1) × (n2+1)`. -/
noncomputable def ev3 (n0 n1 n2 : ℕ) (u0 v0 u1 v1 u2 v2 : ℝ) (p : Arr3) : ℝ :=
  hevN n0 (p.map fun P =>
    hevN n1 (P.map fun r => hevN n2 (r.map fun c : ℤ => (c : ℝ)) u2 v2) u1 v1) u0 v0

/-- The tensor-product identity: the Bernstein array, evaluated at `(u_i, v_i)`, is `p`
evaluated (homogeneously) at the transformed points. -/
theorem ev3_bern3 {n0 n1 n2 : ℕ} {p : Arr3} (b : Box3) (hp : isRect n0 n1 n2 p = true)
    (u0 v0 u1 v1 u2 v2 : ℝ) :
    ev3 n0 n1 n2 u0 v0 u1 v1 u2 v2 (bern3 n0 n1 n2 b p) =
      ev3 n0 n1 n2 (b.a0 * (u0 + v0) + b.h0 * u0) (b.D * (u0 + v0))
        (b.a1 * (u1 + v1) + b.h1 * u1) (b.D * (u1 + v1))
        (b.a2 * (u2 + v2) + b.h2 * u2) (b.D * (u2 + v2)) p := by
  rw [isRect_iff] at hp
  obtain ⟨h0, hP⟩ := hp
  have hint : IsLin intOps (fun c : ℤ => (c : ℝ)) := isLin_int
  have hrow := hint.lift n2 u2 v2
  have hplane := hrow.lift n1 u1 v1
  unfold ev3 bern3
  rw [hevN_axisT hplane _ _ _ n0 _ _ _ (by simp [h0])]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro P hPp
  obtain ⟨h1, h2⟩ := hP P hPp
  simp only [Function.comp]
  rw [hevN_axisT hrow _ _ _ n1 _ _ _ (by simp [h1])]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp]
  rw [hevN_axisT hint _ _ _ n2 r _ _ (h2 r hr)]

theorem ev3_dehom {n0 n1 n2 : ℕ} {p : Arr3} (hp : isRect n0 n1 n2 p = true) (D x y z : ℝ) :
    ev3 n0 n1 n2 (D * x) D (D * y) D (D * z) D p =
      D ^ n0 * (D ^ n1 * (D ^ n2 * eval3 p x y z)) := by
  rw [isRect_iff] at hp
  obtain ⟨h0, hP⟩ := hp
  unfold ev3 eval3
  have step : ∀ P ∈ p,
      hevN n1 (P.map fun r => hevN n2 (r.map fun c : ℤ => (c : ℝ)) (D * z) D) (D * y) D =
        D ^ n1 * (D ^ n2 * peval (P.map fun r => peval (r.map fun c : ℤ => (c : ℝ)) z) y) := by
    intro P hP'
    obtain ⟨h1, h2⟩ := hP P hP'
    rw [List.map_congr_left (fun r hr => hevN_dehom D z (r.map fun c : ℤ => (c : ℝ)) n2
      (by simp [h2 r hr]))]
    rw [hevN_map_mul (fun r : List ℤ => peval (r.map fun c : ℤ => (c : ℝ)) z),
      hevN_dehom D y _ n1 (by simp [h1])]
    ring
  rw [List.map_congr_left step]
  rw [hevN_map_mul (fun P : List (List ℤ) =>
      D ^ n2 * peval (P.map fun r => peval (r.map fun c : ℤ => (c : ℝ)) z) y),
    hevN_map_mul (fun P : List (List ℤ) =>
      peval (P.map fun r => peval (r.map fun c : ℤ => (c : ℝ)) z) y),
    hevN_dehom D x _ n0 (by simp [h0])]
  ring

/-- Positive Bernstein coefficients give a positive value on `[0, 1]³`. -/
theorem ev3_pos {n0 n1 n2 : ℕ} {B : Arr3} (hB : isRect n0 n1 n2 B = true) (hpos : allPos B = true)
    {t0 t1 t2 : ℝ} (h0 : 0 ≤ t0) (h0' : t0 ≤ 1) (h1 : 0 ≤ t1) (h1' : t1 ≤ 1)
    (h2 : 0 ≤ t2) (h2' : t2 ≤ 1) :
    0 < ev3 n0 n1 n2 t0 (1 - t0) t1 (1 - t1) t2 (1 - t2) B := by
  rw [isRect_iff] at hB
  rw [allPos_iff] at hpos
  obtain ⟨hl0, hB'⟩ := hB
  unfold ev3
  apply hevN_pos h0 (by linarith) (by linarith) _ _ (by simp [hl0])
  intro e he
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 he
  obtain ⟨hl1, hl2⟩ := hB' P hP
  apply hevN_pos h1 (by linarith) (by linarith) _ _ (by simp [hl1])
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
  apply hevN_pos h2 (by linarith) (by linarith) _ _ (by simp [hl2 r hr])
  intro e he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  exact_mod_cast hpos P hP r hr c hc

/-- A point of `[a/D, (a+h)/D]` is `(a + h t)/D` with `t ∈ [0, 1]`. -/
theorem exists_t {a h D : ℤ} {x : ℝ} (hD : 0 < D) (hh : 0 < h) (h1 : (a : ℝ) / D ≤ x)
    (h2 : x ≤ ((a : ℝ) + h) / D) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (a : ℝ) + h * t = D * x := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rw [div_le_iff₀ hD'] at h1
  rw [le_div_iff₀ hD'] at h2
  refine ⟨((D : ℝ) * x - a) / h, div_nonneg (by linarith) hh'.le, ?_, ?_⟩
  · rw [div_le_one hh']
    linarith
  · field_simp
    ring

theorem Box3.mem_iff {b : Box3} (hD : 0 < b.D) {x y z : ℝ} :
    b.Mem x y z ↔
      (b.a0 : ℝ) ≤ b.D * x ∧ b.D * x ≤ b.a0 + b.h0 ∧ (b.a1 : ℝ) ≤ b.D * y ∧
        b.D * y ≤ b.a1 + b.h1 ∧ (b.a2 : ℝ) ≤ b.D * z ∧ b.D * z ≤ b.a2 + b.h2 := by
  have hD' : (0 : ℝ) < b.D := by exact_mod_cast hD
  simp only [Box3.Mem, div_le_iff₀ hD', le_div_iff₀ hD', mul_comm _ (b.D : ℝ)]

/-! ## Soundness -/

theorem checkBoxN_sound {n0 n1 n2 : ℕ} {p : Arr3} {b : Box3}
    (h : checkBoxN n0 n1 n2 p b = true) : PosOn p b := by
  intro x y z hm
  simp only [checkBoxN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hD, hh0⟩, hh1⟩, hh2⟩, hp⟩, hpos, hB⟩ := h
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := hm
  obtain ⟨t0, ht0, ht0', hxt⟩ := exists_t hD hh0 hx1 hx2
  obtain ⟨t1, ht1, ht1', hyt⟩ := exists_t hD hh1 hy1 hy2
  obtain ⟨t2, ht2, ht2', hzt⟩ := exists_t hD hh2 hz1 hz2
  have hposB := ev3_pos hB hpos ht0 ht0' ht1 ht1' ht2 ht2'
  rw [ev3_bern3 b hp] at hposB
  have e0 : (b.a0 : ℝ) * (t0 + (1 - t0)) + b.h0 * t0 = b.D * x := by rw [← hxt]; ring
  have e1 : (b.a1 : ℝ) * (t1 + (1 - t1)) + b.h1 * t1 = b.D * y := by rw [← hyt]; ring
  have e2 : (b.a2 : ℝ) * (t2 + (1 - t2)) + b.h2 * t2 = b.D * z := by rw [← hzt]; ring
  have f0 : (b.D : ℝ) * (t0 + (1 - t0)) = b.D := by ring
  have f1 : (b.D : ℝ) * (t1 + (1 - t1)) = b.D := by ring
  have f2 : (b.D : ℝ) * (t2 + (1 - t2)) = b.D := by ring
  rw [e0, e1, e2, f0, f1, f2, ev3_dehom hp] at hposB
  have hD' : (0 : ℝ) < b.D := by exact_mod_cast hD
  have k0 : (0 : ℝ) < (b.D : ℝ) ^ n0 := by positivity
  have k1 : (0 : ℝ) < (b.D : ℝ) ^ n1 := by positivity
  have k2 : (0 : ℝ) < (b.D : ℝ) ^ n2 := by positivity
  exact pos_of_mul_pos_right (pos_of_mul_pos_right (pos_of_mul_pos_right hposB k0.le) k1.le) k2.le

theorem peval_replicate_zero (k : ℕ) (x : ℝ) : peval (List.replicate k 0) x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem peval_map_append_replicate {α : Type} (f : α → ℝ) (z : α) (hz : f z = 0) (k : ℕ)
    (x : ℝ) :
    ∀ l : List α, peval ((l ++ List.replicate k z).map f) x = peval (l.map f) x
  | [] => by simp [List.map_replicate, hz, peval_replicate_zero]
  | a :: l => by
    simp only [List.cons_append, List.map_cons, peval_cons, peval_map_append_replicate f z hz k x l]

/-- Padding does not change the polynomial. -/
theorem eval3_rect (p : Arr3) (x y z : ℝ) : eval3 (rect p) x y z = eval3 p x y z := by
  have hrow : ∀ r : List ℤ, peval ((padTo 0 (maxRow p) r).map fun c : ℤ => (c : ℝ)) z =
      peval (r.map fun c : ℤ => (c : ℝ)) z :=
    fun r => peval_map_append_replicate (fun c : ℤ => (c : ℝ)) 0 (by simp) _ z r
  have hzero : (fun r : List ℤ => peval (r.map fun c : ℤ => (c : ℝ)) z)
      (List.replicate (maxRow p) 0) = 0 := by
    simp [List.map_replicate, peval_replicate_zero]
  have hplane : ∀ P : List (List ℤ),
      peval ((padTo (List.replicate (maxRow p) 0) (maxLen p) (P.map (padTo 0 (maxRow p)))).map
          fun r => peval (r.map fun c : ℤ => (c : ℝ)) z) y =
        peval (P.map fun r => peval (r.map fun c : ℤ => (c : ℝ)) z) y := by
    intro P
    rw [padTo, peval_map_append_replicate (fun r : List ℤ => peval (r.map fun c : ℤ => (c : ℝ)) z)
      (List.replicate (maxRow p) 0) hzero, List.map_map]
    congr 1
    exact List.map_congr_left (fun r _ => hrow r)
  simp only [eval3, rect, List.map_map, Function.comp_def]
  congr 1
  exact List.map_congr_left (fun P _ => hplane P)

/-- **Soundness of the one-box check.** -/
theorem checkBox_sound {p : Arr3} {b : Box3} (h : checkBox p b = true) : PosOn p b := by
  intro x y z hm
  rw [← eval3_rect]
  exact checkBoxN_sound h x y z hm

theorem checkBox_D_pos {p : Arr3} {b : Box3} (h : checkBox p b = true) : 0 < b.D := by
  simp only [checkBox, checkBoxN, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1

/-- Doubling numerator and denominator does not change the interval. -/
theorem iv_dbl {a h D : ℤ} {x : ℝ} (h1 : (a : ℝ) / D ≤ x) (h2 : x ≤ ((a : ℝ) + h) / D) :
    ((2 * a : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ) ≤ x ∧
      x ≤ (((2 * a : ℤ) : ℝ) + ((2 * h : ℤ) : ℝ)) / ((2 * D : ℤ) : ℝ) := by
  have e1 : ((2 * a : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ) = (a : ℝ) / D := by
    push_cast; exact mul_div_mul_left _ _ two_ne_zero
  have e2 : (((2 * a : ℤ) : ℝ) + ((2 * h : ℤ) : ℝ)) / ((2 * D : ℤ) : ℝ) = ((a : ℝ) + h) / D := by
    push_cast; rw [← mul_add]; exact mul_div_mul_left _ _ two_ne_zero
  rw [e1, e2]
  exact ⟨h1, h2⟩

/-- Bisection of the interval `[a/D, (a+h)/D]`. -/
theorem iv_split {a h D : ℤ} {x : ℝ} (h1 : (a : ℝ) / D ≤ x) (h2 : x ≤ ((a : ℝ) + h) / D) :
    (((2 * a : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ) ≤ x ∧ x ≤ (((2 * a : ℤ) : ℝ) + h) / ((2 * D : ℤ) : ℝ)) ∨
    (((2 * a + h : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ) ≤ x ∧
      x ≤ (((2 * a + h : ℤ) : ℝ) + h) / ((2 * D : ℤ) : ℝ)) := by
  have e1 : ((2 * a : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ) = (a : ℝ) / D := by
    push_cast; exact mul_div_mul_left _ _ two_ne_zero
  have e2 : (((2 * a + h : ℤ) : ℝ) + h) / ((2 * D : ℤ) : ℝ) = ((a : ℝ) + h) / D := by
    push_cast
    rw [show 2 * (a : ℝ) + h + h = 2 * (a + h) by ring]
    exact mul_div_mul_left _ _ two_ne_zero
  have e3 : (((2 * a : ℤ) : ℝ) + h) / ((2 * D : ℤ) : ℝ) =
      ((2 * a + h : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ) := by
    push_cast; ring
  rw [e1, e2, e3]
  rcases le_total x (((2 * a + h : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ)) with hc | hc
  · exact Or.inl ⟨h1, hc⟩
  · exact Or.inr ⟨hc, h2⟩

theorem Box3.mem_split {b : Box3} {x y z : ℝ} (ax : ℕ) (h : b.Mem x y z) :
    (splitBox b ax).1.Mem x y z ∨ (splitBox b ax).2.Mem x y z := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := h
  have hm : ax % 3 = 0 ∨ ax % 3 = 1 ∨ ax % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> simp only [splitBox, hm, Box3.Mem]
  · obtain ⟨y1, y2⟩ := iv_dbl hy1 hy2
    obtain ⟨z1, z2⟩ := iv_dbl hz1 hz2
    rcases iv_split hx1 hx2 with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · exact Or.inl ⟨x1, x2, y1, y2, z1, z2⟩
    · exact Or.inr ⟨x1, x2, y1, y2, z1, z2⟩
  · obtain ⟨x1, x2⟩ := iv_dbl hx1 hx2
    obtain ⟨z1, z2⟩ := iv_dbl hz1 hz2
    rcases iv_split hy1 hy2 with ⟨y1, y2⟩ | ⟨y1, y2⟩
    · exact Or.inl ⟨x1, x2, y1, y2, z1, z2⟩
    · exact Or.inr ⟨x1, x2, y1, y2, z1, z2⟩
  · obtain ⟨x1, x2⟩ := iv_dbl hx1 hx2
    obtain ⟨y1, y2⟩ := iv_dbl hy1 hy2
    rcases iv_split hz1 hz2 with ⟨z1, z2⟩ | ⟨z1, z2⟩
    · exact Or.inl ⟨x1, x2, y1, y2, z1, z2⟩
    · exact Or.inr ⟨x1, x2, y1, y2, z1, z2⟩

/-- Splitting: positivity on both halves gives positivity on the box. -/
theorem PosOn.split {p : Arr3} {b : Box3} (ax : ℕ) (h1 : PosOn p (splitBox b ax).1)
    (h2 : PosOn p (splitBox b ax).2) : PosOn p b :=
  fun x y z hm => (b.mem_split ax hm).elim (h1 x y z) (h2 x y z)

/-- **Soundness of the adaptive cover.** -/
theorem cover_sound {p : Arr3} : ∀ {n ax : ℕ} {b : Box3}, cover p n ax b = true → PosOn p b
  | 0, _, _, h => checkBox_sound h
  | n + 1, ax, b, h => by
    simp only [cover, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact checkBox_sound h
    · exact PosOn.split ax (cover_sound h1) (cover_sound h2)

theorem posOn_of_frontier {p : Arr3} :
    ∀ {d ax : ℕ} {b : Box3}, (∀ q ∈ frontier d ax b, PosOn p q.2) → PosOn p b
  | 0, ax, b, h => h (ax, b) (by simp [frontier])
  | d + 1, ax, b, h =>
    PosOn.split ax
      (posOn_of_frontier (d := d) (ax := ax + 1) fun q hq => h q (by simp [frontier, hq]))
      (posOn_of_frontier (d := d) (ax := ax + 1) fun q hq => h q (by simp [frontier, hq]))

theorem length_frontier : ∀ (d ax : ℕ) (b : Box3), (frontier d ax b).length = 2 ^ d
  | 0, _, _ => rfl
  | d + 1, ax, b => by simp [frontier, length_frontier d, pow_succ]; ring

/-- The frontier nodes `i, …, j-1` of `frontier d ax b` are certified. -/
def SliceOK (p : Arr3) (d ax : ℕ) (b : Box3) (i j : ℕ) : Prop :=
  ∀ q ∈ ((frontier d ax b).drop i).take (j - i), PosOn p q.2

theorem coverSlice_sound {p : Arr3} {n d ax : ℕ} {b : Box3} {i j : ℕ}
    (h : coverSlice p n d ax b i j = true) : SliceOK p d ax b i j := by
  intro q hq
  simp only [coverSlice, List.all_eq_true] at h
  exact cover_sound (h q hq)

theorem SliceOK.trans {p : Arr3} {d ax : ℕ} {b : Box3} {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (h1 : SliceOK p d ax b i j) (h2 : SliceOK p d ax b j k) : SliceOK p d ax b i k := by
  intro q hq
  have e : ((frontier d ax b).drop i).take (k - i) =
      ((frontier d ax b).drop i).take (j - i) ++ ((frontier d ax b).drop j).take (k - j) := by
    rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop,
      show i + (j - i) = j by omega]
  rw [e, List.mem_append] at hq
  exact hq.elim (h1 q) (h2 q)

/-- All `2^d` frontier nodes certified: positivity on the whole box. -/
theorem SliceOK.posOn {p : Arr3} {d ax : ℕ} {b : Box3} (h : SliceOK p d ax b 0 (2 ^ d)) :
    PosOn p b := by
  apply posOn_of_frontier
  intro q hq
  apply h
  rw [List.drop_zero, Nat.sub_zero, ← length_frontier d ax b, List.take_length]
  exact hq

/-! ### Two variables -/

theorem eval3_lift2 (q : List (List ℤ)) (x y z : ℝ) : eval3 (lift2 q) x y z = eval2 q x y := by
  simp [eval3, eval2, lift2, List.map_map, Function.comp_def]

theorem Box2.mem_to3 {b : Box2} (hD : 0 < b.D) {x y : ℝ} (h : b.Mem x y) : b.to3.Mem x y 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hD' : (0 : ℝ) < b.D := by exact_mod_cast hD
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · simp [Box2.to3]
  · simp only [Box2.to3, Int.cast_zero, Int.cast_one, zero_add]
    positivity

theorem checkBox2_sound {q : List (List ℤ)} {b : Box2} (h : checkBox2 q b = true) : PosOn2 q b := by
  intro x y hm
  have hD : 0 < b.D := checkBox_D_pos (b := b.to3) h
  have := checkBox_sound h x y 0 (Box2.mem_to3 hD hm)
  rwa [eval3_lift2] at this

theorem Box2.mem_split {b : Box2} {x y : ℝ} (ax : ℕ) (h : b.Mem x y) :
    (splitBox2 b ax).1.Mem x y ∨ (splitBox2 b ax).2.Mem x y := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := h
  have hm : ax % 2 = 0 ∨ ax % 2 = 1 := by omega
  rcases hm with hm | hm <;> simp only [splitBox2, hm, Box2.Mem]
  · obtain ⟨y1, y2⟩ := iv_dbl hy1 hy2
    rcases iv_split hx1 hx2 with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · exact Or.inl ⟨x1, x2, y1, y2⟩
    · exact Or.inr ⟨x1, x2, y1, y2⟩
  · obtain ⟨x1, x2⟩ := iv_dbl hx1 hx2
    rcases iv_split hy1 hy2 with ⟨y1, y2⟩ | ⟨y1, y2⟩
    · exact Or.inl ⟨x1, x2, y1, y2⟩
    · exact Or.inr ⟨x1, x2, y1, y2⟩

theorem PosOn2.split {q : List (List ℤ)} {b : Box2} (ax : ℕ) (h1 : PosOn2 q (splitBox2 b ax).1)
    (h2 : PosOn2 q (splitBox2 b ax).2) : PosOn2 q b :=
  fun x y hm => (b.mem_split ax hm).elim (h1 x y) (h2 x y)

/-- **Soundness of the adaptive cover**, two variables. -/
theorem cover2_sound {q : List (List ℤ)} :
    ∀ {n ax : ℕ} {b : Box2}, cover2 q n ax b = true → PosOn2 q b
  | 0, _, _, h => checkBox2_sound h
  | n + 1, ax, b, h => by
    simp only [cover2, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact checkBox2_sound h
    · exact PosOn2.split ax (cover2_sound h1) (cover2_sound h2)

/-! ## Tests -/

section Test

/-- The semantics, on a small example. -/
example (x y z : ℝ) :
    eval3 [[[1, 2], [0, 5]], [[3, 0], [0, 0]]] x y z = 1 + 2 * z + 5 * y * z + 3 * x := by
  simp [eval3]
  ring

/-- Test polynomial (degree 4 in each variable), positive on `rootBox`. -/
def polyData : Arr3 :=
  [[[-1085270099, 424075666, 3030219805, 447132216, -1073741824], [0, 0, 0, 0, 0],
    [0, 0, -2039918261, -4080051270, -2040025635], [0, 0, 0, 0, 0], [0, 0, 0, 0, 9560520307]],
   [[4318023846, 3423759414, 3400702864, 4294967296, 0],
    [0, -5018897665, -6899895208, -1880997543, 0], [0, 0, 4080051270, 4080051270, 0],
    [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
   [[-8413755629, -12062569944, -8402334728, 0, 0], [0, 5018897665, 1880997543, 0, 0],
    [0, 0, -9196700557, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
   [[8214734864, 8214734864, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0]],
   [[6857315142, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]]

/-- `polyData` as an explicit polynomial. -/
theorem polyData_eval (x y z : ℝ) : eval3 polyData x y z =
    -1085270099 + 424075666 * z + 3030219805 * z ^ 2 + 447132216 * z ^ 3 - 1073741824 * z ^ 4
    - 2039918261 * y ^ 2 * z ^ 2 - 4080051270 * y ^ 2 * z ^ 3 - 2040025635 * y ^ 2 * z ^ 4
    + 9560520307 * y ^ 4 * z ^ 4
    + x * (4318023846 + 3423759414 * z + 3400702864 * z ^ 2 + 4294967296 * z ^ 3
      - 5018897665 * y * z - 6899895208 * y * z ^ 2 - 1880997543 * y * z ^ 3
      + 4080051270 * y ^ 2 * z ^ 2 + 4080051270 * y ^ 2 * z ^ 3)
    + x ^ 2 * (-8413755629 - 12062569944 * z - 8402334728 * z ^ 2 + 5018897665 * y * z
      + 1880997543 * y * z ^ 2 - 9196700557 * y ^ 2 * z ^ 2)
    + x ^ 3 * (8214734864 + 8214734864 * z) + 6857315142 * x ^ 4 := by
  simp [eval3, polyData]
  ring

/-- `x ∈ [0, 101/100]`, `y ∈ [0, 1]`, `z ∈ [1, 101/100]`. -/
def rootBox : Box3 := ⟨0, 101, 0, 100, 100, 1, 100⟩

-- `#eval leaves polyData 30 0 rootBox` gives `(222, 443)`: 222 leaves, 443 `checkBox` calls.

/-- `x ∈ [0, 101/200]`, `y ∈ [0, 1/2]`, `z ∈ [1, 101/100]` (one quarter of `rootBox`). -/
def boxA : Box3 := (splitBox (splitBox rootBox 0).1 1).1

/-- `x ∈ [101/200, 101/100]`, `y ∈ [0, 1/2]`, `z ∈ [1, 101/100]` (another quarter). -/
def boxC : Box3 := (splitBox (splitBox rootBox 0).2 1).1

/-- A single box: `x ∈ [0, 1/1600]`, `y ∈ [0, 1/1600]`, `z ∈ [1, 1601/1600]`. -/
theorem test_box : checkBox polyData ⟨0, 1, 0, 1, 1600, 1, 1600⟩ = true := by decide +kernel

theorem posOn_test_box : PosOn polyData ⟨0, 1, 0, 1, 1600, 1, 1600⟩ := checkBox_sound test_box

/-- A cover in one kernel theorem (two leaves, three `checkBox` calls). -/
theorem test_boxA : cover polyData 30 2 boxA = true := by decide +kernel

theorem posOn_boxA : PosOn polyData boxA := cover_sound test_boxA

/-- End to end, with plain inequalities (combine with `polyData_eval` for the explicit
polynomial). -/
example (x y z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 101 / 200) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2)
    (hz0 : 1 ≤ z) (hz1 : z ≤ 101 / 100) : 0 < eval3 polyData x y z := by
  apply posOn_boxA
  rw [Box3.mem_iff (by decide)]
  simp only [boxA, splitBox, rootBox]
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Manual splitting: the two halves of `boxA` (split along `z`), one kernel theorem each. -/
theorem test_boxA_lo : checkBox polyData (splitBox boxA 2).1 = true := by decide +kernel

theorem test_boxA_hi : checkBox polyData (splitBox boxA 2).2 = true := by decide +kernel

example : PosOn polyData boxA :=
  PosOn.split 2 (checkBox_sound test_boxA_lo) (checkBox_sound test_boxA_hi)

/-- Slices: the four depth-`2` sub-boxes of `boxC` (`frontier 2 2 boxC`), two per kernel theorem. -/
theorem test_boxC_01 : coverSlice polyData 30 2 2 boxC 0 2 = true := by decide +kernel

theorem test_boxC_23 : coverSlice polyData 30 2 2 boxC 2 4 = true := by decide +kernel

theorem posOn_boxC : PosOn polyData boxC :=
  SliceOK.posOn ((coverSlice_sound test_boxC_01).trans (by omega) (by omega)
    (coverSlice_sound test_boxC_23))

/-- Two variables: `1 + y² - x y + x² > 0` on `[-1, 1]²` (a ragged array: it is padded). -/
theorem test_2d : cover2 [[1, 0, 1], [0, -1], [1]] 10 0 ⟨-4, 8, -4, 8, 4⟩ = true := by
  decide +kernel

example : PosOn2 [[1, 0, 1], [0, -1], [1]] ⟨-4, 8, -4, 8, 4⟩ := cover2_sound test_2d

example (x y : ℝ) : eval2 [[1, 0, 1], [0, -1], [1]] x y = 1 + y ^ 2 - x * y + x ^ 2 := by
  simp [eval2]
  ring

/-! The whole `rootBox` is certified in the same way by the 11 kernel theorems
`coverSlice polyData 30 7 0 rootBox i j = true` for `(i, j)` = `(0, 32)`, `(32, 34)`, `(34, 48)`,
`(48, 50)`, `(50, 82)`, `(82, 97)`, `(97, 98)`, `(98, 101)`, `(101, 112)`, `(112, 119)`,
`(119, 128)` (at most 64 `checkBox` calls each, 500 in total), combined by `SliceOK.trans` and
`SliceOK.posOn` into `PosOn polyData rootBox`.  This takes about 110 s of kernel time (peak
3.7 GB with `set_option Elab.async false`), so it is not run here. -/

end Test

end LowDensity.BernZ

#print axioms LowDensity.BernZ.checkBox_sound
#print axioms LowDensity.BernZ.cover_sound
#print axioms LowDensity.BernZ.SliceOK.posOn
#print axioms LowDensity.BernZ.cover2_sound
#print axioms LowDensity.BernZ.posOn_test_box
#print axioms LowDensity.BernZ.posOn_boxA
#print axioms LowDensity.BernZ.posOn_boxC
