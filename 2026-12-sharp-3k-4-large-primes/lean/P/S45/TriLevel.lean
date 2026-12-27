import P.S45.FocalAbstract

/-!
# S45/TriLevel — the level recursion replacing the Serre presentation of `A₂⁽¹⁾` (for `prop:w2-tri`)

`A₁, A₂, A₃` are elements of a Lie algebra with `[A_i,[A_i,A_j]] = 0`. A *level* is a triple `x` with
`[A_i,x_j] + [A_j,x_i] = 0` and `[A_i,[A_i,x_j]] = 0` for all `i, j` (`Lev`); `A` itself is one. From a level `x` put (`(i,j,l)` cyclic)
`y_i = [A_j,x_l]`, `h_i = [A_i,y_i]`, `x'_i = -½[A_i,h_i]`. Then `x'` is again a level (`lev_nx`), and
`ad A_i` maps each of `x, y, h` to multiples of `y, h, x'` (`table`). In the loop algebra of `𝔰𝔩₃` this is
multiplication by the loop variable; no presentation theorem (Gabber–Kac) is used.

`nx_nx`: with `B_i = [A_j,A_l]`, `x''_l = ½[B_i,[B_j,[B_j,x_j]]]`; so high levels are long brackets with the `B`'s.
-/

namespace Circle.S45.Tri

variable {K : Type*} {L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

omit [CharZero K] in
theorem serre_op {p q : L} (h : ⁅p, ⁅p, q⁆⁆ = 0) (u : L) :
    ⁅p, ⁅p, ⁅q, u⁆⁆⁆ = (2 : K) • ⁅p, ⁅q, ⁅p, u⁆⁆⁆ - ⁅q, ⁅p, ⁅p, u⁆⁆⁆ := by
  have h1 : ⁅⁅p, ⁅p, q⁆⁆, u⁆ = 0 := by rw [h, zero_lie]
  rw [lie_lie, lie_lie, lie_lie, lie_sub] at h1
  rw [two_smul, ← sub_eq_zero, ← h1]; abel

omit [CharZero K] in
/-- `[r,[q,x_r]] = 0` -/
theorem lev1 {q r xq xr : L} (h1 : ⁅q, xr⁆ + ⁅r, xq⁆ = 0) (h2 : ⁅r, ⁅r, xq⁆⁆ = 0) :
    ⁅r, ⁅q, xr⁆⁆ = 0 := by
  rw [eq_neg_of_add_eq_zero_left h1, lie_neg, h2, neg_zero]

/-- `[q,h_p] = -½[q,h_q]`, for `h_p = [p,[q,x_r]]`, `h_q = [q,[r,x_p]]` -/
theorem lev2 {p q r xp xr : L} (h : ⁅q, ⁅q, p⁆⁆ = 0) (h1 : ⁅p, xr⁆ + ⁅r, xp⁆ = 0)
    (h2 : ⁅q, ⁅q, xr⁆⁆ = 0) :
    ⁅q, ⁅p, ⁅q, xr⁆⁆⁆ = (-(1 / 2) : K) • ⁅q, ⁅q, ⁅r, xp⁆⁆⁆ := by
  have := serre_op (K := K) h xr
  rw [h2, lie_zero, sub_zero, eq_neg_of_add_eq_zero_left h1, lie_neg, lie_neg] at this
  have h3 : ⁅q, ⁅q, ⁅r, xp⁆⁆⁆ = -((2 : K) • ⁅q, ⁅p, ⁅q, xr⁆⁆⁆) := by rw [← this, neg_neg]
  rw [h3]; module

variable (K) in
include K in
omit [CharZero K] in
/-- `[p,[p,h_p]] = 0` -/
theorem lev3 {p q xr : L} (h : ⁅p, ⁅p, q⁆⁆ = 0) (h2 : ⁅p, ⁅p, xr⁆⁆ = 0) :
    ⁅p, ⁅p, ⁅p, ⁅q, xr⁆⁆⁆⁆ = 0 := by
  have e := serre_op (K := K) h xr
  rw [h2, lie_zero, sub_zero] at e
  have e' := serre_op (K := K) h ⁅p, xr⁆
  rw [h2, lie_zero, lie_zero, lie_zero, smul_zero, sub_zero] at e'
  rw [e, lie_smul, e', smul_zero]

/-- for `[r,y] = 0`: `[q,[r,[q,y]]] = ½[r,[q,[q,y]]]` -/
theorem lev4 {q r y : L} (h : ⁅q, ⁅q, r⁆⁆ = 0) (hy : ⁅r, y⁆ = 0) :
    ⁅q, ⁅r, ⁅q, y⁆⁆⁆ = ((1 / 2) : K) • ⁅r, ⁅q, ⁅q, y⁆⁆⁆ := by
  have := serre_op (K := K) h y
  rw [hy, lie_zero, lie_zero, eq_comm, sub_eq_zero] at this
  rw [← this]; module

variable (K) in
include K in
/-- then `[q,[q,[r,[q,y]]]] = 0` if moreover `[q,[q,[q,y]]] = 0` -/
theorem lev5 {q r y : L} (h : ⁅q, ⁅q, r⁆⁆ = 0) (hy : ⁅r, y⁆ = 0) (h3 : ⁅q, ⁅q, ⁅q, y⁆⁆⁆ = 0) :
    ⁅q, ⁅q, ⁅r, ⁅q, y⁆⁆⁆⁆ = 0 := by
  have e := serre_op (K := K) h ⁅q, y⁆
  rw [h3, lie_zero, sub_zero] at e
  have e' := congrArg (fun z => ⁅q, z⁆) (lev4 (K := K) h hy)
  simp only [lie_smul] at e'
  have h4 : (3 / 2 : K) • ⁅q, ⁅r, ⁅q, ⁅q, y⁆⁆⁆⁆ = 0 := by
    have : (3 / 2 : K) • ⁅q, ⁅r, ⁅q, ⁅q, y⁆⁆⁆⁆ =
      (2 : K) • ⁅q, ⁅r, ⁅q, ⁅q, y⁆⁆⁆⁆ - (1 / 2 : K) • ⁅q, ⁅r, ⁅q, ⁅q, y⁆⁆⁆⁆ := by module
    rw [this, ← e, ← e', sub_self]
  rw [e, (smul_eq_zero.1 h4).resolve_left (by norm_num), smul_zero]

section Triple

variable (A : Fin 3 → L)

/-- a level -/
def Lev (x : Fin 3 → L) : Prop :=
  (∀ i j, ⁅A i, x j⁆ + ⁅A j, x i⁆ = 0) ∧ ∀ i j, ⁅A i, ⁅A i, x j⁆⁆ = 0

/-- `y_i = [A_j,x_l]` -/
def yy (x : Fin 3 → L) (i : Fin 3) : L := ⁅A (i + 1), x (i + 2)⁆

/-- `h_i = [A_i,y_i]` -/
def hh (x : Fin 3 → L) (i : Fin 3) : L := ⁅A i, yy A x i⁆

variable (K) in
/-- the next level -/
def nx (x : Fin 3 → L) (i : Fin 3) : L := (-(1 / 2) : K) • ⁅A i, hh A x i⁆

theorem f11 (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
theorem f12 (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl
theorem f21 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl
theorem f22 (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl

variable {A} (hA : ∀ i j, ⁅A i, ⁅A i, A j⁆⁆ = 0) {x : Fin 3 → L} (hx : Lev A x)

omit [Field K] [CharZero K] [LieAlgebra K L] in
include hA in
theorem lev_A : Lev A A := ⟨fun i j => by rw [← lie_skew (A i) (A j), neg_add_cancel], hA⟩

omit [Field K] [CharZero K] [LieAlgebra K L] in
include hx in
theorem yy_neg (i : Fin 3) : yy A x i = -⁅A (i + 2), x (i + 1)⁆ :=
  eq_neg_of_add_eq_zero_left (hx.1 _ _)

omit [Field K] [CharZero K] [LieAlgebra K L] in
include hx in
theorem A1_yy (i : Fin 3) : ⁅A (i + 1), yy A x i⁆ = 0 := hx.2 _ _

omit [Field K] [CharZero K] [LieAlgebra K L] in
include hx in
theorem A2_yy (i : Fin 3) : ⁅A (i + 2), yy A x i⁆ = 0 := by
  rw [yy_neg hx, lie_neg, hx.2, neg_zero]

include hA hx in
theorem A1_hh (i : Fin 3) : ⁅A (i + 1), hh A x i⁆ = nx K A x (i + 1) := by
  have := lev2 (K := K) (hA (i + 1) i) (hx.1 i (i + 2)) (hx.2 (i + 1) (i + 2))
  simp only [hh, nx, yy, f11, f12]; exact this

include hA hx in
theorem A2_hh (i : Fin 3) : ⁅A (i + 2), hh A x i⁆ = nx K A x (i + 2) := by
  have := lev2 (K := K) (hA (i + 2) i) (hx.1 i (i + 1)) (hx.2 (i + 2) (i + 1))
  simp only [hh, nx]
  rw [yy_neg hx, yy_neg hx (i + 2), f21, f22]
  simp only [lie_neg, this, smul_neg]

theorem A0_hh (i : Fin 3) : ⁅A i, hh A x i⁆ = (-2 : K) • nx K A x i := by
  simp only [nx]; module

include hA hx in
omit [CharZero K] in
theorem A_nx (i : Fin 3) : ⁅A i, nx K A x i⁆ = 0 := by
  rw [nx, lie_smul, hh, yy, lev3 K (hA i (i + 1)) (hx.2 i (i + 2)), smul_zero]

variable (K) in
include hA hx in
theorem lev_nx_aux (i : Fin 3) : ⁅A i, nx K A x (i + 1)⁆ + ⁅A (i + 1), nx K A x i⁆ = 0 := by
  have h := lev4 (K := K) (y := yy A x i) (hA i (i + 1)) (A1_yy hx i)
  rw [← A1_hh hA hx i]
  change ⁅A i, ⁅A (i + 1), hh A x i⁆⁆ = _ • ⁅A (i + 1), ⁅A i, hh A x i⁆⁆ at h
  rw [h, nx, lie_smul]; module

variable (K) in
include hA hx in
theorem lev_nx : Lev A (nx K A x) := by
  have h3 : ∀ i, ⁅A i, ⁅A i, hh A x i⁆⁆ = 0 := fun i =>
    lev3 K (hA i (i + 1)) (hx.2 i (i + 2))
  have e1 := lev_nx_aux K hA hx
  have cases3 : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rcases cases3 i j with rfl | rfl | rfl
    · rw [A_nx hA hx, add_zero]
    · exact e1 i
    · have := e1 (i + 2); rw [f21] at this; rw [add_comm]; exact this
  · rcases cases3 i j with rfl | rfl | rfl
    · rw [A_nx hA hx, lie_zero]
    · rw [← A1_hh hA hx i]
      exact lev5 K (hA i (i + 1)) (A1_yy hx i) (h3 i)
    · rw [← A2_hh hA hx i]
      exact lev5 K (hA i (i + 2)) (A2_yy hx i) (h3 i)

/-! ### brackets with `B_i = [A_j,A_l]` -/

include hA hx in
theorem B_yy (i : Fin 3) : ⁅yy A A i, yy A x (i + 1)⁆ = -nx K A x (i + 2) := by
  have h1 := A1_yy hx (i + 1)
  have h2 := A2_hh (K := K) hA hx (i + 1)
  rw [f11] at h1
  rw [f12] at h2
  have h3 := A1_hh (K := K) hA hx (i + 1)
  rw [f11] at h3
  rw [yy, lie_lie, h1, lie_zero, zero_sub]
  change -⁅A (i + 2), hh A x (i + 1)⁆ = _
  rw [h3]

include hA hx in
theorem B_hh1 (i : Fin 3) : ⁅yy A A i, hh A x (i + 1)⁆ = -yy A (nx K A x) i := by
  have h3 := A1_hh (K := K) hA hx (i + 1)
  rw [f11] at h3
  rw [yy, lie_lie, h3, A0_hh (K := K), lie_smul, yy_neg (lev_nx K hA hx)]
  have := (lev_nx K hA hx).1 (i + 1) (i + 2)
  rw [eq_neg_of_add_eq_zero_left this]; module

include hA hx in
theorem B_hh2 (i : Fin 3) : ⁅yy A A i, hh A x (i + 2)⁆ = -yy A (nx K A x) i := by
  have h3 := A2_hh (K := K) hA hx (i + 2)
  rw [f22] at h3
  rw [yy, lie_lie, h3, A0_hh (K := K), lie_smul, yy]
  have := (lev_nx K hA hx).1 (i + 1) (i + 2)
  rw [eq_neg_of_add_eq_zero_right this]; module

include hx in
theorem B_xx (i : Fin 3) : ⁅yy A A i, x i⁆ = hh A x (i + 1) + hh A x (i + 2) := by
  have h1 : ⁅A (i + 2), x i⁆ = yy A x (i + 1) := by rw [yy, f11, f12]
  have h2 : ⁅A (i + 1), x i⁆ = -yy A x (i + 2) := by rw [yy_neg hx, f21, f22, neg_neg]
  rw [yy, lie_lie, h1, h2, lie_neg, sub_neg_eq_add]; rfl

include hA hx in
/-- two levels up = three brackets with the `B`'s -/
theorem nx_nx (i : Fin 3) : nx K A (nx K A x) (i + 2) =
    (1 / 2 : K) • ⁅yy A A i, ⁅yy A A (i + 1), ⁅yy A A (i + 1), x (i + 1)⁆⁆⁆ := by
  have h := B_yy (K := K) hA (lev_nx K hA hx) i
  rw [B_xx hx, lie_add, B_hh1 (K := K) hA hx, B_hh2 (K := K) hA hx, lie_add, lie_neg, h]
  module

end Triple

end Circle.S45.Tri
