import P.Circle.Line
import P.S3.OutputsGDigits

/-!
# Circle.OGrid — Grid/IdxData — per-coordinate data of a trio (for B2.9)

For a coordinate `u : Idx` (an arc of one of the three lists): its lifted start and end, its digit
representatives (closed on `A, B`, open on `C`), and the carry `Ks u v w = ⌊b_u + b_v + b_w⌋`,
which is symmetric. `Sexp_eq`: `Sexp(u,v,w) = J(u,v,w)·(b_u+b_v+b_w − Ks)`. `carry_of_ne`: for three
distinct lists, `Ks ≤ Σ b` and `Σ e ≤ Ks + 1` (from `LiftAvoid` via `carry_bounds`).
-/

open Finset

noncomputable section

namespace Circle.OGrid

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- lifted end of an arc -/
def endOf : Idx m₁ m₂ m₃ → ℝ
  | Sum.inl i => T.A.e i
  | Sum.inr (Sum.inl j) => T.B.e j
  | Sum.inr (Sum.inr k) => T.C.e k

/-- digit representatives of an arc (closed on `A, B`, open on `C`) -/
def repsOf (Q : ℕ) : Idx m₁ m₂ m₃ → Finset ℤ
  | Sum.inl i => arcReps Q T.A true i
  | Sum.inr (Sum.inl j) => arcReps Q T.B true j
  | Sum.inr (Sum.inr k) => arcReps Q T.C false k

/-- the symmetric carry -/
def Ks (u v w : Idx m₁ m₂ m₃) : ℤ := ⌊T.startOf u + T.startOf v + T.startOf w⌋

theorem reps_bounds (Q : ℕ) {u : Idx m₁ m₂ m₃} {d : ℤ} (hd : d ∈ repsOf T Q u) :
    (Q : ℝ) * T.startOf u ≤ d ∧ (d : ℝ) ≤ Q * endOf T u := by
  rcases u with i | j | k
  · exact le_of_mem_arcReps Q T.A true hd
  · exact le_of_mem_arcReps Q T.B true hd
  · exact le_of_mem_arcReps Q T.C false hd

theorem start_lt_end (u : Idx m₁ m₂ m₃) : T.startOf u < endOf T u := by
  rcases u with i | j | k
  · exact T.A.pos i
  · exact T.B.pos j
  · exact T.C.pos k

theorem Ks_eq {u v w : Idx m₁ m₂ m₃} {i : Fin m₁} {j : Fin m₂} {k : Fin m₃}
    (h : T.startOf u + T.startOf v + T.startOf w = T.A.b i + T.B.b j + T.C.b k) :
    Ks T u v w = T.K i j k := by
  unfold Ks Trio.K; rw [h]


theorem Sexp_eq (u v w : Idx m₁ m₂ m₃) :
    (T.Sexp (F := ℂ) u v w) = (Jform u v w : ℂ) *
      ((T.startOf u + T.startOf v + T.startOf w - Ks T u v w : ℝ) : ℂ) := by
  rcases u with i | i | i <;> rcases v with j | j | j <;> rcases w with k | k | k <;>
    simp only [Trio.Sexp, Jform, altExtend, zero_mul, Complex.coe_algebraMap] <;>
    first
    | rfl
    | (rw [Ks_eq T (i := i) (j := j) (k := k) (by simp only [Trio.startOf]; try ring)];
        simp only [Trio.startOf]; push_cast; ring)
    | (rw [Ks_eq T (i := i) (j := k) (k := j) (by simp only [Trio.startOf]; try ring)];
        simp only [Trio.startOf]; push_cast; ring)
    | (rw [Ks_eq T (i := j) (j := i) (k := k) (by simp only [Trio.startOf]; try ring)];
        simp only [Trio.startOf]; push_cast; ring)
    | (rw [Ks_eq T (i := j) (j := k) (k := i) (by simp only [Trio.startOf]; try ring)];
        simp only [Trio.startOf]; push_cast; ring)
    | (rw [Ks_eq T (i := k) (j := i) (k := j) (by simp only [Trio.startOf]; try ring)];
        simp only [Trio.startOf]; push_cast; ring)
    | (rw [Ks_eq T (i := k) (j := j) (k := i) (by simp only [Trio.startOf]; try ring)];
        simp only [Trio.startOf]; push_cast; ring)


theorem carry_aux {K : ℤ} {sA sB sC eA eB eC x y : ℝ}
    (hc : (K : ℝ) ≤ sA + sB + sC ∧ sA + sB + sC < eA + eB + eC ∧ eA + eB + eC ≤ K + 1)
    (hK : K = ⌊sA + sB + sC⌋) (hx : x = sA + sB + sC) (hy : y = eA + eB + eC) :
    (⌊x⌋ : ℝ) ≤ x ∧ y ≤ ⌊x⌋ + 1 := by
  refine ⟨Int.floor_le _, ?_⟩
  rw [hx, ← hK, hy]; exact hc.2.2

/-- carries of triples on three distinct lists -/
theorem carry_of_ne (hL : T.LiftAvoid) {u v w : Idx m₁ m₂ m₃} (h : (Jform u v w : ℂ) ≠ 0) :
    (Ks T u v w : ℝ) ≤ T.startOf u + T.startOf v + T.startOf w ∧
      endOf T u + endOf T v + endOf T w ≤ Ks T u v w + 1 := by
  rcases u with i | i | i <;> rcases v with j | j | j <;> rcases w with k | k | k <;>
    simp only [Jform, altExtend, ne_eq, not_true_eq_false, neg_eq_zero, one_ne_zero,
      not_false_eq_true] at h <;>
    simp only [Ks, Trio.startOf, endOf] <;>
    first
    | exact carry_aux (T.carry_bounds hL i j k) rfl (by ring) (by ring)
    | exact carry_aux (T.carry_bounds hL i k j) rfl (by ring) (by ring)
    | exact carry_aux (T.carry_bounds hL j i k) rfl (by ring) (by ring)
    | exact carry_aux (T.carry_bounds hL j k i) rfl (by ring) (by ring)
    | exact carry_aux (T.carry_bounds hL k i j) rfl (by ring) (by ring)
    | exact carry_aux (T.carry_bounds hL k j i) rfl (by ring) (by ring)

end Circle.OGrid
