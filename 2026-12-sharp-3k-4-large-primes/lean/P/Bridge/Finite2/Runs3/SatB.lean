import P.Bridge.Finite2.Runs3.Point

/-!
# The valuation of a model, and the value of the builder forms at it

`mval b c st ln p Q P` is the valuation of the variables of `SysB` (`st t i`, `ln t i`: start and length of
run `i` of set `t`); `mpt` the point. `dot_vS`, `dot_vL`, `dot_vP`, `dot_rF`, `dot_eF`, … compute the
builder forms at it.
-/

open Finset

set_option linter.deprecated false

namespace BridgePlan.Finite2.SysB

open Cert

/-- Set of variable `k` (`k < nv`). -/
def secOf (b k : ℕ) : ℕ := if k < 3 then 0 else if k < 3 + b then 1 else 2

/-- The valuation of a model. -/
def mval (b c : ℕ) (st ln : ℕ → ℕ → ℤ) (p Q P : ℤ) (j : ℕ) : ℤ :=
  if j = 0 then 1
  else if j < 1 + nv b c then st (secOf b (j - 1)) (j - 1 - off b (secOf b (j - 1)))
  else if j < 1 + 2 * nv b c then
    ln (secOf b (j - 1 - nv b c)) (j - 1 - nv b c - off b (secOf b (j - 1 - nv b c)))
  else if j = 1 + 2 * nv b c then p
  else if j = 2 + 2 * nv b c then Q else P

section

variable {b c : ℕ} {st ln : ℕ → ℕ → ℤ} {p Q P : ℤ}

theorem secOf_off {t i : ℕ} (ht : t < 3) (hi : i < dim b c t) : secOf b (off b t + i) = t := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;>
    simp only [dim, off] at hi ⊢ <;> unfold secOf <;> split_ifs <;> omega

theorem off_lt {t i : ℕ} (ht : t < 3) (hi : i < dim b c t) : off b t + i < nv b c := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;>
    simp only [dim, off, nv] at hi ⊢ <;> omega

theorem mval_S {t i : ℕ} (ht : t < 3) (hi : i < dim b c t) :
    mval b c st ln p Q P (1 + off b t + i) = st t i := by
  have hs := secOf_off (b := b) (c := c) ht hi
  have hb := off_lt (b := b) (c := c) ht hi
  unfold mval
  rw [if_neg (by omega), if_pos (by omega), show 1 + off b t + i - 1 = off b t + i by omega, hs,
    show off b t + i - off b t = i by omega]

theorem mval_L {t i : ℕ} (ht : t < 3) (hi : i < dim b c t) :
    mval b c st ln p Q P (1 + nv b c + off b t + i) = ln t i := by
  have hs := secOf_off (b := b) (c := c) ht hi
  have hb := off_lt (b := b) (c := c) ht hi
  unfold mval
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 1 + nv b c + off b t + i - 1 - nv b c = off b t + i by omega, hs,
    show off b t + i - off b t = i by omega]

theorem mval_zero : mval b c st ln p Q P 0 = 1 := by simp [mval]

theorem mval_p : mval b c st ln p Q P (1 + 2 * nv b c) = p := by
  unfold mval; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem mval_Q : mval b c st ln p Q P (2 + 2 * nv b c) = Q := by
  unfold mval; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl]

theorem mval_P : mval b c st ln p Q P (3 + 2 * nv b c) = P := by
  unfold mval; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

/-- The point of a model. -/
abbrev mpt (b c : ℕ) (st ln : ℕ → ℕ → ℤ) (p Q P : ℤ) : List ℤ :=
  pt (NL b c) (mval b c st ln p Q P)

theorem dot_vS {t i : ℕ} (ht : t < 3) (hi : i < dim b c t) :
    dot (vS b c t i) (mpt b c st ln p Q P) = st t i := by
  have := off_lt (b := b) (c := c) ht hi
  unfold vS; rw [dot_uvec _ _ _ (by unfold NL; omega), mval_S ht hi]

theorem dot_vL {t i : ℕ} (ht : t < 3) (hi : i < dim b c t) :
    dot (vL b c t i) (mpt b c st ln p Q P) = ln t i := by
  have := off_lt (b := b) (c := c) ht hi
  unfold vL; rw [dot_uvec _ _ _ (by unfold NL; omega), mval_L ht hi]

theorem dot_one : dot (one b c) (mpt b c st ln p Q P) = 1 := by
  unfold one; rw [dot_uvec _ _ _ (by unfold NL; omega), mval_zero]

theorem dot_cst (a : ℤ) : dot (cst b c a) (mpt b c st ln p Q P) = a := by
  unfold cst; rw [dot_smul, dot_one, mul_one]

theorem dot_vP : dot (vP b c) (mpt b c st ln p Q P) = p := by
  unfold vP; rw [dot_uvec _ _ _ (by unfold NL; omega), mval_p]

theorem dot_vQ : dot (vQ b c) (mpt b c st ln p Q P) = Q := by
  unfold vQ; rw [dot_uvec _ _ _ (by unfold NL; omega), mval_Q]

theorem dot_vP5 : dot (vP5 b c) (mpt b c st ln p Q P) = P := by
  unfold vP5; rw [dot_uvec _ _ _ (by unfold NL; omega), mval_P]

/-- Sum of the lengths of set `t`. -/
def lsum (b c : ℕ) (ln : ℕ → ℕ → ℤ) (t : ℕ) : ℤ := ∑ i ∈ range (dim b c t), ln t i

/-- The excess of a model. -/
def rv (b c : ℕ) (ln : ℕ → ℕ → ℤ) (p : ℤ) : ℤ := p - lsum b c ln 0 - lsum b c ln 1 - lsum b c ln 2

/-- `e_t` of a model. -/
def ev (b c : ℕ) (ln : ℕ → ℕ → ℤ) (p : ℤ) (t : ℕ) : ℤ := lsum b c ln t - rv b c ln p - 3

theorem list_sum_range_map (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem dot_lenSum {t : ℕ} (ht : t < 3) :
    dot (lenSum b c t) (mpt b c st ln p Q P) = lsum b c ln t := by
  unfold lenSum lsum
  rw [dot_sumF, List.map_map, list_sum_range_map]
  exact sum_congr rfl fun i hi => dot_vL ht (mem_range.1 hi)

theorem dot_rF : dot (rF b c) (mpt b c st ln p Q P) = rv b c ln p := by
  unfold rF rv
  rw [dot_sub, dot_addF, dot_addF, dot_vP, dot_lenSum (by omega), dot_lenSum (by omega),
    dot_lenSum (by omega)]; ring

theorem dot_eF {t : ℕ} (ht : t < 3) : dot (eF b c t) (mpt b c st ln p Q P) = ev b c ln p t := by
  unfold eF ev; rw [dot_sub, dot_sub, dot_lenSum ht, dot_rF, dot_cst]

end

end BridgePlan.Finite2.SysB
