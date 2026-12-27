import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certificate trees for integer infeasibility, and their soundness

A point is a list of integers `x` with `x = 1 :: _` (homogeneous coordinate); a form is a list of
integers with value `dot f x`; a system `L` holds at `x` (`Sat L x`) if `dot f x ≤ 0` for all `f ∈ L`.

A `Tree` proves that no admissible point satisfies `L`:
* `farkas λ`: a nonnegative combination of rows of `L` equal to `(c, 0, …, 0)` with `c > 0`;
* `split φ k m eqs lo hi`: `φ − k` is congruent to `0` modulo `m` at every point of `L`, checked by
  `φ − k − Σ c·L[i] ≡ 0` entrywise, where each `L[i]` used also has `−L[i]` among the rows (so
  `L[i] = 0` there); `lo` refutes `L ++ [φ − k]` and `hi` refutes `L ++ [k + m − φ]`;
* `disj j kids`: `D[j]` is a list of alternatives, one of which holds at every admissible point; the
  child for alternative `A` refutes `L ++ A`;
* `leaf`: an external test `leafOK L` with its own soundness hypothesis.

`check_sound` is proved once; the data are checked by kernel evaluation of `check`.
-/

namespace BridgePlan.Finite2.Cert

/-- Affine forms in homogeneous coordinates. -/
abbrev Form := List ℤ

def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def addF : Form → Form → Form
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addF as bs

def smul (c : ℤ) (f : Form) : Form := f.map (c * ·)

@[simp] theorem dot_nil_left (x : List ℤ) : dot [] x = 0 := by cases x <;> rfl

@[simp] theorem dot_nil_right (f : Form) : dot f [] = 0 := by cases f <;> rfl

theorem dot_cons (a b : ℤ) (as bs : List ℤ) : dot (a :: as) (b :: bs) = a * b + dot as bs := rfl

theorem dot_addF (f g x : List ℤ) : dot (addF f g) x = dot f x + dot g x := by
  induction f generalizing g x with
  | nil => simp [addF]
  | cons a as ih =>
    cases g with
    | nil => simp [addF]
    | cons b bs =>
      cases x with
      | nil => simp [addF]
      | cons c cs => simp only [addF, dot_cons, ih]; ring

theorem dot_smul (c : ℤ) (f x : List ℤ) : dot (smul c f) x = c * dot f x := by
  induction f generalizing x with
  | nil => simp [smul]
  | cons a as ih =>
    cases x with
    | nil => simp [smul]
    | cons b bs =>
      simp only [smul, List.map_cons] at ih ⊢
      rw [dot_cons, dot_cons, ih]; ring

/-- A system holds at a point. -/
def Sat (L : List Form) (x : List ℤ) : Prop := ∀ f ∈ L, dot f x ≤ 0

theorem Sat.append {L A : List Form} {x : List ℤ} (h : Sat L x) (h' : Sat A x) : Sat (L ++ A) x := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact h f hf
  · exact h' f hf

theorem Sat.singleton {f : Form} {x : List ℤ} (h : dot f x ≤ 0) : Sat [f] x := by
  intro g hg; rw [List.mem_singleton.1 hg]; exact h

/-- Row `i` of a system (`[]`, the zero form, out of range). -/
def row (L : List Form) (i : ℕ) : Form := L.getD i []

theorem dot_row_nonpos {L : List Form} {x : List ℤ} (h : Sat L x) (i : ℕ) : dot (row L i) x ≤ 0 := by
  unfold row
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge i L.length with hi | hi
  · rw [List.getElem?_eq_getElem hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none hi]; simp

theorem list_sum_nonpos (l : List ℤ) (h : ∀ y ∈ l, y ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact add_nonpos (h a (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- Integer combination of rows. -/
def comb (L : List Form) : List (ℕ × ℤ) → Form
  | [] => []
  | (i, c) :: r => addF (smul c (row L i)) (comb L r)

theorem dot_comb (L : List Form) (cs : List (ℕ × ℤ)) (x : List ℤ) :
    dot (comb L cs) x = (cs.map fun t => t.2 * dot (row L t.1) x).sum := by
  induction cs with
  | nil => simp [comb]
  | cons t r ih => obtain ⟨i, c⟩ := t; simp [comb, dot_addF, dot_smul, ih]

/-- The Farkas test: nonnegative multipliers, combination `(c, 0, …, 0)` with `c > 0`. -/
def farkasOK (L : List Form) (lam : List (ℕ × ℕ)) : Bool :=
  match comb L (lam.map fun t => (t.1, (t.2 : ℤ))) with
  | c :: rest => decide (0 < c) && rest.all (· == 0)
  | [] => false

theorem dot_all_zero (t xs : List ℤ) (h : t.all (· == 0) = true) : dot t xs = 0 := by
  induction t generalizing xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases xs with
    | nil => simp
    | cons b bs => rw [dot_cons, h.1, ih bs h.2]; ring

theorem farkasOK_sound {L : List Form} {lam : List (ℕ × ℕ)} (h : farkasOK L lam = true)
    {xs : List ℤ} (hx : Sat L (1 :: xs)) : False := by
  unfold farkasOK at h
  have hle : dot (comb L (lam.map fun t => (t.1, (t.2 : ℤ)))) (1 :: xs) ≤ 0 := by
    rw [dot_comb]
    apply list_sum_nonpos
    intro y hy
    simp only [List.map_map, List.mem_map, Function.comp] at hy
    obtain ⟨t, -, rfl⟩ := hy
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (dot_row_nonpos hx _)
  revert hle h
  cases comb L (lam.map fun t => (t.1, (t.2 : ℤ))) with
  | nil => intro h _; exact absurd h (by simp)
  | cons c rest =>
    intro h hle
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [dot_cons, dot_all_zero rest xs h.2] at hle
    linarith [h.1]

/-- Equalities used in a split: `(i, i', c)` with `L[i'] = −L[i]`. -/
def eqsOK (L : List Form) (eqs : List (ℕ × ℕ × ℤ)) : Bool :=
  eqs.all fun e => row L e.2.1 == smul (-1) (row L e.1)

/-- The congruence test of a split. -/
def splitOK (L : List Form) (φ : Form) (k : ℤ) (m : ℕ) (eqs : List (ℕ × ℕ × ℤ)) : Bool :=
  eqsOK L eqs &&
    (addF φ (addF [-k] (smul (-1) (comb L (eqs.map fun e => (e.1, e.2.2)))))).all
      (fun a => a % (m : ℤ) == 0)

theorem dvd_dot (m : ℤ) (f x : List ℤ) (h : f.all (fun a => a % m == 0) = true) : m ∣ dot f x := by
  induction f generalizing x with
  | nil => simp
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases x with
    | nil => simp
    | cons b bs =>
      rw [dot_cons]
      exact dvd_add (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h.1) _) (ih bs h.2)

theorem splitOK_sound {L : List Form} {φ : Form} {k : ℤ} {m : ℕ} {eqs : List (ℕ × ℕ × ℤ)}
    (h : splitOK L φ k m eqs = true) {xs : List ℤ} (hx : Sat L (1 :: xs)) :
    dot φ (1 :: xs) ≤ k ∨ k + m ≤ dot φ (1 :: xs) := by
  unfold splitOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨he, hd⟩ := h
  have hz : dot (comb L (eqs.map fun e => (e.1, e.2.2))) (1 :: xs) = 0 := by
    rw [dot_comb]
    apply List.sum_eq_zero
    intro y hy
    simp only [List.map_map, List.mem_map, Function.comp] at hy
    obtain ⟨e, he', rfl⟩ := hy
    have h1 := List.all_eq_true.1 he e he'
    simp only [beq_iff_eq] at h1
    have h2 := dot_row_nonpos hx e.2.1
    rw [h1, dot_smul] at h2
    have h3 := dot_row_nonpos hx e.1
    have : dot (row L e.1) (1 :: xs) = 0 := by linarith
    rw [this, mul_zero]
  have hdv := dvd_dot _ _ (1 :: xs) hd
  rw [dot_addF, dot_addF, dot_smul, hz] at hdv
  have hk : dot [-k] (1 :: xs) = -k := by simp [dot_cons]
  rw [hk] at hdv
  obtain ⟨q, hq⟩ := hdv
  rcases le_or_gt q 0 with hq0 | hq0
  · left; nlinarith [(Int.natCast_nonneg m : (0 : ℤ) ≤ m)]
  · right; nlinarith [(Int.natCast_nonneg m : (0 : ℤ) ≤ m)]

mutual
/-- Certificate trees. -/
inductive Tree where
  | farkas (lam : List (ℕ × ℕ))
  | split (φ : Form) (k : ℤ) (m : ℕ) (eqs : List (ℕ × ℕ × ℤ)) (lo hi : Tree)
  | disj (j : ℕ) (kids : Forest)
  | leaf
/-- Lists of trees. -/
inductive Forest where
  | nil
  | cons (t : Tree) (rest : Forest)
end

variable (D : List (List (List Form))) (leafOK : List Form → Bool)

mutual
/-- The checker. -/
def check (L : List Form) : Tree → Bool
  | .farkas lam => farkasOK L lam
  | .split φ k m eqs lo hi =>
      splitOK L φ k m eqs && check (L ++ [addF φ [-k]]) lo &&
        check (L ++ [addF [k + m] (smul (-1) φ)]) hi
  | .disj j kids =>
      match D[j]? with
      | some alts => checkForest L alts kids
      | none => false
  | .leaf => leafOK L
/-- The checker on a list of alternatives. -/
def checkForest (L : List Form) : List (List Form) → Forest → Bool
  | [], .nil => true
  | A :: As, .cons t ts => check (L ++ A) t && checkForest L As ts
  | _, _ => false
end

set_option linter.unusedSectionVars false

variable {D leafOK} (G : List ℤ → Prop)
  (hleaf : ∀ L xs, leafOK L = true → Sat L (1 :: xs) → G (1 :: xs) → False)
  (hD : ∀ xs, G (1 :: xs) → ∀ d ∈ D, ∃ A ∈ d, Sat A (1 :: xs))
include hleaf hD

mutual
/-- **Soundness** of the checker. -/
theorem check_sound (L : List Form) (xs : List ℤ) (hx : Sat L (1 :: xs)) (hG : G (1 :: xs)) :
    (t : Tree) → check D leafOK L t = true → False
  | .farkas lam, h => farkasOK_sound h hx
  | .split φ k m eqs lo hi, h => by
      simp only [check, Bool.and_eq_true] at h
      obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
      rcases splitOK_sound hs hx with h1 | h1
      · refine check_sound _ xs (hx.append (Sat.singleton ?_)) hG lo hlo
        rw [dot_addF]; simp [dot_cons]; linarith
      · refine check_sound _ xs (hx.append (Sat.singleton ?_)) hG hi hhi
        rw [dot_addF, dot_smul]; simp [dot_cons]; linarith
  | .disj j kids, h => by
      simp only [check] at h
      split at h
      · rename_i alts halts
        obtain ⟨A, hA, hsat⟩ := hD xs hG alts (List.mem_of_getElem? halts)
        exact checkForest_sound L xs hx hG alts kids h A hA hsat
      · simp at h
  | .leaf, h => hleaf L xs h hx hG
/-- Soundness on a list of alternatives. -/
theorem checkForest_sound (L : List Form) (xs : List ℤ) (hx : Sat L (1 :: xs)) (hG : G (1 :: xs)) :
    (alts : List (List Form)) → (kids : Forest) → checkForest D leafOK L alts kids = true →
      ∀ A ∈ alts, Sat A (1 :: xs) → False
  | [], .nil, _, A, hA, _ => by simp at hA
  | B :: Bs, .cons t ts, h, A, hA, hsat => by
      simp only [checkForest, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hA with hAB | hA
      · rw [hAB] at hsat; exact check_sound (L ++ B) xs (hx.append hsat) hG t h.1
      · exact checkForest_sound L xs hx hG Bs ts h.2 A hA hsat
  | [], .cons _ _, h, _, _, _ => by simp [checkForest] at h
  | _ :: _, .nil, h, _, _, _ => by simp [checkForest] at h
end

/-- The form used downstream: an accepted tree leaves no admissible point. -/
theorem no_point {L : List Form} {t : Tree} (h : check D leafOK L t = true) :
    ¬ ∃ xs, Sat L (1 :: xs) ∧ G (1 :: xs) := fun ⟨xs, hx, hG⟩ =>
  check_sound G hleaf hD L xs hx hG t h

omit hleaf hD

/-- Kernel evaluation on toy systems in `(1, x, y, z)`: `x, y ≥ 1`, `x + y ≤ 1` (Farkas); and
`x + y = 2z`, `x + y = 1` (a parity split, the equality given as a pair of opposite rows). -/
example : check [] (fun _ => false)
    [[1, -1, 0], [1, 0, -1], [-1, 1, 1]] (.farkas [(0, 1), (1, 1), (2, 1)]) = true := by
  decide +kernel

example : check [] (fun _ => false)
    [[0, 1, 1, -2], [0, -1, -1, 2], [1, -1, -1, 0], [-1, 1, 1, 0]]
    (.split [0, 1, 1, 0] 0 2 [(0, 1, 1)] (.farkas [(2, 1), (4, 1)]) (.farkas [(3, 1), (4, 1)])) = true := by
  decide +kernel

end BridgePlan.Finite2.Cert

#print axioms BridgePlan.Finite2.Cert.check_sound
#print axioms BridgePlan.Finite2.Cert.no_point
