import P.Bridge.Finite2.Runs3.SysB

/-!
# Enumeration of the tables of part (b) (as in `cert_runthree.py`, `tables`)

`leavesB b c`: the tables produced by the row-by-row generator before the column test and the final
canonicity test (first row least among the cyclic shifts of every row; rows nondecreasing; entries
within `3` of the first row). `canonical F`: `F` is lexicographically least among its images under index
shifts, reflection and (if `b = c`) transposition. `colsOK F`: every column takes two values mod `3`.
-/

namespace BridgePlan.Finite2.SysB

/-- Lexicographic order on lists of integers (as Python tuples). -/
def lexLE : List ℤ → List ℤ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLE as bs)

/-- Lexicographic order on tables (row by row). -/
def tabLE : Table → Table → Bool
  | [], _ => true
  | _ :: _, [] => false
  | r :: rs, s :: ss => (lexLE r s && !lexLE s r) || (r == s && tabLE rs ss)

/-- Cyclic shifts of a row, renormalized (`shifts` of the program). -/
def shiftsRow (row : List ℤ) : List (List ℤ) :=
  (List.range row.length).map fun j =>
    (row.drop j ++ (row.take j).map (· + 3)).map (· - row.getD j 0)

/-- Nondecreasing lists of length `m` with entries in `[lo, 3]`, in lexicographic order. -/
def ndl : ℕ → ℤ → List (List ℤ)
  | 0, _ => [[]]
  | m + 1, lo => ((List.range (4 - lo).toNat).map (fun t : ℕ => lo + (t : ℤ))).flatMap fun x =>
      (ndl m x).map (x :: ·)

/-- Normalized rows `(0, x₁, …, x_{c-1})`, nondecreasing, `≤ 3`, containing `1` or `2`. -/
def firsts (c : ℕ) : List (List ℤ) :=
  ((ndl (c - 1) 0).filter fun r => r.any fun v => v == 1 || v == 2).map (0 :: ·)

def leRow (r s : List ℤ) : Bool := (List.zip r s).all fun t => t.1 ≤ t.2

/-- `head` is least among its cyclic shifts. -/
def minShift (head : List ℤ) : Bool := (shiftsRow head).all fun s => lexLE head s

/-- Candidate further rows for a first row. -/
def rowsFor (c : ℕ) (head : List ℤ) : List (List ℤ) :=
  ((List.range 4).map (fun t : ℕ => (t : ℤ))).flatMap fun t =>
    ((firsts c).filter fun r => (shiftsRow r).all (fun s => lexLE head s) &&
      (List.zip head r).all fun xy => t + xy.2 ≤ xy.1 + 3).map fun r => r.map (t + ·)

/-- Row-by-row extension (`extend` of the program, before the final tests). -/
def extendB (rows : List (List ℤ)) : ℕ → List ℤ → List Table
  | 0, _ => [[]]
  | n + 1, last => (rows.filter (leRow last)).flatMap fun s => (extendB rows n s).map (s :: ·)

/-- All leaves of the generator. -/
def leavesB (b c : ℕ) : List Table :=
  ((firsts c).filter minShift).flatMap fun head =>
    (extendB (rowsFor c head) (b - 1) head).map (head :: ·)

section Sym

variable (b c : ℕ)

/-- Periodic extension of a `b × c` table (`get` of the program). -/
def gget (F : Table) (j l : ℤ) : ℤ := tget b c F j l

/-- Index shift with renormalization. -/
def shiftTab (F : Table) (s t : ℕ) : Table :=
  (List.range b).map fun j : ℕ => (List.range c).map fun l : ℕ =>
    gget b c F ((j : ℤ) + s) ((l : ℤ) + t) - gget b c F s t

/-- Reflection `(j, l) ↦ -F(b-1-j, c-1-l)` (`rev` of the program). -/
def reflTab (F : Table) : Table := (F.reverse).map fun row => (row.reverse).map (- ·)

/-- Transposition. -/
def transTab (F : Table) : Table :=
  (List.range c).map fun l => (List.range b).map fun j => (F.getD j []).getD l 0

/-- The images of `F` under the symmetries. -/
def images (F : Table) : List Table :=
  let base := if b == c then [F, reflTab F, transTab b c F, reflTab (transTab b c F)] else [F, reflTab F]
  base.flatMap fun G => (List.range b).flatMap fun s => (List.range c).map fun t => shiftTab b c G s t

/-- `F` is least among its images. -/
def canonical (F : Table) : Bool := (images b c F).all fun G => tabLE F G

/-- Every column takes at least two values modulo `3`. -/
def colsOK (F : Table) : Bool :=
  (List.range c).all fun l =>
    let col := F.map fun row => row.getD l 0
    col.any fun v => v % 3 != (col.headD 0) % 3

end Sym

end BridgePlan.Finite2.SysB
