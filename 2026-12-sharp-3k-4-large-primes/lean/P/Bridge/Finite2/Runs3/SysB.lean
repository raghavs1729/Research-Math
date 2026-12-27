import P.Bridge.Finite2.Cert.Tree

/-!
# The system `S'(F)` of part (b) and its disjunctions, as data (Definition `w9-run3-system`)

Variables (homogeneous point, length `2n + 4`, `n = 3 + b + c`): position `0` is the constant `1`;
`1 + off t + i` the start of run `i` of set `t` (`t = 0`: `W = -A`, 3 runs; `t = 1`: `B`, `b` runs;
`t = 2`: `C`, `c` runs); `1 + n + off t + i` its length; `1 + 2n` is `p`; `2 + 2n` is `Q` (`p = 2Q + 1`)
and `3 + 2n` is `P` (`p = 5P + s`). Rows are listed in the order of `cert_runthree.py` (`Check`), so
the generator's certificates index them directly. `sysB` is `S'(F)`; `possB` the possible contacts;
`disjB` the disjunctions (prime cases, (B1), (B2), (B4)).
-/

namespace BridgePlan.Finite2.SysB

open Cert

/-- A table: `b` rows of `c` entries. -/
abbrev Table := List (List ℤ)

section Builders

variable (b c : ℕ)

def nv : ℕ := 3 + b + c
def NL : ℕ := 2 * nv b c + 4

def uvec (N i : ℕ) : Form := (List.range N).map fun j => if j = i then 1 else 0
def zeroF (N : ℕ) : Form := List.replicate N 0
def sub (f g : Form) : Form := addF f (smul (-1) g)
def sumF (N : ℕ) (l : List Form) : Form := l.foldr addF (zeroF N)

def off : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | _ => 3 + b
def dim : ℕ → ℕ
  | 0 => 3
  | 1 => b
  | _ => c

def one : Form := uvec (NL b c) 0
def cst (a : ℤ) : Form := smul a (one b c)
def vS (t i : ℕ) : Form := uvec (NL b c) (1 + off b t + i)
def vL (t i : ℕ) : Form := uvec (NL b c) (1 + nv b c + off b t + i)
def vP : Form := uvec (NL b c) (1 + 2 * nv b c)
def vQ : Form := uvec (NL b c) (2 + 2 * nv b c)
def vP5 : Form := uvec (NL b c) (3 + 2 * nv b c)

/-- Sum of the lengths of set `t`. -/
def lenSum (t : ℕ) : Form := sumF (NL b c) ((List.range (dim b c t)).map (vL b c t))
/-- `r = p - Σ lengths`. -/
def rF : Form := sub (vP b c) (addF (lenSum b c 0) (addF (lenSum b c 1) (lenSum b c 2)))
/-- `e_t = |set t| - r - 3`. -/
def eF (t : ℕ) : Form := sub (sub (lenSum b c t) (rF b c)) (cst b c 3)

/-- (S4) with `r ≥ 10` (the range in which the result is used), and `e_A ≤ 5 - c`. -/
def rowsHead : List Form :=
  [sub (cst b c 10) (rF b c), smul (-1) (eF b c 0), smul (-1) (eF b c 1), smul (-1) (eF b c 2),
    sub (eF b c 0) (cst b c (5 - c))]

/-- (S1), (S2) for set `t`. -/
def rowsRuns (t : ℕ) : List Form :=
  (List.range (dim b c t)).flatMap fun i =>
    let nxt := if i + 1 < dim b c t then vS b c t (i + 1) else addF (vS b c t 0) (vP b c)
    [sub (one b c) (vL b c t i), sub (addF (addF (vS b c t i) (vL b c t i)) (one b c)) nxt]

/-- Table entry with the periodic extension `F(j + b, l) = F(j, l) + 3 = F(j, l + c)`. -/
def tget (F : Table) (j l : ℤ) : ℤ :=
  ((F.getD (j % (b : ℤ)).toNat []).getD (l % (c : ℤ)).toNat 0) + 3 * (j / b + l / c)

/-- Slack `lo(j, l)` (start side, gap index `v = F(j, l)`). -/
def loF (F : Table) (j l : ℕ) : Form :=
  let v := tget b c F j l
  let i := ((v - 1) % 3).toNat
  sub (sub (sub (addF (vS b c 1 j) (vS b c 2 l)) (vS b c 0 i)) (vL b c 0 i))
    (smul ((v - 1) / 3) (vP b c))

/-- Slack `hi(j, l)`. -/
def hiF (F : Table) (j l : ℕ) : Form :=
  let v := tget b c F j l
  sub (sub (sub (addF (addF (vS b c 0 (v % 3).toNat) (smul (v / 3) (vP b c))) (one b c))
    (addF (vS b c 1 j) (vS b c 2 l))) (vL b c 1 j)) (vL b c 2 l)

/-- All pairs `(j, l)` in the order of `product(range(b), range(c))`. -/
def cells : List (ℕ × ℕ) := (List.range b).flatMap fun j => (List.range c).map fun l => (j, l)

/-- (S3). -/
def rowsTable (F : Table) : List Form :=
  (cells b c).flatMap fun jl => [smul (-1) (loF b c F jl.1 jl.2), smul (-1) (hiF b c F jl.1 jl.2)]

/-- The system `S'(F)`. -/
def sysB (F : Table) : List Form :=
  rowsHead b c ++ rowsRuns b c 0 ++ rowsRuns b c 1 ++ rowsRuns b c 2 ++ rowsTable b c F

/-- A possible contact: the runs `(i, j, l)` of `W, B, C`, and its slack. -/
abbrev Contact := (ℕ × ℕ × ℕ) × Form

def runOf (u : ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => u.1
  | 1 => u.2.1
  | _ => u.2.2

/-- Possible start contacts (`side = 0`) and end contacts (`side = 1`). -/
def possB (F : Table) : ℕ → List Contact
  | 0 => (cells b c).filterMap fun ⟨j, l⟩ =>
      let v := tget b c F j l
      if max (tget b c F (j - 1) l) (tget b c F j (l - 1)) < v
      then some ((((v - 1) % 3).toNat, j, l), loF b c F j l) else none
  | _ => (cells b c).filterMap fun ⟨j, l⟩ =>
      let v := tget b c F j l
      if v < min (tget b c F (j + 1) l) (tget b c F j (l + 1))
      then some (((v % 3).toNat, j, l), hiF b c F j l) else none

/-- Prime cases: `p ∈ {13, 17, 19, 23, 29}`, or `p ≥ 31`, `p = 5P + s` (`s = 1..4`), `p = 2Q + 1`. -/
def primeCases : List (List Form) :=
  ([13, 17, 19, 23, 29] : List ℤ).map (fun P => [sub (vP b c) (cst b c P), sub (cst b c P) (vP b c)]) ++
  ([1, 2, 3, 4] : List ℤ).map fun s =>
    let e5 := sub (sub (vP b c) (smul 5 (vP5 b c))) (cst b c s)
    let e2 := sub (sub (vP b c) (smul 2 (vQ b c))) (one b c)
    [sub (cst b c 31) (vP b c), e5, smul (-1) e5, e2, smul (-1) e2]

/-- (B1): for each side, set and run, one of its possible contacts has slack `0`. -/
def disjB1 (F : Table) : List (List (List Form)) :=
  [0, 1].flatMap fun side => [0, 1, 2].flatMap fun t => (List.range (dim b c t)).map fun i =>
    ((possB b c F side).filter (fun u => runOf u.1 t == i)).map fun u => [u.2]

/-- (B2): for two endpoints `i < i'` of one set and contacts `u₁` of `i`, `u₂` of `i'` sharing the run of
a second set, another contact of `i` or `i'` has slack `0`. -/
def disjB2 (F : Table) : List (List (List Form)) :=
  [0, 1].flatMap fun side => [0, 1, 2].flatMap fun t =>
    let P := possB b c F side
    (List.range (dim b c t)).flatMap fun i => (List.range (dim b c t)).flatMap fun i' =>
      if i < i' then
        (P.filter fun u => runOf u.1 t == i).flatMap fun u₁ =>
          (P.filter fun u => runOf u.1 t == i').filterMap fun u₂ =>
            if [0, 1, 2].any (fun s => s != t && runOf u₁.1 s == runOf u₂.1 s) then
              some ((P.filter fun u => (runOf u.1 t == i || runOf u.1 t == i') && u.1 != u₁.1 &&
                u.1 != u₂.1).map fun u => [u.2])
            else none
      else []

/-- Alignment quantities of `B` and `C` (Lemma `w9-align`) for alignment `k` (only when `b = c`). -/
def diffsB (k : ℕ) : List Form :=
  ((List.range b).flatMap fun i =>
    [sub (sub (sub (addF (vS b c 1 i) (vS b c 2 k)) (vS b c 1 0)) (vS b c 2 ((i + k) % b)))
        (smul (((i + k) / b : ℕ) : ℤ) (vP b c)),
      sub (vL b c 1 i) (vL b c 2 ((i + k) % b))]).filter (fun f => f.any (· != 0))

/-- (B4) as two disjunctions per alignment. -/
def disjB4 : List (List (List Form)) :=
  if b == c then
    (List.range b).flatMap fun k =>
      let ds := (diffsB b c k).flatMap fun v => [[sub (one b c) v], [addF (one b c) v]]
      [[sub (one b c) (eF b c 1)] :: ds,
        [sub (cst b c 2) (eF b c 1)] :: [sub (one b c) (eF b c 0)] :: [sub (rF b c) (one b c)] :: ds]
  else []

/-- All disjunctions of part (b) for a table. -/
def disjB (F : Table) : List (List (List Form)) :=
  primeCases b c :: (disjB1 b c F ++ disjB2 b c F ++ disjB4 b c)

end Builders

end BridgePlan.Finite2.SysB
