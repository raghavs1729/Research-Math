import P.Bridge.HalfB.HalfAI

/-!
# Block `HalfB`: one notation for the normalized half-turn configuration

Conventions for the half-turn argument:

* `Config p`: three integer sets `S i ⊆ [0, L i]` with occupied endpoints `0, L i` ("ordinary
  coordinates" after a common change of step and independent translations), `L i < p`, and a forbidden
  lift `q : ℤ`: no `a + b + c ≡ q (mod p)` with `a ∈ S 0, b ∈ S 1, c ∈ S 2`.
* `x i = |S i|`, `r = p − Σ x`, `D i = L j + L k − p`, `E i = L i − x i − r`, `m i = D i − q`,
  `Qs = Σ L − p − q` (SEAM's `Q`; TAILPRICE/CONTAINED/HALFTURN's `Q = q + 1` is written `q + 1`).
* `H n i = (L i − S i) ∩ [0, n]` (high deficits through the window `n`), `h`, `t = max H`;
  `V n i = (L i − S i) ∩ [n + 1, Qs − n − 1]` (interior, SEAM's `J`); `d n i = |J| − |V j| − |V k|`
  (interior reflection slack); `P n i` = holes of `S i` in the low window `[0, n − m i]`.
  With these windows `[0, L i]` is partitioned into low window, interior and high window when
  `0 ≤ m i ≤ n` and `2n + 2 ≤ Qs`.
* `Config` is the first half's `LiftCfg` (copied in `HalfAI.lean`) with `sub` written as `⊆ Icc`;
  `LiftCfg.toConfig` converts. The link with the actual sides is the first half's `IsLiftOf`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

/-- The two other indices. -/
def j3 (i : Fin 3) : Fin 3 := i + 1
def k3 (i : Fin 3) : Fin 3 := i + 2

/-- A normalized half-turn configuration at the prime `p`. -/
structure Config (p : ℕ) where
  S : Fin 3 → Finset ℤ
  L : Fin 3 → ℤ
  q : ℤ
  sub : ∀ i, S i ⊆ Finset.Icc 0 (L i)
  zero_mem : ∀ i, (0 : ℤ) ∈ S i
  L_mem : ∀ i, L i ∈ S i
  L_lt : ∀ i, L i < p
  avoid : ∀ a ∈ S 0, ∀ b ∈ S 1, ∀ c ∈ S 2, ¬ ((p : ℤ) ∣ a + b + c - q)

namespace Config

variable {p : ℕ} (K : Config p)

def x (i : Fin 3) : ℤ := (K.S i).card
def r : ℤ := p - (K.x 0 + K.x 1 + K.x 2)
def D (i : Fin 3) : ℤ := K.L (j3 i) + K.L (k3 i) - p
def E (i : Fin 3) : ℤ := K.L i - K.x i - K.r
def m (i : Fin 3) : ℤ := K.D i - K.q
def Qs : ℤ := K.L 0 + K.L 1 + K.L 2 - p - K.q
def maxE : ℤ := max (K.E 0) (max (K.E 1) (K.E 2))
/-- `W = 1 + |q| + max |E|` (QUARTERTRANSFER, SEAM; not TIPS's `W`). -/
def W : ℤ := 1 + |K.q| + max |K.E 0| (max |K.E 1| |K.E 2|)

/-- Upper deficits `L i − S i`. -/
def dfc (i : Fin 3) : Finset ℤ := (K.S i).image (fun s => K.L i - s)
/-- High deficits through the window `n`. -/
def H (n : ℤ) (i : Fin 3) : Finset ℤ := (K.dfc i).filter (fun v => v ≤ n)
def h (n : ℤ) (i : Fin 3) : ℤ := (K.H n i).card
/-- `t = max H` (`H` contains `0` when `0 ≤ n`; `insert 0` only avoids a nonemptiness side condition). -/
def t (n : ℤ) (i : Fin 3) : ℤ := (insert 0 (K.H n i)).sup' (Finset.insert_nonempty _ _) id
/-- SEAM's interior `J = [n + 1, Qs − n − 1]`. -/
def J (n : ℤ) : Finset ℤ := Finset.Icc (n + 1) (K.Qs - n - 1)
def V (n : ℤ) (i : Fin 3) : Finset ℤ := (K.dfc i).filter (fun v => v ∈ K.J n)
/-- Interior reflection slack `d_i = |J| − |V_j| − |V_k|`. -/
def d (n : ℤ) (i : Fin 3) : ℤ := (K.J n).card - (K.V n (j3 i)).card - (K.V n (k3 i)).card
/-- Low holes of side `i` through `n − m i`. -/
def P (n : ℤ) (i : Fin 3) : ℤ := ((Finset.Icc 0 (n - K.m i)) \ K.S i).card

end Config

/-- The first half's lifted trio (`HalfA.LiftCfg`, copied in `HalfAI.lean`) as a `Config`. -/
def _root_.BridgePlan.HalfB.HalfAI.LiftCfg.toConfig {p : ℕ} (c : HalfAI.LiftCfg p) : Config p where
  S := c.S
  L := c.L
  q := c.q
  sub i x hx := Finset.mem_Icc.2 (c.sub i x hx)
  zero_mem := c.zero_mem
  L_mem := c.L_mem
  L_lt := c.L_lt
  avoid := c.avoid

end BridgePlan.HalfB
