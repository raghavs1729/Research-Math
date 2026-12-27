-- ===== DenseNum =====

/-!
# ENDPOINT (E6), I8: integer part of both dense ends with `h = k = 3` (TIPS "Both ends dense")

The pairing `t ↦ pair m s t` on `[0, m)` (an involution
without fixed endpoint collision), and the integer deductions for a strip outlier (`strip`) and for
external outliers (`rounded`, `outside`). `x, y, z` are the budgets `B_X, B_Y, B_Z`; `m, n, l` the
`D/3` of the pairs `XZ, XY, YZ`; `ex, ey, ez` the size excesses.
-/

namespace BridgePlan.HalfA.DenseNum


def pair (m s t : Int) := if t ≤ s then s-t else m+s-t

theorem inside {m s t : Int} (hs : 0 < s) (hu : s < m)
    (h : 0 ≤ t) (ht : t < m) : 0 ≤ pair m s t ∧ pair m s t < m := by
  unfold pair
  split <;> omega

theorem involution {m s t : Int}
    (h : 0 ≤ t) (ht : t < m) : pair m s (pair m s t) = t := by
  unfold pair
  split <;> split <;> omega

theorem endpoints {m s : Int} (hs : 0 < s) (hu : s < m) :
    pair m s 0 = pair m s m := by
  unfold pair
  split <;> split <;> omega

structure Data (m n l x y z ex ey ez : Int) : Prop where
  positive : 0 ≤ m ∧ 0 ≤ l ∧ l ≤ n
  budgets : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z
  costs : 0 ≤ ex ∧ 0 ≤ ey ∧ 0 ≤ ez
  odd : (m+n+l)%2 = 1
  xz : x+z = n+l-m+1-ey
  xy : x+y = m+l-n+1-ez
  zy : z+y = m+n-l+1-ex
  large : 2 ≤ m ∨ 2 ≤ n ∨ 2 ≤ l
  tiedXZ : ex = 0 → ez = 0 → 2 ≤ m
  tiedYZ : ey = 0 → ez = 0 → 2 ≤ l

variable {m n l x y z ex ey ez : Int}

theorem strip {s : Int} (d : Data m n l x y z ex ey ez)
    (hs : 0 < s) (hu : s < m) (loss : m ≤ x+z)
    (low : min l s + 1 ≤ y) (high : min l (m-s) + 1 ≤ y)
    (tight : m = 2*s → y = s+1 → n ≤ m ∧ s ≤ x) : False := by
  cases d
  have hm : m = 2*s := by omega
  have hy : y = s+1 := by omega
  have h := tight hm hy
  omega

theorem rounded {a b c d : Int} (charge : 2*(m+1)-a-b ≤ y)
    (loss : c+d ≤ y)
    (hx : a-c ≤ max 0 (m+1-n)) (hz : b-d ≤ max 0 (m+1-l)) :
    min (m+1) n + min (m+1) l ≤ 2*y := by omega

theorem outside (data : Data m n l x y z ex ey ez) (loss : m ≤ x+z)
    (rounding : min (m+1) n + min (m+1) l ≤ 2*y) : False := by
  rcases data with ⟨hp,hb,hc,ho,h1,h2,h3,hh,xz,yz⟩
  by_cases hl : m+1 ≤ l
  · have hx : ex = 0 := by omega
    have hz : ez = 0 := by omega
    have := xz hx hz
    omega
  have hn : n ≤ m := by omega
  have hm : m = 2 := by omega
  have hy : ey = 0 := by omega
  have hz : ez = 0 := by omega
  have := yz hy hz
  omega

end BridgePlan.HalfA.DenseNum
