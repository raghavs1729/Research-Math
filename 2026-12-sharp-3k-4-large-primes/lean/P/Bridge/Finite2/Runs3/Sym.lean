import P.Bridge.Finite2.Runs3.Gap

/-!
# Gap tables of shifted, transposed and reflected lifts (Lemmas `w9-table`(d), `w9-reflect`)

* `gtab_shift`: shifting the lifts of `B`, `C` by `s, t` and of `W` by `m` gives `F(j + s, l + t) - m`;
* `gtab_swap`: exchanging `B` and `C` transposes the table;
* `gtab_neg`: the lifts of `-W, -B, -C` give `1 - F(-j, -l)`.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem RunLift.ipos_shift {U : Finset (ZMod p)} {k : ℕ} (R : RunLift U k) (hk : 0 < k) (m n : ℤ) :
    (R.shift m).ipos hk n = R.ipos hk n - m := by
  obtain ⟨h1, h2⟩ := R.ipos_spec hk n
  apply (R.shift m).ipos_eq hk
  · show R.S (R.ipos hk n - m - 1 + m) ≤ n
    rw [show R.ipos hk n - m - 1 + m = R.ipos hk n - 1 by ring]; exact h1
  · show n < R.S (R.ipos hk n - m + m)
    rw [show R.ipos hk n - m + m = R.ipos hk n by ring]; exact h2

section

variable {W X Y : Finset (ZMod p)} {γ α β : ℕ} (RW : RunLift W γ) (RX : RunLift X α)
  (RY : RunLift Y β) (hγ : 0 < γ)

theorem gtab_shift (m s t j l : ℤ) :
    gtab (RW.shift m) (RX.shift s) (RY.shift t) hγ j l = gtab RW RX RY hγ (j + s) (l + t) - m := by
  unfold gtab
  rw [RW.ipos_shift]; rfl

theorem gtab_swap (j l : ℤ) : gtab RW RY RX hγ j l = gtab RW RX RY hγ l j := by
  unfold gtab; rw [add_comm]

theorem gtab_neg (hav : ∀ x ∈ X, ∀ y ∈ Y, x + y ∉ W) (j l : ℤ) :
    gtab RW.neg RX.neg RY.neg hγ j l = 1 - gtab RW RX RY hγ (-j) (-l) := by
  have hlo := gtab_lo RW RX RY hγ hav (-j) (-l)
  have hhi := gtab_hi RW RX RY hγ hav (-j) (-l)
  have hx := RX.pos (-j); have hy := RY.pos (-l)
  set v := gtab RW RX RY hγ (-j) (-l)
  unfold gtab
  apply RW.neg.ipos_eq hγ
  · show -(RW.S (-(1 - v - 1)) + RW.L (-(1 - v - 1)) - 1) ≤
      -(RX.S (-j) + RX.L (-j) - 1) + -(RY.S (-l) + RY.L (-l) - 1)
    rw [show -(1 - v - 1) = v by ring]
    have := RW.pos v
    omega
  · show -(RX.S (-j) + RX.L (-j) - 1) + -(RY.S (-l) + RY.L (-l) - 1) <
      -(RW.S (-(1 - v)) + RW.L (-(1 - v)) - 1)
    rw [show -(1 - v) = v - 1 by ring]
    omega

end

end BridgePlan.Finite2
