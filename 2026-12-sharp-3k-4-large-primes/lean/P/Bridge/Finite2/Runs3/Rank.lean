import P.Bridge.Finite2.Runs3.Firsts
import P.Bridge.Finite2.Runs3.ContactTable

/-!
# The rank condition (Lemmas `w9-sep`, `w9-rank`)

For a gap table `F = F[X, Y; W]` of period `γ` (lifts `RW`, `RX`, `RY`) and an integer vector `d ≠ 0` whose
mixed differences `H_d(F(j,l)) - H_d(F(j,0)) - H_d(F(0,l)) + H_d(F(0,0))` vanish, `H_d ∘ F = u_j + v_l`
and `f(x) = p u_j - D x̃`, `g(y) = p v_l - D ỹ` is an additive height on `(X, Y)` (`height_additive`).
`RigidH` (`rigid_rational`) makes it constant; `rank_contra` derives a contradiction
when `D ≠ 0` and `|D| < p`, or `D ≠ 0` and a run of `Y` has two elements, or `D = 0` and every residue
modulo `γ` is a value of `F`.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- `rigid_rational` (2.1(i)), as a named input. -/
def RigidH : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → 1 ≤ trioR A B C →
    ∀ f g : ZMod p → ℚ,
      (∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, x + y = x' + y' → f x + g y = f x' + g y') →
      (∀ x ∈ B, ∀ x' ∈ B, f x = f x') ∧ (∀ y ∈ C, ∀ y' ∈ C, g y = g y')

/-- `H_d(n) = Σ_{0 ≤ i < n} d_{i mod γ}` (extended to all `n`). -/
def Hd (γ : ℕ) (d : List ℤ) (n : ℤ) : ℤ :=
  ∑ k ∈ range γ, d.getD k 0 * ((n - k - 1) / γ + 1)

/-- `D = Σ d_k`. -/
def Dsum (γ : ℕ) (d : List ℤ) : ℤ := ∑ k ∈ range γ, d.getD k 0

theorem Hd_add_mul {γ : ℕ} (hγ : 0 < γ) (d : List ℤ) (n q : ℤ) :
    Hd γ d (n + γ * q) = Hd γ d n + Dsum γ d * q := by
  unfold Hd Dsum
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hγ' : (γ : ℤ) ≠ 0 := by exact_mod_cast hγ.ne'
  rw [show n + γ * q - k - 1 = (n - k - 1) + q * γ by ring, Int.add_mul_ediv_right _ _ hγ']
  ring

theorem Hd_succ {γ : ℕ} (hγ : 0 < γ) (d : List ℤ) (k : ℕ) (hk : k < γ) :
    Hd γ d ((k : ℤ) + 1) - Hd γ d k = d.getD k 0 := by
  unfold Hd
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · have h1 : ((k : ℤ) + 1 - k - 1) / γ = 0 := by simp
    have h2 : ((k : ℤ) - k - 1) / γ = -1 := by
      rw [show (k : ℤ) - k - 1 = -1 by ring]
      have h1γ : (1 : ℤ) ≤ γ := by exact_mod_cast hγ
      exact Int.ediv_eq_neg_one_of_neg_of_le (by norm_num) (by omega)
    rw [h1, h2]; ring
  · intro i hi hik
    rw [mem_range] at hi
    have hγ' : (0 : ℤ) < γ := by exact_mod_cast hγ
    rcases lt_or_gt_of_ne hik with h | h
    · have e1 : ((k : ℤ) + 1 - i - 1) / γ = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      have e2 : ((k : ℤ) - i - 1) / γ = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [e1, e2]; ring
    · have e1 : ((k : ℤ) + 1 - i - 1) / γ = -1 := Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)
      have e2 : ((k : ℤ) - i - 1) / γ = -1 := Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)
      rw [e1, e2]; ring
  · intro h; exact absurd (mem_range.2 hk) h

theorem RunLift.exists_lift {U : Finset (ZMod p)} {k : ℕ} (R : RunLift U k) {x : ZMod p} (hx : x ∈ U) :
    ∃ n j : ℤ, (n : ZMod p) = x ∧ R.S j ≤ n ∧ n < R.S j + R.L j := by
  obtain ⟨n, -, -, rfl⟩ := exists_rep (p := p) 0 x
  obtain ⟨j, h1, h2⟩ := (R.mem n).1 hx
  exact ⟨n, j, rfl, h1, h2⟩

theorem RunLift.ipos_add_mul {U : Finset (ZMod p)} {k : ℕ} (R : RunLift U k) (hk : 0 < k) (n q : ℤ) :
    R.ipos hk (n + p * q) = R.ipos hk n + k * q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [show n + p * (q + 1) = n + p * q + p by ring, R.ipos_add_p, ih]; ring
  | pred q ih =>
    have := R.ipos_add_p hk (n + p * (-q - 1))
    rw [show n + p * (-q - 1) + p = n + p * -q by ring, ih] at this; linarith

section Height

variable {W X Y : Finset (ZMod p)} {γ α β : ℕ} (RW : RunLift W γ) (RX : RunLift X α)
  (RY : RunLift Y β) (hγ : 0 < γ) (d : List ℤ)

theorem gtab_mul_left (j l q : ℤ) : gtab RW RX RY hγ (j + α * q) l = gtab RW RX RY hγ j l + γ * q := by
  unfold gtab; rw [RX.perS_mul, show RX.S j + p * q + RY.S l = RX.S j + RY.S l + p * q by ring,
    RW.ipos_add_mul]

theorem gtab_mul_right (j l q : ℤ) : gtab RW RX RY hγ j (l + β * q) = gtab RW RX RY hγ j l + γ * q := by
  unfold gtab; rw [RY.perS_mul, ← add_assoc, RW.ipos_add_mul]

/-- `u_j`. -/
noncomputable def uF (j : ℤ) : ℤ := Hd γ d (gtab RW RX RY hγ j 0)
/-- `v_l`. -/
noncomputable def vF (l : ℤ) : ℤ := Hd γ d (gtab RW RX RY hγ 0 l) - Hd γ d (gtab RW RX RY hγ 0 0)

/-- **Separability** (Lemma `w9-sep`). -/
theorem sep (hα : 0 < α) (hβ : 0 < β)
    (hmix : ∀ j : ℕ, j < α → ∀ l : ℕ, l < β →
      Hd γ d (gtab RW RX RY hγ j l) = Hd γ d (gtab RW RX RY hγ j 0) + Hd γ d (gtab RW RX RY hγ 0 l) -
        Hd γ d (gtab RW RX RY hγ 0 0)) (j l : ℤ) :
    Hd γ d (gtab RW RX RY hγ j l) = uF RW RX RY hγ d j + vF RW RX RY hγ d l := by
  obtain ⟨j₀, hj₀, q, rfl⟩ := reduce_idx hα j
  obtain ⟨l₀, hl₀, q', rfl⟩ := reduce_idx hβ l
  unfold uF vF
  have e1 := gtab_mul_left RW RX RY hγ (j₀ : ℤ) (l₀ + β * q') q
  have e2 := gtab_mul_right RW RX RY hγ (j₀ : ℤ) l₀ q'
  have e3 := gtab_mul_left RW RX RY hγ (j₀ : ℤ) 0 q
  have e4 := gtab_mul_right RW RX RY hγ 0 l₀ q'
  rw [e1, e2, e3, e4, Hd_add_mul hγ, Hd_add_mul hγ, Hd_add_mul hγ, Hd_add_mul hγ, hmix j₀ hj₀ l₀ hl₀]
  ring

theorem uF_mul (j q : ℤ) : uF RW RX RY hγ d (j + α * q) = uF RW RX RY hγ d j + Dsum γ d * q := by
  unfold uF; rw [gtab_mul_left, Hd_add_mul hγ]

theorem vF_mul (l q : ℤ) : vF RW RX RY hγ d (l + β * q) = vF RW RX RY hγ d l + Dsum γ d * q := by
  unfold vF; rw [gtab_mul_right, Hd_add_mul hγ]; ring

/-- The value of a height at an integer `n` of run `j`. -/
theorem lift_shift {U : Finset (ZMod p)} {k : ℕ} (R : RunLift U k) {n n' j j' : ℤ}
    (hc : (n : ZMod p) = (n' : ZMod p)) (h1 : R.S j ≤ n) (h2 : n < R.S j + R.L j) (h1' : R.S j' ≤ n')
    (h2' : n' < R.S j' + R.L j') : ∃ q : ℤ, n' = n + p * q ∧ j' = j + k * q := by
  obtain ⟨q, hq⟩ := dvd_of_cast_eq hc.symm
  refine ⟨q, hq, R.run_unique ⟨h1', h2'⟩ ⟨?_, ?_⟩⟩ <;> rw [R.perS_mul] <;>
    (try rw [R.perL_mul]) <;> omega

end Height

end BridgePlan.Finite2
