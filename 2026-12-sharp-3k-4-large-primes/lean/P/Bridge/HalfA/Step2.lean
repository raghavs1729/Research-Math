import P.Bridge.HalfA.Endpoint2
import P.Bridge.HalfA.Classes

-- ===== CommonStep =====

/-!
# ENDPOINT (E2), interior: one step `g ≤ 10` for all three sides (ENDPOINT l.31–33, TIPS (3))

Choose `X` with `E_X = W` and, by TIPS (2), a list `S = chS Z D` with `2|S| ≥ W`. The shifts of `S` give,
on the two sides `≠ Z`, a common `g ≤ 10` with window costs `≤ 1326 W` for `jg`, `0 ≤ j ≤ 2W`
(`interior_step`, slack `≤ 5W`); EXCHANGE (`exchange_int`) transfers them to `Z` with a factor `2`.
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

theorem fin3_cover (X U Z T : Fin 3) (h1 : X ≠ U) (h2 : X ≠ Z) (h3 : U ≠ Z) : T = X ∨ T = U ∨ T = Z := by
  revert T Z U X; decide

theorem chS_rot (Z : Fin 3) (D : ℤ) : c.rot.chS Z D = c.chS (Z + 1) D := rfl

theorem sigLo_comm (Y Z : Fin 3) : c.sigLo Y Z = c.sigLo Z Y := by unfold sigLo; ring
theorem sigHi_comm (Y Z : Fin 3) : c.sigHi Y Z = c.sigHi Z Y := by unfold sigHi; ring

/-- TIPS (2) for every side. -/
theorem charge_two (hD : ∀ i, 0 ≤ c.D i ∧ 2 * c.D i < c.q ∧ 2 * c.D i < c.q') (hq : c.D 0 + c.D 1 + c.D 2 < c.q)
    (hq' : c.D 0 + c.D 1 + c.D 2 < c.q') (X : Fin 3) :
    c.E X ≤ ((c.chS (X + 2) (c.D (X + 1))).card : ℤ) + (c.chS (X + 1) (c.D (X + 2))).card := by
  have h0 := hD 0; have h1 := hD 1; have h2 := hD 2
  fin_cases X
  · exact c.charge_two0 h1.1 h2.1 (by omega) (by omega)
  · have := c.rot.charge_two0 (by rw [rot_D]; exact h2.1) (by rw [rot_D]; exact h0.1)
      (by rw [rot_D, rot_D]; exact (by omega : c.D 2 + c.D 0 < c.q))
      (by rw [rot_D, rot_D, rot_q']; exact (by omega : c.D 2 + c.D 0 < c.q'))
    simp only [rot_E, rot_D, chS_rot] at this
    exact this
  · have := c.rot.rot.charge_two0 (by rw [rot_D, rot_D]; exact h0.1) (by rw [rot_D, rot_D]; exact h1.1)
      (by rw [rot_D, rot_D, rot_D, rot_D]; exact (by omega : c.D 0 + c.D 1 < c.q))
      (by rw [rot_D, rot_D, rot_D, rot_D, rot_q', rot_q']; exact (by omega : c.D 0 + c.D 1 < c.q'))
    simp only [rot_E, rot_D, chS_rot] at this
    exact this

/-- Two sides from one large list. -/
theorem step_two_sides (hq0 : 0 ≤ c.q) (hq'0 : 0 ≤ c.q') {T U Z : Fin 3} (hTU : T ≠ U) (hTZ : T ≠ Z)
    (hUZ : U ≠ Z) {D W : ℤ} (hD0 : 0 ≤ D) (hW3 : 3 ≤ W) (hDW : D ≤ 2 * W)
    (hcovT : c.L T - c.q' ≤ c.q + 1) (hcovU : c.L U - c.q' ≤ c.q + 1)
    (hS : W ≤ 2 * ((c.chS Z D).card : ℤ)) (hsig : c.sigLo T U + c.sigHi T U ≤ 5 * W) :
    ∃ g : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ ∀ j : ℤ, 0 ≤ j → j ≤ 2 * W →
      (Blocks.wcost (c.S T) (j * g) : ℤ) ≤ 1326 * W ∧ (Blocks.wcost (c.S U) (j * g) : ℤ) ≤ 1326 * W := by
  have hk2 : (2 : ℤ) ≤ (c.chS Z D).card := by omega
  have hS2 : 2 ≤ (c.chS Z D).card := by exact_mod_cast hk2
  set k := ((c.chS Z D).card : ℤ)
  obtain ⟨g, hg1, hg10, hcost⟩ := c.interior_step hq0 hq'0 hTU hTZ hUZ hD0 (by omega : (1 : ℤ) ≤ W) hDW hcovT
    hcovU hS2 (by omega)
  have hlo := c.sigLo_nonneg hq0 hTU
  have hhi := c.sigHi_nonneg hq'0 hTU
  refine ⟨g, hg1, hg10, fun j hj0 hj => ?_⟩
  obtain ⟨a, b⟩ := hcost j hj0
  have hk1 : 0 < k - 1 := by omega
  have hdiv : j / (k - 1) ≤ 12 := Int.ediv_le_of_le_mul hk1 (by omega)
  have hdiv0 : 0 ≤ j / (k - 1) := Int.ediv_nonneg hj0 hk1.le
  have hB : 2 * c.sigLo T U + 2 * c.sigHi T U + 8 * D ≤ 26 * W := by omega
  have hB0 : 0 ≤ 2 * c.sigLo T U + 2 * c.sigHi T U + 8 * D := by omega
  constructor
  · calc (Blocks.wcost (c.S T) (j * g) : ℤ) ≤ (39 + j / (k - 1)) * (2 * c.sigLo T U + 2 * c.sigHi T U + 8 * D) := a
      _ ≤ 51 * (26 * W) := by apply mul_le_mul (by omega) hB hB0 (by norm_num)
      _ = 1326 * W := by ring
  · calc (Blocks.wcost (c.S U) (j * g) : ℤ) ≤ (39 + j / (k - 1)) * (2 * c.sigLo T U + 2 * c.sigHi T U + 8 * D) := b
      _ ≤ 51 * (26 * W) := by apply mul_le_mul (by omega) hB hB0 (by norm_num)
      _ = 1326 * W := by ring

/-- **One step for all three sides** (ENDPOINT (E2), interior). -/
theorem common_step (hEx : ExchangeStmt) [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) (hW3 : 3 ≤ c.maxE) (hEl : ∀ i, 3 - c.maxE ≤ c.E i)
    (hDb : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * c.maxE - 3) (he : ∀ i, 0 ≤ c.ee i)
    (hsz : ∀ i, |4 * c.sz i - p| ≤ 40 * c.maxE) (hL : ∀ i, |2 * c.L i - p| ≤ 40 * c.maxE)
    (hq : 6000 * c.maxE < c.q) (hq' : 6000 * c.maxE < c.q') (hqp : c.q < p) :
    ∃ g : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ ∀ T : Fin 3, ∀ j : ℤ, 0 ≤ j → j ≤ 2 * c.maxE →
      (Blocks.wcost (c.S T) (j * g) : ℤ) ≤ 2652 * c.maxE := by
  set W := c.maxE with hWdef
  obtain ⟨X, hX⟩ := c.exists_maxE'
  have hD0 := hDb 0; have hD1 := hDb 1; have hD2 := hDb 2
  have hch := c.charge_two (fun i => ⟨(hDb i).1, by have := hDb i; omega, by have := hDb i; omega⟩)
    (by omega) (by omega) X
  rw [hX] at hch
  -- slack of the pairs
  have ss : ∀ Z' : Fin 3, c.sigLo (Z' + 1) (Z' + 2) + c.sigHi (Z' + 1) (Z' + 2) ≤ 5 * W := fun Z' => by
    have := c.slack_sum (fun i => (hDb i).1) Z'
    have := hDb (Z' + 1); have := hDb (Z' + 2); have := hEl Z'
    omega
  have sl : ∀ Y : Fin 3, Y ≠ X → c.sigLo X Y + c.sigHi X Y ≤ 5 * W := by
    intro Y hYX
    fin_cases X <;> fin_cases Y
    all_goals first
      | exact absurd rfl hYX
      | exact ss 0 | exact ss 1 | exact ss 2
      | (rw [sigLo_comm, sigHi_comm]; first | exact ss 0 | exact ss 1 | exact ss 2)
  -- a list with `2|S| ≥ W`
  obtain ⟨U, Z, D, hXU, hXZ, hUZ, hD0, hDW, hS⟩ : ∃ U Z : Fin 3, ∃ D : ℤ, X ≠ U ∧ X ≠ Z ∧ U ≠ Z ∧ 0 ≤ D ∧
      D ≤ 2 * W ∧ W ≤ 2 * ((c.chS Z D).card : ℤ) := by
    have d1 := hDb (X + 1); have d2 := hDb (X + 2)
    have n1 : X ≠ X + 1 := by fin_cases X <;> decide
    have n2 : X ≠ X + 2 := by fin_cases X <;> decide
    have n12 : X + 1 ≠ X + 2 := by fin_cases X <;> decide
    by_cases hcase : ((c.chS (X + 1) (c.D (X + 2))).card : ℤ) ≤ (c.chS (X + 2) (c.D (X + 1))).card
    · exact ⟨X + 1, X + 2, c.D (X + 1), n1, n2, n12, d1.1, by omega, by omega⟩
    · exact ⟨X + 2, X + 1, c.D (X + 2), n2, n1, n12.symm, d2.1, by omega, by omega⟩
  have hq0 : 0 ≤ c.q := by omega
  have hq'0 : 0 ≤ c.q' := by omega
  have hcov : ∀ T, c.L T - c.q' ≤ c.q + 1 := fun T => by rw [c.margin_le T]; have := hDb T; omega
  obtain ⟨g, hg1, hg10, hcost⟩ := c.step_two_sides hq0 hq'0 hXU hXZ hUZ hD0 hW3 hDW (hcov X) (hcov U) hS
    (sl U hXU.symm)
  refine ⟨g, hg1, hg10, fun T j hj0 hj => ?_⟩
  obtain ⟨cX, cU⟩ := hcost j hj0 hj
  -- the third side by EXCHANGE
  have cZ : (Blocks.wcost (c.S Z) (j * g) : ℤ) ≤ 2652 * W := by
    have hszX := hsz X; have hLX := hL X; have hLZ := hL Z
    rw [abs_le] at hszX hLX hLZ
    have hs0 : 0 ≤ j * g := by positivity
    have hjg : j * g ≤ 20 * W := by nlinarith
    have hadj : Blocks.wcost (c.S X) (j * g) < (c.S X).card := by
      have : (Blocks.wcost (c.S X) (j * g) : ℤ) < (c.S X).card := by
        have : c.sz X = (c.S X).card := rfl
        omega
      exact_mod_cast this
    have := c.exchange_int hEx hE hc hXZ (he X) hs0 (by omega) (by omega) hadj
    rw [wcost_V, wcost_V] at this
    linarith
  rcases fin3_cover X U Z T hXU hXZ hUZ with h | h | h <;> subst h <;> omega

end LiftCfg

end BridgePlan.HalfA
