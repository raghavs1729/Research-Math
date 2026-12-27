import P.Bridge.HalfA.Step

-- ===== EndpointSetup =====

/-!
# ENDPOINT: the setup bounds (ENDPOINT l.13–17; TIPS l.13–17)

For a lifted extremal failure with `r ≥ 10` and `W = max E`: `W ≥ 3`, `3 − W ≤ E_X ≤ W`, `0 ≤ D_X ≤ 2W − 3`,
`e_X ≥ 0`, `Σ e ≤ 6W`, `|4|X| − p| ≤ 40W`, `|2L_X − p| ≤ 40W`.
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ}

theorem E_le_maxE' (c : LiftCfg p) (i : Fin 3) : c.E i ≤ c.maxE := by
  unfold maxE
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem exists_maxE' (c : LiftCfg p) : ∃ X, c.E X = c.maxE := by
  unfold maxE
  rcases le_total (c.E 1) (c.E 2) with h | h
  · rcases le_total (c.E 0) (c.E 2) with h' | h'
    · exact ⟨2, by rw [max_eq_right h, max_eq_right h']⟩
    · exact ⟨0, by rw [max_eq_right h, max_eq_left h']⟩
  · rcases le_total (c.E 0) (c.E 1) with h' | h'
    · exact ⟨1, by rw [max_eq_left h, max_eq_right h']⟩
    · exact ⟨0, by rw [max_eq_left h, max_eq_left h']⟩

theorem p_eq (c : LiftCfg p) : (p : ℤ) = 4 * c.r + 9 + c.ee 0 + c.ee 1 + c.ee 2 := by
  unfold ee r; ring

end LiftCfg

/-- **The ENDPOINT setup** (TIPS l.13–17). -/
theorem endpoint_setup (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) {p : ℕ} [Fact p.Prime]
    {A B C : Finset (ZMod p)} (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C))
    (hr : 10 ≤ trioR A B C) :
    3 ≤ c.maxE ∧ (∀ i, 3 - c.maxE ≤ c.E i ∧ c.E i ≤ c.maxE) ∧ (∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * c.maxE - 3) ∧
      (∀ i, 0 ≤ c.ee i) ∧ c.ee 0 + c.ee 1 + c.ee 2 ≤ 6 * c.maxE ∧
      (∀ i, |4 * c.sz i - p| ≤ 40 * c.maxE) ∧ (∀ i, |2 * c.L i - p| ≤ 40 * c.maxE) := by
  have hD := c.D_nonneg_of_lift hdp hE hc
  have he := (odd_D_of_lift hE c hc (by omega)).2
  obtain ⟨i0, hi0⟩ := LiftCfg.exists_max c
  have h3 := lastHoleLift_proved hL3 p A B C c hE hc hr i0 hi0
  have hD2 := LiftCfg.D_ge_two (c := c) i0 h3
  have hE3 := LiftCfg.E_ge_three he hD2
  obtain ⟨X, hX⟩ := LiftCfg.exists_maxE' c
  have hEle := LiftCfg.E_le_maxE' c
  have hEl : ∀ i, 3 - c.maxE ≤ c.E i := by
    intro i
    have h1 := c.D_from_E (i + 1)
    have := hD (i + 1); have := he (i + 1)
    rw [LiftCfg.fin3_11, LiftCfg.fin3_12] at h1
    have := hEle (i + 2)
    omega
  have hDu : ∀ i, c.D i ≤ 2 * c.maxE - 3 := by
    intro i
    have h := c.D_from_E i; have := he i; have := hEle (i + 1); have := hEle (i + 2)
    omega
  have hsumD : c.D 0 + c.D 1 + c.D 2 = 2 * (c.E 0 + c.E 1 + c.E 2) - 9 - (c.ee 0 + c.ee 1 + c.ee 2) := by
    have h0 := c.D_from_E 0; have h1 := c.D_from_E 1; have h2 := c.D_from_E 2
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h0 h1 h2
    omega
  have hesum : c.ee 0 + c.ee 1 + c.ee 2 ≤ 6 * c.maxE := by
    have := hD 0; have := hD 1; have := hD 2; have := hEle 0; have := hEle 1; have := hEle 2
    omega
  have hpe := c.p_eq
  refine ⟨hE3, fun i => ⟨hEl i, hEle i⟩, fun i => ⟨hD i, hDu i⟩, he, hesum, fun i => ?_, fun i => ?_⟩
  · have hsz : c.sz i = c.r + 3 + c.ee i := by unfold LiftCfg.ee; ring
    have hei : c.ee i ≤ c.ee 0 + c.ee 1 + c.ee 2 := by
      have := he 0; have := he 1; have := he 2
      fin_cases i <;> simp <;> omega
    have := he i; have := he 0; have := he 1; have := he 2
    rw [abs_le]; constructor <;> omega
  · have hL : c.L i = c.sz i + c.r + c.E i := by unfold LiftCfg.E; ring
    have hsz : c.sz i = c.r + 3 + c.ee i := by unfold LiftCfg.ee; ring
    have hei : c.ee i ≤ c.ee 0 + c.ee 1 + c.ee 2 := by
      have := he 0; have := he 1; have := he 2
      fin_cases i <;> simp <;> omega
    have := he i; have := he 0; have := he 1; have := he 2; have := hEl i; have := hEle i
    rw [abs_le]; constructor <;> omega

-- ===== InteriorSlack =====

namespace LiftCfg

variable {p : ℕ} (c : LiftCfg p)

/-- Low reflection slack of the pair `(Y, Z)` in `[0, q]`. -/
def sigLo (Y Z : Fin 3) : ℤ := c.q + 1 - ((c.S Y).filter (· ≤ c.q)).card - ((c.S Z).filter (· ≤ c.q)).card

theorem sigLo12 : c.sigLo 1 2 = c.sigma0 := rfl

theorem rot_sigLo (i j : Fin 3) : c.rot.sigLo i j = c.sigLo (i + 1) (j + 1) := rfl

theorem rot_rot_rot_S (i : Fin 3) : c.rot.rot.rot.S i = c.S i := by
  show c.S (i + 1 + 1 + 1) = c.S i
  congr 1; fin_cases i <;> rfl

variable {c}

theorem holes_le (S : Finset ℤ) (a b : ℤ) (hab : a ≤ b + 1) : (holes S a b : ℤ) ≤ b - a + 1 := by
  unfold holes
  have := card_le_card (filter_subset (· ∉ S) (Icc a b))
  rw [Int.card_Icc] at this
  omega

/-- **Interior slack** (ENDPOINT l.22; TIPS (1)): for `0 ≤ q ≤ P`, the two reflection slacks of the pair
opposite `X = 0` total at most `D₁ + D₂ + 2 − E₀`. -/
theorem slack_sum0 (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) :
    c.sigLo 1 2 + c.sigHi 1 2 ≤ c.D 1 + c.D 2 + 2 - c.E 0 := by
  rw [sigLo12, sigHi12]
  have h := c.tips_one hD1 hD2
  have h1 := holes_le (c.S 1) (c.q - c.D 1) c.q (by omega)
  have h2 := holes_le (c.S 2) (c.q - c.D 2) c.q (by omega)
  linarith

theorem slack_sum (hD : ∀ i, 0 ≤ c.D i) (X : Fin 3) :
    c.sigLo (X + 1) (X + 2) + c.sigHi (X + 1) (X + 2) ≤ c.D (X + 1) + c.D (X + 2) + 2 - c.E X := by
  fin_cases X
  · exact slack_sum0 (hD 1) (hD 2)
  · have := slack_sum0 (c := c.rot) (by rw [rot_D]; exact hD _) (by rw [rot_D]; exact hD _)
    rw [rot_sigLo, rot_sigHi, rot_D, rot_D, rot_E] at this
    exact this
  · have := slack_sum0 (c := c.rot.rot) (by rw [rot_D, rot_D]; exact hD _) (by rw [rot_D, rot_D]; exact hD _)
    rw [rot_sigLo, rot_sigLo, rot_sigHi, rot_sigHi, rot_D, rot_D, rot_D, rot_D, rot_E, rot_E] at this
    exact this

theorem avoid_two {Y Z : Fin 3} (hYZ : Y ≠ Z) {y z : ℤ} (hy : y ∈ c.S Y) (hz : z ∈ c.S Z) : y + z ≠ c.q := by
  intro h
  have h0 : ∀ x0 ∈ c.S 0, ∀ x1 ∈ c.S 1, ∀ x2 ∈ c.S 2, x0 + x1 + x2 = c.q → False := fun x0 h0 x1 h1 x2 h2 he =>
    c.avoid x0 h0 x1 h1 x2 h2 (by rw [he, sub_self]; exact dvd_zero _)
  fin_cases Y <;> fin_cases Z
  all_goals first
    | exact absurd rfl hYZ
    | exact h0 0 (c.zero_mem 0) y hy z hz (by simp at h ⊢; omega)
    | exact h0 0 (c.zero_mem 0) z hz y hy (by simp at h ⊢; omega)
    | exact h0 y hy 0 (c.zero_mem 1) z hz (by simp at h ⊢; omega)
    | exact h0 z hz 0 (c.zero_mem 1) y hy (by simp at h ⊢; omega)
    | exact h0 y hy z hz 0 (c.zero_mem 2) (by simp at h ⊢; omega)
    | exact h0 z hz y hy 0 (c.zero_mem 2) (by simp at h ⊢; omega)

theorem sigLo_nonneg (hq : 0 ≤ c.q) {Y Z : Fin 3} (hYZ : Y ≠ Z) : 0 ≤ c.sigLo Y Z := by
  have := disj_count (c.S Y) (c.S Z) c.q hq (fun y hy => (c.sub Y y hy).1) (fun z hz => (c.sub Z z hz).1)
    (fun y hy z hz => avoid_two hYZ hy hz)
  unfold sigLo; omega

end LiftCfg

end BridgePlan.HalfA
