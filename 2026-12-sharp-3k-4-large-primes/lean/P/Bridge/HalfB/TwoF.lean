import P.Bridge.HalfB.TwoE

/-!
# Block `HalfB`: Lemma w8b-twosides, case `q > 0` assembled; case `q < 0`, setup

* `case_qpos`: (w8b-oC) gives `Σσ ≤ 1`; cases (i) and (ii).
* `qneg_facts`: for `q < 0`, `r_V = 0`, `q ∈ {−1, −2}`, `ΣP ≤ 1`, and (w8b-oD)
  `h_j + h_k − 2h_V ≤ 2 + q − ΣP − β'_V − θ_V ≤ 1`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

theorem sg_nonneg' (hq : 0 ≤ K.q) (V : Fin 3) : 0 ≤ K.sg V := by
  have := K.card_JJ_sub_j hq (j3 V)
  rw [show k3 (j3 V) = V from by fin_cases V <;> rfl] at this
  rw [← this]; positivity

/-- **Lemma w8b-twosides, case `q > 0`**. -/
theorem case_qpos {n : ℤ} (hc : K.CutHyp n) (hq1 : 1 ≤ K.q)
    (hbet : ∀ V, 0 ≤ K.bet n V) (hlam : ∀ V, 0 ≤ K.lam n V) (hDodd : ∃ V, 1 ≤ K.D V)
    (hF3 : ∃ V, 3 ≤ (K.FF n V).card) : False := by
  have hq : 0 ≤ K.q := by omega
  have hoC := K.oC hc hc.D_nn
  have th0 := fun V => th_nonneg (K := K) hc.n_nn V
  have pp0 := fun V => Pp_nonneg (K := K) n V
  have u0 := fun V => K.uu'_nonneg V
  have sg0 := fun V => K.sg_nonneg' hq V
  have := hbet 0; have := hbet 1; have := hbet 2; have := hlam 0; have := hlam 1; have := hlam 2
  have := th0 0; have := th0 1; have := th0 2; have := pp0 0; have := pp0 1; have := pp0 2
  have := u0 0; have := u0 1; have := u0 2
  have := sg0 0; have := sg0 1; have := sg0 2
  have hle : K.sg 0 + K.sg 1 + K.sg 2 ≤ 1 := by linarith
  rcases (show (K.sg 0 = 0 ∧ K.sg 1 = 0 ∧ K.sg 2 = 0) ∨ (K.sg 0 = 1 ∧ K.sg 1 = 0 ∧ K.sg 2 = 0) ∨
      (K.sg 0 = 0 ∧ K.sg 1 = 1 ∧ K.sg 2 = 0) ∨ (K.sg 0 = 0 ∧ K.sg 1 = 0 ∧ K.sg 2 = 1) by omega) with
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact K.case_i hc hq1 (fun V => by fin_cases V <;> assumption) hbet hlam hDodd hF3
  · exact K.case_ii hc hq1 (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide) b c a hbet hlam hF3
  · exact K.case_ii hc hq1 (X := 0) (Y := 2) (Z := 1) (by decide) (by decide) (by decide) a c b hbet hlam hF3
  · exact K.case_ii hc hq1 (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide) a b c hbet hlam hF3

/-- **Case `q < 0`**: the budget and (w8b-oD). -/
theorem qneg_facts {n : ℤ} (hw : K.Window n) (hn : 0 ≤ n) (hq : K.q < 0) (hD : ∀ V, 0 ≤ K.D V)
    (hbet : ∀ V, 0 ≤ K.bet n V) (hlam : ∀ V, 0 ≤ K.lam n V) :
    (K.q = -1 ∨ K.q = -2) ∧ K.Ptot n ≤ 1 ∧ (K.q = -2 → K.Ptot n = 0) ∧
    (∀ V, K.rr V = 0) ∧
    (K.bet n 0 + K.th n 0 + K.lam n 0) + (K.bet n 1 + K.th n 1 + K.lam n 1) +
      (K.bet n 2 + K.th n 2 + K.lam n 2) + 3 * K.Ptot n = 6 + 3 * K.q ∧
    (∀ V, K.h n (j3 V) + K.h n (k3 V) - 2 * K.h n V ≤ 2 + K.q - K.Ptot n - K.bet n V - K.th n V) := by
  have hr0 : ∀ V, K.rr V = 0 := by
    intro V; unfold rr
    have hm : 1 ≤ K.m V := by have := hD V; simp only [m]; omega
    rw [card_eq_zero.2]; · simp
    rw [filter_eq_empty_iff]; intro x hx
    have := (mem_Icc.1 (K.sub V hx)).1; omega
  have hB := oB hw
  rw [hr0 0, hr0 1, hr0 2] at hB
  have th0 := fun V => th_nonneg (K := K) hn V
  have hP0 : ∀ V, 0 ≤ K.P n V := fun V => by unfold P; positivity
  have := hbet 0; have := hbet 1; have := hbet 2; have := hlam 0; have := hlam 1; have := hlam 2
  have := th0 0; have := th0 1; have := th0 2
  have hPt : 0 ≤ K.Ptot n := by unfold Ptot; linarith [hP0 0, hP0 1, hP0 2]
  refine ⟨by omega, by omega, fun h2 => by omega, hr0, by linarith, fun V => ?_⟩
  -- (w8b-oD): `|F_V| ≤ P_V + m_V` and (w8b-oA)
  have hl := hlam V; unfold lam at hl; rw [hr0 V] at hl
  have hA := oA hw V
  have hm : K.m V = K.D V - K.q := rfl
  unfold th; linarith

end BridgePlan.HalfB.Config
