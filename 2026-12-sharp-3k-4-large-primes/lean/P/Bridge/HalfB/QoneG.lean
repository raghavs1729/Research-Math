import P.Bridge.HalfB.QoneF
import P.Bridge.HalfB.NoShort
import P.Bridge.HalfB.Endgame

/-!
# Block `HalfB`: **`QoneFinite`** (Lemma w8b-qone)

w8b-s4.tex, Lemma w8b-qone, on a clean exact cut with error constant `k = 1024` and `r ≥ 10`:
* `qcut_of`: the facts `QCut` from `CleanCut 1024` and `q = 1` (`p ≥ 1024²` as `N ≥ 1024 W ≥ 1024`).
* `qone_false`: Steps 1–2 (`j_X ≤ 1`), then `Δ = {A, B, C}`: Step 3 (i) (admissible failure: SEAM on
  `T''`), (ii) (solved), (iii) (not admissible: `Y'' = Z''`, `j_Y = 0`, `j_Z = 1`) and Step 4.
* `qoneFinite : QoneFinite`.
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Qone

variable {p : ℕ} [Fact p.Prime]

/-- The facts of a clean cut used at `q = 1`. -/
theorem qcut_of {c : HalfAI.LiftCfg p} {N : ℤ} (hcut : CleanCut 1024 c.toConfig N) (hq : c.q = 1) :
    QCut c.toConfig N := by
  have hf := cutFacts (by norm_num) hcut
  obtain ⟨hN, hkN, hW, -, -, hfull⟩ := hcut
  have hW1 : 1 ≤ c.toConfig.W := by
    unfold Config.W
    have := abs_nonneg c.toConfig.q
    have := le_max_left |c.toConfig.E 0| (max |c.toConfig.E 1| |c.toConfig.E 2|)
    have := abs_nonneg (c.toConfig.E 0)
    linarith
  have hN1 : 1024 ≤ N := by push_cast at hW; linarith
  have hp : (1048576 : ℤ) ≤ p := by push_cast at hkN; nlinarith
  refine ⟨by exact_mod_cast (show (1000000 : ℤ) ≤ p by omega), hN, by push_cast at hkN; linarith,
    hf.L_lo, hf.L_hi,
    fun i x hx hh => hf.core i x hx (by unfold Hi; have kL : c.toConfig.L i = c.L i := rfl; omega),
    fun i x h1 h2 => ?_, hq,
    by omega, fun i x h1 h2 => ?_⟩
  · apply hfull i x
    · push_cast at hkN ⊢; omega
    · push_cast at hkN ⊢; omega
  · apply hfull i x
    · push_cast; omega
    · push_cast at hkN ⊢; omega

variable {A B C : Finset (ZMod p)} {c : HalfAI.LiftCfg p} {N : ℤ}

/-- **Lemma w8b-qone** at a fixed prime. -/
theorem qone_false [PlanHyps] (h : Extremal A B C) (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C))
    (hcut : CleanCut 1024 c.toConfig N) (hnp : ∀ g ≥ 1, ¬ CommonProg c.toConfig N g)
    (hq : c.q = 1) : False := by
  have hQ := qcut_of hcut hq
  have hf := cutFacts (by norm_num) hcut
  have hns := noshort h hr c hl (by norm_num) hcut (by rw [hq]) hnp
  have hlp : ∀ i, lp c.toConfig i ≤ 3 := fun i => step2 h hr hl hf hQ i
  obtain ⟨d, hd, t, -, ht⟩ := lift_data hl hq
  by_cases hadm : Admissible (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
    (ZS c.toConfig N d t allT 2)
  · by_cases hsol : Solved (trioR (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
        (ZS c.toConfig N d t allT 2)) (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
        (ZS c.toConfig N d t allT 2)
    · exact step3ii h hr hl hf hQ hlp hd t hsol
    · exact step3i h hr hl hQ hlp hd ht hadm hsol
  · obtain ⟨Y, Z, hYZ, hS, lY, lZ⟩ := step3iii h hr hl hQ hlp hd ht hadm
    obtain ⟨X, hXY, hXZ⟩ : ∃ X : Fin 3, X ≠ Y ∧ X ≠ Z := by
      fin_cases Y <;> fin_cases Z <;> simp at hYZ
      all_goals first
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    exact step4_cfg h hr hl hf hQ hlp hns hXY hYZ hXZ hS lY lZ

end BridgePlan.HalfB.Qone

namespace BridgePlan.HalfB

/-- **QONE** on a clean exact cut: `QoneFinite` with `k = 1024`, `r₀ = 10`. -/
theorem qoneFinite [PlanHyps] : QoneFinite := by
  refine ⟨1024, 10, fun p _ A B C c N h hl hr hcut _ hnp hq => ?_⟩
  exact Qone.qone_false h (by exact_mod_cast hr) hl hcut hnp hq

end BridgePlan.HalfB
