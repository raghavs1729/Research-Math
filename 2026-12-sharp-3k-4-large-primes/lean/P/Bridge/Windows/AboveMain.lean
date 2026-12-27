import P.Bridge.Windows.AboveTransfer
import P.Bridge.Windows.AboveTight

/-!
# Above four: assembly of 4.1 from three named analytic statements

The proof of w5 `prop:above4` / `prop:above4grid` splits into
* the finite and limit machinery (this folder: `gridCfg`, `restart`, `window_mass`, `spans_of_arcs`),
* three statements about configurations, named here and proved in later files:
  - `P0Stmt` (w5 Lemma P0, the abstract part: `A`, `B` cannot both be Lebesgue measure on arcs of
    length `1`),
  - `MainStmt` (w5: the hole bullets, Lemmas remainders, noreversal, pe56, exterior and the final
    proof: tight spans with `min(a,b) < 2` and `E < 1` are impossible),
  - `EqualSpansStmt` (w5 Lemma equalspans: tight spans `a = b = 2` with `E = 0`; stated for the
    configurations of multipliers, since its proof projects the finite sides modulo their span).

`noArcs`: no multiplier puts `A` and `B` on arcs of length `2`. `no_windows_above_four_of`: the
statement 4.1 from these and `PairDiam F`.
-/

open Finset Filter Topology Set
open scoped Pointwise

namespace BridgePlan.Above

open LowDensity Windows

variable {F : FailSeq}

/-- w5 Lemma P0, abstract part. -/
def P0Stmt : Prop :=
  ∀ (C : Cfg) (cA cB : ℝ), C.A (cA + 1) - C.A cA = 1 → C.B (cB + 1) - C.B cB = 1 → False

/-- w5 main case above four (tight spans, `min(a,b) < 2`, `E < 1`). -/
def MainStmt : Prop :=
  ∀ (C : Cfg) (a b : ℝ), Spans C a b → min a b < 2 → 2 < C.S (a + b) - C.S 0 → False

/-- w5 Lemma equalspans (tight spans `a = b = 2`, `E = 0`), for the configurations of multipliers. -/
def EqualSpansStmt (hG : GoodLimit F) (hα : hG.α < 1 / 4) (hPD : PairDiam F) : Prop :=
  ∀ (m : (n : ℕ) → ZMod (F.p n)) (hm : ∀ᶠ n in Uf, m n ≠ 0) (uA uB : ℝ),
    Spans ((gridCfg hG m hα hPD hm).translate uA uB) 2 2 →
    ((gridCfg hG m hα hPD hm).translate uA uB).S 4 - ((gridCfg hG m hα hPD hm).translate uA uB).S 0 = 3 →
    False

variable (hG : GoodLimit F) (hα : hG.α < 1 / 4) (hPD : PairDiam F)

omit hPD in
include hα in
lemma hL4_of : 4 < 1 / hG.α := by
  have ha := alpha_pos hG
  rw [lt_div_iff₀ ha]; linarith

/-- Restart applied to tight spans of a multiplier's configuration. -/
lemma restart_spans (m : (n : ℕ) → ZMod (F.p n)) (hm : ∀ᶠ n in Uf, m n ≠ 0) (uA uB a b : ℝ)
    (hs : Spans ((gridCfg hG m hα hPD hm).translate uA uB) a b)
    (hσ3 : ((gridCfg hG m hα hPD hm).translate uA uB).S (a + b) -
      ((gridCfg hG m hα hPD hm).translate uA uB).S 0 < 3) :
    ∃ m' : (n : ℕ) → ZMod (F.p n), ∃ hm' : ∀ᶠ n in Uf, m' n ≠ 0,
      (∃ c, Φ hG m' F.A (c + (((gridCfg hG m hα hPD hm).translate uA uB).S (a + b) -
        ((gridCfg hG m hα hPD hm).translate uA uB).S 0 - 1)) - Φ hG m' F.A c = 1) ∧
      (∃ c, Φ hG m' F.B (c + (((gridCfg hG m hα hPD hm).translate uA uB).S (a + b) -
        ((gridCfg hG m hα hPD hm).translate uA uB).S 0 - 1)) - Φ hG m' F.B c = 1) := by
  have ha := alpha_pos hG
  have hσ1 := sigma_ge_one _ hs
  apply restart hG (hL4_of hG hα) m hm uA uB a b _ (by linarith [hs.ha1]) (by linarith [hs.hb1])
    (by have := (gridCfg hG m hα hPD hm).hL; show a + b < 1 / hG.α
        have : (gridCfg hG m hα hPD hm).L = 1 / hG.α := rfl
        linarith [hs.ha2, hs.hb2]) hσ3 hσ1
  · have := hs.massA
    show Φ hG m F.A (uA + a) - Φ hG m F.A uA = 1
    simpa [Cfg.translate, gridCfg, add_comm] using this
  · have := hs.massB
    show Φ hG m F.B (uB + b) - Φ hG m F.B uB = 1
    simpa [Cfg.translate, gridCfg, add_comm] using this
  · show Φ hG m (fun n => F.A n + F.B n) (uA + uB + (a + b)) -
      Φ hG m (fun n => F.A n + F.B n) (uA + uB) = _
    simp only [Cfg.translate, gridCfg, zero_add, add_comm (a + b)]

/-- Arcs of length `≤ 2` give tight spans with `σ > 2` (Lemma P0). -/
theorem reduce (hP0 : P0Stmt) (m : (n : ℕ) → ZMod (F.p n)) (hm : ∀ᶠ n in Uf, m n ≠ 0)
    (ℓA ℓB : ℝ) (hA0 : 0 ≤ ℓA) (hB0 : 0 ≤ ℓB) (hA2 : ℓA ≤ 2) (hB2 : ℓB ≤ 2)
    (hA : ∃ c, Φ hG m F.A (c + ℓA) - Φ hG m F.A c = 1)
    (hB : ∃ c, Φ hG m F.B (c + ℓB) - Φ hG m F.B c = 1) :
    ∃ uA uB a b, a ≤ ℓA ∧ b ≤ ℓB ∧ Spans ((gridCfg hG m hα hPD hm).translate uA uB) a b ∧
      2 < ((gridCfg hG m hα hPD hm).translate uA uB).S (a + b) -
        ((gridCfg hG m hα hPD hm).translate uA uB).S 0 := by
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cB, hcB⟩ := hB
  obtain ⟨uA, uB, a, b, ha, hb, hs⟩ :=
    spans_of_arcs (gridCfg hG m hα hPD hm) hA0 hB0 hA2 hB2 hcA hcB
  refine ⟨uA, uB, a, b, ha, hb, hs, ?_⟩
  by_contra hσ
  push Not at hσ
  obtain ⟨m', hm', ⟨c, hc⟩, ⟨c', hc'⟩⟩ := restart_spans hG hα hPD m hm uA uB a b hs (by linarith)
  set σ := ((gridCfg hG m hα hPD hm).translate uA uB).S (a + b) -
    ((gridCfg hG m hα hPD hm).translate uA uB).S 0
  have hσ1 := sigma_ge_one _ hs
  have l := Φ_lip hG m' F.A hm' c (c + (σ - 1)) (by linarith)
  have hσ2 : σ = 2 := by linarith
  rw [hσ2, show (2 : ℝ) - 1 = 1 by norm_num] at hc hc'
  exact hP0 (gridCfg hG m' hα hPD hm') c c' hc hc'

/-- **No multiplier puts `A` and `B` on arcs of length `2`.** -/
theorem noArcs (hP0 : P0Stmt) (hMain : MainStmt) (hEq : EqualSpansStmt hG hα hPD)
    (m : (n : ℕ) → ZMod (F.p n)) (hm : ∀ᶠ n in Uf, m n ≠ 0)
    (hA : ∃ c, Φ hG m F.A (c + 2) - Φ hG m F.A c = 1)
    (hB : ∃ c, Φ hG m F.B (c + 2) - Φ hG m F.B c = 1) : False := by
  obtain ⟨uA, uB, a, b, ha, hb, hs, hσ⟩ := reduce hG hα hPD hP0 m hm 2 2 (by norm_num) (by norm_num)
    le_rfl le_rfl hA hB
  set C := (gridCfg hG m hα hPD hm).translate uA uB
  by_cases h22 : a = 2 ∧ b = 2
  · obtain ⟨rfl, rfl⟩ := h22
    have h3 := sigma_le_three C hs
    rcases h3.lt_or_eq with h3 | h3
    · obtain ⟨m', hm', hA', hB'⟩ := restart_spans hG hα hPD m hm uA uB 2 2 hs h3
      obtain ⟨uA', uB', a', b', ha', hb', hs', hσ'⟩ := reduce hG hα hPD hP0 m' hm' _ _
        (by linarith) (by linarith) (by linarith) (by linarith) hA' hB'
      exact hMain _ a' b' hs' (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hσ'
    · exact hEq m hm uA uB hs (by rw [show (4 : ℝ) = 2 + 2 by norm_num]; exact h3)
  · have hmin : min a b < 2 := by
      by_contra h
      push Not at h
      exact h22 ⟨le_antisymm hs.ha2 ((le_min_iff.1 h).1), le_antisymm hs.hb2 ((le_min_iff.1 h).2)⟩
    exact hMain C a b hs hmin hσ

/-- **4.1 from the three named statements and `PairDiam F`.** -/
theorem no_windows_above_four_of (hP0 : P0Stmt) (hMain : MainStmt)
    (hEq : EqualSpansStmt hG hα hPD) (χ : Character hG.L.G) :
    ¬ (InWindow (χ.χ '' hG.Cr.core 0) (2 * hG.α) ∧ InWindow (χ.χ '' hG.Cr.core 1) (2 * hG.α)) := by
  rintro ⟨hA, hB⟩
  obtain ⟨k, hk, hreal⟩ := character_transfer hG χ
  have mA := window_mass hG χ.χ k hk hreal (hL4_of hG hα) 0 (by decide) hA
  have mB := window_mass hG χ.χ k hk hreal (hL4_of hG hα) 1 (by decide) hB
  exact noArcs hG hα hPD hP0 hMain hEq k hk mA mB

end BridgePlan.Above
