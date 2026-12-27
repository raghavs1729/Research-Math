import P.Bridge.Windows.FoldLimit
import P.Bridge.Windows.AboveEq1

/-!
# Fold: `FoldStmt` (w5 Lemma equalspans, finite input (pc1)), proved

`foldStmt`: the named hypothesis `FoldStmt hG hα hPD` of AboveEqual.lean holds, exactly in the form
`no_windows_above_four_of'` consumes. Proof: for the configuration `C` of a multiplier with tight
spans `2, 2` and `E = 0`, step "Gaps" (`gaps`, AboveEq1.lean) gives one side flat on an interval of
length `L - 4 > 0` inside its span; `pc1_of_core` (Kneser on the projections modulo the span, then the
missing sums) gives (pc1) for `B` (sides `A`, `B`) and for `A` (sides `B`, `A`).

`no_windows_above_four_of''`: 4.1 from `PairDiam F` and `EqualAbsStmt` only.
-/

open Finset Filter Topology
open scoped Pointwise

namespace BridgePlan.Above.Fold

open LowDensity Windows

/-- **`FoldStmt`, proved.** -/
theorem foldStmt {F : FailSeq} (hG : GoodLimit F) (hα : hG.α < 1 / 4) (hPD : PairDiam F) :
    FoldStmt hG hα hPD := by
  intro m hm uA uB hs h3
  set C := (gridCfg hG m hα hPD hm).translate uA uB with hC
  obtain ⟨t, ht0, ht2, hgap⟩ := gaps C hs h3
  have hg : 0 < C.L - 4 := by linarith [C.hL]
  have eA : ∀ x, C.A x = Φ hG m F.A (uA + x) := fun x => by
    show Φ hG m F.A (x + uA) = _; rw [add_comm]
  have eB : ∀ x, C.B x = Φ hG m F.B (uB + x) := fun x => by
    show Φ hG m F.B (x + uB) = _; rw [add_comm]
  have eS : ∀ x, C.S x = Φ hG m (fun n => F.A n + F.B n) (uA + uB + x) := fun x => by
    show Φ hG m (fun n => F.A n + F.B n) (x + (uA + uB)) = _; rw [add_comm]
  -- the spans
  have mA : Φ hG m F.A (uA + 2) - Φ hG m F.A uA = 1 := by
    have := hs.massA; rw [eA, eA, add_zero] at this; exact this
  have mB : Φ hG m F.B (uB + 2) - Φ hG m F.B uB = 1 := by
    have := hs.massB; rw [eB, eB, add_zero] at this; exact this
  have sA0 : ∀ ε > 0, Φ hG m F.A (uA - ε) < Φ hG m F.A (uA + ε) := fun ε hε => by
    have := hs.sA0 ε hε; rw [eA, eA] at this
    rwa [show uA + (0 - ε) = uA - ε by ring, show uA + (0 + ε) = uA + ε by ring] at this
  have sA2 : ∀ ε > 0, Φ hG m F.A (uA + 2 - ε) < Φ hG m F.A (uA + 2 + ε) := fun ε hε => by
    have := hs.sAa ε hε; rw [eA, eA] at this
    rwa [show uA + (2 - ε) = uA + 2 - ε by ring, show uA + (2 + ε) = uA + 2 + ε by ring] at this
  have sB0 : ∀ ε > 0, Φ hG m F.B (uB - ε) < Φ hG m F.B (uB + ε) := fun ε hε => by
    have := hs.sB0 ε hε; rw [eB, eB] at this
    rwa [show uB + (0 - ε) = uB - ε by ring, show uB + (0 + ε) = uB + ε by ring] at this
  have sB2 : ∀ ε > 0, Φ hG m F.B (uB + 2 - ε) < Φ hG m F.B (uB + 2 + ε) := fun ε hε => by
    have := hs.sBb ε hε; rw [eB, eB] at this
    rwa [show uB + (2 - ε) = uB + 2 - ε by ring, show uB + (2 + ε) = uB + 2 + ε by ring] at this
  have gapA : C.A (t + (C.L - 4)) = C.A t → Φ hG m F.A (uA + (t + (C.L - 4))) = Φ hG m F.A (uA + t) :=
    fun e => by rwa [eA, eA] at e
  have gapB : C.B (t + (C.L - 4)) = C.B t → Φ hG m F.B (uB + (t + (C.L - 4))) = Φ hG m F.B (uB + t) :=
    fun e => by rwa [eB, eB] at e
  have hsumAB : ∀ n, ∀ a ∈ F.A n, ∀ b ∈ F.B n, a + b ∈ F.A n + F.B n :=
    fun n a ha b hb => Finset.add_mem_add ha hb
  have hsumBA : ∀ n, ∀ a ∈ F.B n, ∀ b ∈ F.A n, a + b ∈ F.A n + F.B n :=
    fun n a ha b hb => by rw [add_comm a b]; exact Finset.add_mem_add hb ha
  constructor
  · -- (pc1) for `A`: sides `B` (span end points) and `A`
    have core := pc1_of_core hG m F.B F.A (fun n => F.A n + F.B n) hm hsumBA uB uA mB sB0 sB2 mA
      ht0 hg ht2 (by
        rcases hgap with ⟨-, e⟩ | ⟨-, e⟩
        · exact Or.inl (gapB e)
        · exact Or.inr (gapA e))
    intro u v hu huv hv
    have := core u v hu huv hv
    rw [eA, eA, eS, eS, eS, eS]
    rw [show uA + uB + (v + 2) = uB + uA + 2 + v by ring, show uA + uB + (u + 2) = uB + uA + 2 + u by ring,
      show uA + uB + v = uB + uA + v by ring, show uA + uB + u = uB + uA + u by ring]
    exact this
  · -- (pc1) for `B`: sides `A` (span end points) and `B`
    have core := pc1_of_core hG m F.A F.B (fun n => F.A n + F.B n) hm hsumAB uA uB mA sA0 sA2 mB
      ht0 hg ht2 (by
        rcases hgap with ⟨-, e⟩ | ⟨-, e⟩
        · exact Or.inr (gapB e)
        · exact Or.inl (gapA e))
    intro u v hu huv hv
    have := core u v hu huv hv
    rw [eB, eB, eS, eS, eS, eS]
    rw [show uA + uB + (v + 2) = uA + uB + 2 + v by ring, show uA + uB + (u + 2) = uA + uB + 2 + u by ring]
    exact this

/-- **4.1 from `PairDiam F` and `EqualAbsStmt`.** -/
theorem no_windows_above_four_of'' {F : FailSeq} (hG : GoodLimit F) (hα : hG.α < 1 / 4)
    (hPD : PairDiam F) (hE : EqualAbsStmt) (χ : Character hG.L.G) :
    ¬ (InWindow (χ.χ '' hG.Cr.core 0) (2 * hG.α) ∧ InWindow (χ.χ '' hG.Cr.core 1) (2 * hG.α)) :=
  no_windows_above_four_of' hG hα hPD (foldStmt hG hα hPD) hE χ

end BridgePlan.Above.Fold
