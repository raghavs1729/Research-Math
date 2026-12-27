import P.Bridge.HalfB.Contact

/-!
# Block `HalfB`: SEAM (6)

SEAM l.33–35 (also TAILPRICE (3) l.26, CONTAINED l.28–29, HALFTURN l.31, QONE (1)): with the window
equal to the cut `N`, on every pair `(j, l)` there are core points `y ∈ S_j`, `z ∈ S_l` with
`y + z ≥ min(L_j − t_j, L_l − t_l)`; hence the core maxima satisfy `M_j + M_l ≥ min(L_j − t_j, L_l − t_l)`
and `K_X ≥ min(m_Y − t_Z, m_Z − t_Y)` (SEAM (6)). From `contact` (RIGID).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

variable {p : ℕ} [Fact p.Prime]

set_option linter.unusedSectionVars false

/-- A high point has deficit at most `t`. -/
theorem deficit_le_t (c : HalfAI.LiftCfg p) {N : ℤ} (i : Fin 3) {s : ℤ} (hs : s ∈ c.S i)
    (hh : Hi c N i s) : c.L i - s ≤ c.toConfig.t N i := by
  have hb := c.sub i s hs
  have hmem : c.L i - s ∈ c.toConfig.H N i := by
    simp only [Config.H, Config.dfc, HalfAI.LiftCfg.toConfig, mem_filter, mem_image]
    unfold Hi at hh
    exact ⟨⟨s, hs, rfl⟩, by omega⟩
  unfold Config.t
  exact Finset.le_sup' id (Finset.mem_insert_of_mem hmem)

/-- **SEAM (6)**, core form. -/
theorem seam6 [PlanHyps] (h : Extremal A B C) (hr : 1 ≤ trioR A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N) (j l : Fin 3) (hjl : j ≠ l) :
    ∃ y ∈ c.S j, ∃ z ∈ c.S l, ¬ Hi c N j y ∧ ¬ Hi c N l z ∧
      min (c.L j - c.toConfig.t N j) (c.L l - c.toConfig.t N l) ≤ y + z := by
  obtain ⟨y, hy, z, hz, y', hy', z', hz', hy0, hz0, hmix, he⟩ := contact h hr c hl hf j l hjl
  refine ⟨y, hy, z, hz, hy0, hz0, ?_⟩
  have by' := c.sub j y' hy'; have bz' := c.sub l z' hz'
  by_cases hh : Hi c N j y'
  · have := deficit_le_t c j hy' hh
    have := min_le_left (c.L j - c.toConfig.t N j) (c.L l - c.toConfig.t N l)
    omega
  · have hh' : Hi c N l z' := by
      by_contra hc; exact hh (hmix.2 hc)
    have := deficit_le_t c l hz' hh'
    have := min_le_right (c.L j - c.toConfig.t N j) (c.L l - c.toConfig.t N l)
    omega

end BridgePlan.HalfB
