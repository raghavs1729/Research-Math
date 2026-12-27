import P.Bridge.HalfB.QoneE
import P.Bridge.HalfB.SeamCount

/-!
# Block `HalfB`: quantities of `T''` (proof of Lemma w8b-qone, Step 4)

For `K = T` (`q = 1`) and `K₂ = T''` (window `n₂ = N + 32`):
* sizes, excess and `e` are those of `T`; `L''_X = L_X + 2 − n_X`, `m''_X = m_X + n_X`,
  `Q'' = Q + 2`; the high deficits through `n₂` are those of `T` through `N`;
* `K₂` satisfies the window conditions of SEAM at `n₂`, and its sums of high deficits are at most `n₂`;
* when `Y'' = Z''`, all quantities of `Y''` and `Z''` agree (`L, m, h, t, V, P, d, ω`).
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Qone

variable {p : ℕ} [Fact p.Prime]

section

variable {c : HalfAI.LiftCfg p} {N : ℤ}

theorem K2_x (hQ : QCut c.toConfig N) (i : Fin 3) : (c2 c N hQ).toConfig.x i = c.toConfig.x i := by
  simp only [Config.x, HalfAI.LiftCfg.toConfig]
  rw [c2_S, card_image_of_injOn (fun a _ b _ h => by simpa using h)]
  exact card_all hQ i

theorem K2_r (hQ : QCut c.toConfig N) : (c2 c N hQ).toConfig.r = c.toConfig.r := by
  simp only [Config.r, K2_x hQ]

theorem K2_e (hQ : QCut c.toConfig N) (i : Fin 3) : (c2 c N hQ).toConfig.e i = c.toConfig.e i := by
  simp only [Config.e, K2_x hQ, K2_r hQ]

theorem K2_L (hQ : QCut c.toConfig N) (i : Fin 3) :
    (c2 c N hQ).toConfig.L i = c.toConfig.L i + 2 - lp c.toConfig i := rfl

theorem K2_m (hQ : QCut c.toConfig N) (i : Fin 3) :
    (c2 c N hQ).toConfig.m i = c.toConfig.m i + lp c.toConfig i := by
  have hq := hQ.q1
  simp only [Config.m, Config.D, K2_L hQ]
  have e : (c2 c N hQ).toConfig.q = 5 - (lp c.toConfig 0 + lp c.toConfig 1 + lp c.toConfig 2) := rfl
  rw [e, hq]
  fin_cases i <;> simp [j3, k3] <;> ring

theorem K2_Qs (hQ : QCut c.toConfig N) : (c2 c N hQ).toConfig.Qs = c.toConfig.Qs + 2 := by
  have hq := hQ.q1
  simp only [Config.Qs, K2_L hQ]
  have e : (c2 c N hQ).toConfig.q = 5 - (lp c.toConfig 0 + lp c.toConfig 1 + lp c.toConfig 2) := rfl
  rw [e, hq]; ring

theorem K2_H (hQ : QCut c.toConfig N) (hf : CutFacts c N) (i : Fin 3) :
    (c2 c N hQ).toConfig.H (N + 32) i = c.toConfig.H N i :=
  c2_H hQ hf (by omega) (by have := hQ.Np; have := hQ.N64; omega) i

theorem K2_t (hQ : QCut c.toConfig N) (hf : CutFacts c N) (i : Fin 3) :
    (c2 c N hQ).toConfig.t (N + 32) i = c.toConfig.t N i := by
  simp only [Config.t, K2_H hQ hf]

theorem K2_h (hQ : QCut c.toConfig N) (hf : CutFacts c N) (i : Fin 3) :
    (c2 c N hQ).toConfig.h (N + 32) i = c.toConfig.h N i := by
  simp only [Config.h, K2_H hQ hf]

/-- Thresholds of `T` are small. -/
theorem m_small (hQ : QCut c.toConfig N) (i : Fin 3) : 16 * c.toConfig.m i ≤ N + 16 := by
  have hq := hQ.q1
  have a := hQ.L_hi (j3 i); have b := hQ.L_hi (k3 i)
  simp only [Config.m, Config.D, hq]
  omega

/-- The window conditions of `T''` at `N + 32`. -/
theorem K2_window (hQ : QCut c.toConfig N) (hlp : ∀ i, lp c.toConfig i ≤ 3) :
    (c2 c N hQ).toConfig.Window (N + 32) := by
  have hN := hQ.N64; have hNp := hQ.Np; have hb := hQ.big
  refine ⟨fun i => ?_, ?_⟩
  · rw [K2_m hQ]; have := m_small hQ i; have := hlp i; omega
  · rw [K2_Qs hQ]
    have hq := hQ.q1
    have a := hQ.L_lo 0; have b := hQ.L_lo 1; have d := hQ.L_lo 2
    simp only [Config.Qs, hq]; omega

theorem K2_FF (hQ : QCut c.toConfig N) (hf : CutFacts c N) (i : Fin 3) :
    ∀ s ∈ (c2 c N hQ).toConfig.FF (N + 32) i, s ≤ N + 32 := by
  intro s hs
  simp only [Config.FF, K2_H hQ hf] at hs
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.1 hs
  have := H_small c hf _ v hv; have := H_small c hf _ w hw; have := hQ.N64; omega

/-- Equal sets have equal diameters. -/
theorem L_eq_of_S {K : Config p} {Y Z : Fin 3} (h : K.S Y = K.S Z) : K.L Y = K.L Z := by
  have h1 : K.L Y ∈ K.S Z := h ▸ K.L_mem Y
  have h2 : K.L Z ∈ K.S Y := h ▸ K.L_mem Z
  have a := K.sub Z h1; have b := K.sub Y h2
  rw [mem_Icc] at a b; omega

section Same

set_option linter.unusedSectionVars false

variable {K : Config p} {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
  (hS : K.S Y = K.S Z)
include hXY hYZ hXZ hS

theorem same_D : K.D Y = K.D Z := by
  have hL := L_eq_of_S hS
  simp only [Config.D]
  rcases others hXY.symm hXZ hYZ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
  rcases others hXZ.symm hXY hYZ.symm with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [← e1, ← e2, ← e3, ← e4] <;> omega

theorem same_m : K.m Y = K.m Z := by simp only [Config.m, same_D hXY hYZ hXZ hS]

theorem same_dfc : K.dfc Y = K.dfc Z := by
  simp only [Config.dfc, hS, L_eq_of_S hS]

theorem same_H (n : ℤ) : K.H n Y = K.H n Z := by simp only [Config.H, same_dfc hXY hYZ hXZ hS]
theorem same_h (n : ℤ) : K.h n Y = K.h n Z := by simp only [Config.h, same_H hXY hYZ hXZ hS]
theorem same_V (n : ℤ) : K.V n Y = K.V n Z := by simp only [Config.V, same_dfc hXY hYZ hXZ hS]
theorem same_P (n : ℤ) : K.P n Y = K.P n Z := by simp only [Config.P, same_m hXY hYZ hXZ hS, hS]

theorem same_d (n : ℤ) : K.d n Y = K.d n Z := by
  have hV := same_V hXY hYZ hXZ hS n
  simp only [Config.d]
  rcases others hXY.symm hXZ hYZ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
  rcases others hXZ.symm hXY hYZ.symm with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [← e1, ← e2, ← e3, ← e4, hV] <;> ring

theorem same_cc (n : ℤ) : K.cc n Y = K.cc n Z := by
  simp only [Config.cc, same_h hXY hYZ hXZ hS, same_d hXY hYZ hXZ hS]

end Same

end

end BridgePlan.HalfB.Qone
