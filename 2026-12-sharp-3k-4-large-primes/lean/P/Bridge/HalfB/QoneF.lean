import P.Bridge.HalfB.TwoPrimeB
import P.Bridge.HalfB.QoneStep4
import P.Bridge.HalfB.Seam6
import P.Bridge.HalfB.FiveE

/-!
# Block `HalfB`: Lemma w8b-qone, Step 4 for a configuration

w8b-s4.tex, proof of Lemma w8b-qone, Step 4, with `j_Y = 0`, `j_Z = 1`, `Y'' = Z''`, `X` the third set.
The inputs `Ax4` of `QoneStep4.step4` are produced from `T` (contacts, saturation, thresholds) and
from `T''` (Lemma w8b-seamid (a), (c), (e) and the seam paths, at the window `n₂ = N + 32`).
* `ups_shift`, `ups_shift3`: counting sums above a threshold.
* `pair_bound`: `h_Y + h_Z − 1 ≤ m_X + P_X` (Lemma w8b-seamid (a) with integer Cauchy–Davenport).
* `path2`: the seam path for a configuration from two interior deficits (`seam7_config`).
* `step4_cfg`: the contradiction.
-/

open Finset LowDensity
open scoped Pointwise

namespace BridgePlan.HalfB.Qone

open Local

variable {p : ℕ} [Fact p.Prime]

/-- Sums above `m` are above `m + k` or among the `k − 1` values in between. -/
theorem ups_shift {H H' : Finset ℤ} {m k : ℤ} (hk : 1 ≤ k) (hmk : m + k ∉ H + H') :
    ups H H' m ≤ ups H H' (m + k) + (k - 1) := by
  unfold ups
  have hs : (H + H').filter (fun s => m < s) ⊆
      (H + H').filter (fun s => m + k < s) ∪ Icc (m + 1) (m + k - 1) := by
    intro s hs
    rw [mem_filter] at hs
    rw [mem_union, mem_filter, mem_Icc]
    by_cases h : m + k < s
    · left; exact ⟨hs.1, h⟩
    · right
      have : s ≠ m + k := fun e => hmk (e ▸ hs.1)
      omega
  have h1 := card_le_card hs
  have h2 := card_union_le ((H + H').filter (fun s => m + k < s)) (Icc (m + 1) (m + k - 1))
  have h3 : ((Icc (m + 1) (m + k - 1)).card : ℤ) = k - 1 := by
    rw [Int.card_Icc]; omega
  omega

/-- Sums above `m` with `m + 1, m + 3` not sums. -/
theorem ups_shift3 {H H' : Finset ℤ} {m : ℤ} (h1 : m + 1 ∉ H + H') (h3 : m + 3 ∉ H + H') :
    ups H H' m ≤ ups H H' (m + 3) + 1 := by
  unfold ups
  have hs : (H + H').filter (fun s => m < s) ⊆
      (H + H').filter (fun s => m + 3 < s) ∪ {m + 2} := by
    intro s hs
    rw [mem_filter] at hs
    rw [mem_union, mem_filter, mem_singleton]
    by_cases h : m + 3 < s
    · left; exact ⟨hs.1, h⟩
    · right
      have a : s ≠ m + 1 := fun e => h1 (e ▸ hs.1)
      have b : s ≠ m + 3 := fun e => h3 (e ▸ hs.1)
      omega
  have := card_le_card hs
  have := card_union_le ((H + H').filter (fun s => m + 3 < s)) {m + 2}
  simp only [card_singleton] at this
  omega

/-- **Lemma w8b-seamid (a)** with integer Cauchy–Davenport: `h_j + h_k − 1 ≤ m_i + P_i`. -/
theorem pair_bound (K : Config p) {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) (hm : 0 ≤ K.m i)
    (hsum : ∀ s ∈ K.FF n i, s ≤ n) :
    K.h n (j3 i) + K.h n (k3 i) - 1 ≤ K.m i + K.P n i := by
  have hnm : K.m i ∉ K.H n (j3 i) + K.H n (k3 i) := K.m_nmem n i
  have a := card_sum_le (fun w hw => Config.H_nonneg hw) (fun w hw => Config.H_nonneg hw) hm hnm
  have b := cd_card (H := K.H n (j3 i)) (H' := K.H n (k3 i)) ⟨0, Config.zero_mem_H (K := K) hn (j3 i)⟩
    ⟨0, Config.zero_mem_H (K := K) hn (k3 i)⟩
  have d := K.ups_le_P i hm hsum
  simp only [Config.h]
  omega

/-- The seam path of a configuration from two interior deficits. -/
theorem path2 (K : Config p) {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) {y z : ℤ} (hy : y ∈ K.V n (j3 i))
    (hz : z ∈ K.V n (k3 i)) (v : ℤ) (hv0 : 0 ≤ v) (hv : v < K.Qs - y - z) :
    K.cc n i ≤ v + 2 * cnt (K.H n i) v := by
  have m1 := min'_le _ _ hy; have m2 := min'_le _ _ hz
  have hv' : ((v.toNat : ℕ) : ℤ) < K.Qs - (K.V n (j3 i)).min' ⟨y, hy⟩ - (K.V n (k3 i)).min' ⟨z, hz⟩ := by
    rw [Int.toNat_of_nonneg hv0]; omega
  have := K.seam7_config n hn i ⟨y, hy⟩ ⟨z, hz⟩ _ hv'
  rw [Int.toNat_of_nonneg hv0] at this
  simp only [Config.cc, cnt]
  linarith

section

variable {A B C : Finset (ZMod p)} {c : HalfAI.LiftCfg p} {N : ℤ}

/-- An interior deficit of `T''`: that of the core maximum. -/
theorem w_mem (hQ : QCut c.toConfig N) (hlp : ∀ i, lp c.toConfig i ≤ 3) (U : Fin 3) :
    c.L U + 1 - Mc c.toConfig N U ∈ (c2 c N hQ).toConfig.V (N + 32) U := by
  obtain ⟨m1, m2, -, m4, m5⟩ := Mc_spec hQ U
  have hb := hQ.big; have hN := hQ.N64; have hNp := hQ.Np
  have l2 := (lp_spec hQ U).2.1; have l3 := hlp U
  have hq := hQ.q1
  have a0 := hQ.L_lo 0; have a1 := hQ.L_lo 1; have a2 := hQ.L_lo 2
  have b0 := hQ.L_hi 0; have b1 := hQ.L_hi 1; have b2 := hQ.L_hi 2
  have hlo := hQ.L_lo U; have hhi := hQ.L_hi U
  have kL : c.toConfig.L U = c.L U := rfl
  have hQs := K2_Qs hQ (c := c)
  have hQs0 : c.toConfig.Qs = c.toConfig.L 0 + c.toConfig.L 1 + c.toConfig.L 2 - p - 1 := by
    simp only [Config.Qs, hq]
  have e : c.L U + 1 - Mc c.toConfig N U =
      (c2 c N hQ).toConfig.L U - (Mc c.toConfig N U + 1 - lp c.toConfig U) := by
    rw [K2_L hQ, kL]; ring
  rw [e]
  have hmem : Mc c.toConfig N U + 1 - lp c.toConfig U ∈ (c2 c N hQ).toConfig.S U :=
    mem_image.2 ⟨_, Mc_chg hQ U true, rfl⟩
  have hL2 := K2_L hQ (c := c) U
  refine (Config.mem_V_iff (K := (c2 c N hQ).toConfig) (by omega) (by omega) ?_).2 hmem
  simp only [Config.J, mem_Icc]
  rw [hQs, hQs0, hL2]
  fin_cases U <;> simp at * <;> omega

/-- **Step 4 for a configuration**: the inputs `Ax4` are contradictory. -/
theorem step4_cfg [PlanHyps] (h : Extremal A B C) (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C))
    (hf : CutFacts c N) (hQ : QCut c.toConfig N) (hlp : ∀ i, lp c.toConfig i ≤ 3)
    (hns : ∀ i, c.q < c.toConfig.D i) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hS : (c2 c N hQ).S Y = (c2 c N hQ).S Z) (lY : lp c.toConfig Y = 2) (lZ : lp c.toConfig Z = 3) :
    False := by
  set K := c.toConfig with hK
  set K2 := (c2 c N hQ).toConfig with hK2
  have hS2 : K2.S Y = K2.S Z := hS
  have hN := hQ.N64; have hNp := hQ.Np; have hb := hQ.big
  have hn : (0 : ℤ) ≤ N := by omega
  have hn2 : (0 : ℤ) ≤ N + 32 := by omega
  have hq : c.q = 1 := hQ.q1
  have lX2 := (lp_spec hQ X).2.1; have lX3 := hlp X
  -- the sets of `T''`
  have HYZ : K.H N Y = K.H N Z := by
    rw [← K2_H hQ hf Y, ← K2_H hQ hf Z]; exact same_H hXY hYZ hXZ hS2 _
  have tYZ : K.t N Y = K.t N Z := by simp only [Config.t, HYZ]
  have hL2 := L_eq_of_S hS2
  rw [K2_L hQ, K2_L hQ, lY, lZ] at hL2
  have kL : ∀ i, K.L i = c.L i := fun _ => rfl
  have hLZ : c.L Z = c.L Y + 1 := by rw [kL, kL] at hL2; omega
  -- thresholds of `T`
  have hm : ∀ i, K.m i = c.L (j3 i) + c.L (k3 i) - p - 1 := by
    intro i; simp only [Config.m, Config.D, hK, HalfAI.LiftCfg.toConfig, hq]
  have m1 : ∀ i, 1 ≤ K.m i := by
    intro i; have := hns i; simp only [Config.m, hK] at *; simp only [HalfAI.LiftCfg.toConfig] at *
    omega
  have oX := others hXY hYZ hXZ
  have oY := others hXY.symm hXZ hYZ
  have oZ := others hXZ.symm hXY hYZ.symm
  have mYZ : K.m Y = K.m Z + 1 := by
    rw [hm, hm]
    rcases oY with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases oZ with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
      rw [← e1, ← e2, ← e3, ← e4] <;> omega
  have mX : K.m X = c.L Y + c.L Z - p - 1 := by
    rw [hm]; rcases oX with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]; ring
  have mZ : K.m Z = c.L X + c.L Y - p - 1 := by
    rw [hm]; rcases oZ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]; ring
  -- thresholds of `T''`
  have m2 : ∀ i, K2.m i = K.m i + lp K i := K2_m hQ
  have hH2 : ∀ i, K2.H (N + 32) i = K.H N i := fun i => K2_H hQ hf i
  -- non-sums and sums
  have nm : ∀ {i j l : Fin 3}, i ≠ j → j ≠ l → i ≠ l → K.m i ∉ K.H N j + K.H N l := by
    intro i j l h1 h2 h3; rw [← K.FF_eq N h1 h2 h3]; exact K.m_nmem N i
  have nm2 : ∀ {i j l : Fin 3}, i ≠ j → j ≠ l → i ≠ l → K2.m i ∉ K.H N j + K.H N l := by
    intro i j l h1 h2 h3
    rw [← K2_H hQ hf j, ← K2_H hQ hf l, ← K2.FF_eq (N + 32) h1 h2 h3]; exact K2.m_nmem _ i
  have up2 : ∀ {i j l : Fin 3}, i ≠ j → j ≠ l → i ≠ l →
      ups (K.H N j) (K.H N l) (K2.m i) ≤ K2.P (N + 32) i := by
    intro i j l h1 h2 h3
    have := K2.ups_le_P i (by rw [m2]; have := m1 i; have := (lp_spec hQ i).2.1; omega)
      (K2_FF hQ hf i)
    simp only [hH2] at this
    rcases others h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rw [ups_comm]; exact this
  -- the cut hypothesis of `T` (for saturation)
  have hD := D_nonneg h c hl
  have hc : K.CutHyp N := cutHyp_of_facts c hf hD (by rw [hq]; norm_num) (by rw [hq]; omega)
  have h2nm : (2 : ℤ) ∉ c.S Z := by
    intro h2; have := (lp_spec hQ Z).2.2 2 h2 (by norm_num); omega
  have hsat := hole_forced h c hl hf hc (by rw [hq]; omega) Z (w' := 2) (by rw [hq]; norm_num)
    (by have := m_small hQ Z; omega) h2nm
  rw [K.FF_eq N hXZ.symm hXY hYZ.symm] at hsat
  -- the seam lengths
  have core_le : ∀ {j : Fin 3} {y : ℤ}, y ∈ c.S j → ¬ Hi c N j y → y ≤ Mc K N j := by
    intro j y hy hh; unfold Hi at hh
    exact (Mc_spec hQ j).2.2.1 y hy (by rw [kL]; omega)
  have tl : ∀ j, c.L j - K.t N j = c.L j - K.t N j := fun _ => rfl
  obtain ⟨y1, hy1, z1, hz1, cy1, cz1, hmin1⟩ := seam6 h (by omega) c hl hf Y Z hYZ
  obtain ⟨y2, hy2, z2, hz2, cy2, cz2, hmin2⟩ := seam6 h (by omega) c hl hf X Y hXY
  have a1 := core_le hy1 cy1; have a2 := core_le hz1 cz1
  have a3 := core_le hy2 cy2; have a4 := core_le hz2 cz2
  -- the paths of `T''`
  have wX := w_mem hQ hlp X; have wY := w_mem hQ hlp Y; have wZ := w_mem hQ hlp Z
  have hQs2 : K2.Qs = c.L X + c.L Y + c.L Z - p + 1 := by
    rw [K2_Qs hQ]; simp only [Config.Qs, HalfAI.LiftCfg.toConfig, hq]
    have := sum3 (fun l => c.L l) hXY hYZ hXZ; omega
  have pathX : ∀ v, 0 ≤ v → v ≤ Mc K N Y + Mc K N Z + c.L X - p - 1 - 1 →
      K2.cc (N + 32) X ≤ v + 2 * cnt (K.H N X) v := by
    intro v h0 h1
    rw [← hH2 X]
    rcases oX with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have wY' : c.L Y + 1 - Mc K N Y ∈ K2.V (N + 32) (j3 X) := by rw [← e1]; exact wY
      have wZ' : c.L Z + 1 - Mc K N Z ∈ K2.V (N + 32) (k3 X) := by rw [← e2]; exact wZ
      exact path2 K2 hn2 X wY' wZ' v h0 (by omega)
    · have wY' : c.L Y + 1 - Mc K N Y ∈ K2.V (N + 32) (k3 X) := by rw [← e1]; exact wY
      have wZ' : c.L Z + 1 - Mc K N Z ∈ K2.V (N + 32) (j3 X) := by rw [← e2]; exact wZ
      exact path2 K2 hn2 X wZ' wY' v h0 (by omega)
  have pathZ : ∀ v, 0 ≤ v → v ≤ Mc K N X + Mc K N Y + c.L Z - p - 1 - 1 →
      K2.cc (N + 32) Z ≤ v + 2 * cnt (K.H N Z) v := by
    intro v h0 h1
    rw [← hH2 Z]
    rcases oZ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have wX' : c.L X + 1 - Mc K N X ∈ K2.V (N + 32) (j3 Z) := by rw [← e1]; exact wX
      have wY' : c.L Y + 1 - Mc K N Y ∈ K2.V (N + 32) (k3 Z) := by rw [← e2]; exact wY
      exact path2 K2 hn2 Z wX' wY' v h0 (by omega)
    · have wX' : c.L X + 1 - Mc K N X ∈ K2.V (N + 32) (k3 Z) := by rw [← e1]; exact wX
      have wY' : c.L Y + 1 - Mc K N Y ∈ K2.V (N + 32) (j3 Z) := by rw [← e2]; exact wY
      exact path2 K2 hn2 Z wY' wX' v h0 (by omega)
  -- Lemma w8b-seamid (c) and (e) for `T''`
  have hw2 := K2_window hQ hlp
  have pbY := pair_bound K2 hn2 Y (by rw [m2]; have := m1 Y; omega) (K2_FF hQ hf Y)
  have pbZ := pair_bound K2 hn2 Z (by rw [m2]; have := m1 Z; omega) (K2_FF hQ hf Z)
  have hh : ∀ i, K2.h (N + 32) i = K.h N i := K2_h hQ hf
  have hYZh : K.h N Y = K.h N Z := by simp only [Config.h, HYZ]
  have pbY' : K.h N X + K.h N Z - 1 ≤ K2.m Y + K2.P (N + 32) Y := by
    rw [hh, hh] at pbY
    rcases oY with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2] at pbY <;> omega
  have pbZ' : K.h N X + K.h N Y - 1 ≤ K2.m Z + K2.P (N + 32) Z := by
    rw [hh, hh] at pbZ
    rcases oZ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2] at pbZ <;> omega
  have idm := K2.m_identity hw2 X
  have hsi := (K2.sum_identity hw2)
  have hU : K2.U (N + 32) = K.h N X + K.h N Y + K.h N Z := by
    simp only [Config.U, hh]
    have := sum3 (fun l => K.h N l) hXY hYZ hXZ; omega
  have hPt : K2.Ptot (N + 32) = K2.P (N + 32) X + K2.P (N + 32) Y + K2.P (N + 32) Z := by
    simp only [Config.Ptot]
    have := sum3 (fun l => K2.P (N + 32) l) hXY hYZ hXZ; omega
  have hdd : K2.d (N + 32) (j3 X) + K2.d (N + 32) (k3 X) =
      K2.d (N + 32) Y + K2.d (N + 32) Z := by
    rcases oX with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]; ring
  have hPYZ := same_P hXY hYZ hXZ hS2 (N + 32)
  have hdYZ := same_d hXY hYZ hXZ hS2 (N + 32)
  have hcYZ := same_cc hXY hYZ hXZ hS2 (N + 32)
  have hmYZ2 := same_m hXY hYZ hXZ hS2
  have he : ∀ i, K2.e i = K.e i := K2_e hQ
  have hxYZ : K.e Y = K.e Z := by
    rw [← he, ← he]; simp only [Config.e, Config.x, hS2]
  have hq2 : K2.q = 5 - (lp K 0 + lp K 1 + lp K 2) := rfl
  have hsl := sum3 (fun l => lp K l) hXY hYZ hXZ
  have hsc := sum3 (fun l => K2.cc (N + 32) l) hXY hYZ hXZ
  have hsm := sum3 (fun l => K2.m l) hXY hYZ hXZ
  have hse := sum3 (fun l => K2.e l) hXY hYZ hXZ
  simp only [Config.Ptot] at hsi
  have hsP := sum3 (fun l => K2.P (N + 32) l) hXY hYZ hXZ
  have heX0 : 0 ≤ K.e X := by
    have := side_ge h hl X; rw [show trioR A B C = K.r from trioR_lift c hl] at this
    show 0 ≤ K.x X - K.r - 3
    have e : K.x X = ((c.S X).card : ℤ) := rfl
    omega
  have heZ0 : 0 ≤ K.e Z := by
    have := side_ge h hl Z; rw [show trioR A B C = K.r from trioR_lift c hl] at this
    show 0 ≤ K.x Z - K.r - 3
    have e : K.x Z = ((c.S Z).card : ℤ) := rfl
    omega
  have hdn := K2.d_nonneg (N + 32) Z
  have hPa := (by unfold Config.P; positivity : (0 : ℤ) ≤ K2.P (N + 32) X)
  have hPb := (by unfold Config.P; positivity : (0 : ℤ) ≤ K2.P (N + 32) Z)
  -- the inputs of Step 4
  refine QoneStep4.step4 (Ha := K.H N X) (Hb := K.H N Z) (ta := K.t N X) (tb := K.t N Z)
    (M := K.m Z) (R := K.m X) (j := lp K X - 2) (J := lp K X - 1) (Pa := K2.P (N + 32) X)
    (Pb := K2.P (N + 32) Z) (ωa := K2.cc (N + 32) X) (ωb := K2.cc (N + 32) Z)
    (Ka := Mc K N Y + Mc K N Z + c.L X - p - 1) (Kb := Mc K N X + Mc K N Y + c.L Z - p - 1)
    (e := K.e X + 2 * K.e Z) (eX := K.e X) (db := K2.d (N + 32) Z) ⟨?_, ?_, m1 Z, m1 X, by omega,
      by omega, by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPa, hPb, by omega,
      heX0, hdn, ?_, ?_⟩
  · exact ⟨Config.zero_mem_H hn X, fun w hw => Config.H_nonneg hw, Config.t_mem hn X,
      fun w hw => Config.le_t hw⟩
  · exact ⟨Config.zero_mem_H hn Z, fun w hw => Config.H_nonneg hw, Config.t_mem hn Z,
      fun w hw => Config.le_t hw⟩
  · -- `M ∉ H_a + H_b`
    have := nm hXZ.symm hXY hYZ.symm; rwa [HYZ] at this
  · -- `M + 2 ∈ H_a + H_b`
    have e : K.m Z + 2 = 2 + K.m Z := by ring
    rw [e, ← HYZ]; exact hsat
  · -- `R ∉ H_b + H_b`
    have := nm hXY hYZ hXZ; rwa [HYZ] at this
  · -- `m''_a ∉ H_b + H_b`
    have := nm2 hXY hYZ hXZ; rw [HYZ, m2] at this
    rw [show K.m X + 2 + (lp K X - 2) = K.m X + lp K X by ring]; exact this
  · -- sums above `M`
    have h1 : K.m Z + 1 ∉ K.H N X + K.H N Z := by
      have := nm hXY.symm hXZ hYZ; rw [mYZ] at this; exact this
    have h3 : K.m Z + 3 ∉ K.H N X + K.H N Z := by
      have := nm2 hXZ.symm hXY hYZ.symm; rw [m2, lZ, HYZ] at this; exact this
    have := ups_shift3 h1 h3
    have u := up2 hXZ.symm hXY hYZ.symm
    rw [m2, lZ, HYZ] at u
    omega
  · -- sums above `R`
    have hk := ups_shift (H := K.H N Z) (H' := K.H N Z) (m := K.m X) (k := lp K X) (by omega)
      (by have := nm2 hXY hYZ hXZ; rw [m2, HYZ] at this; exact this)
    have u := up2 hXY hYZ hXZ
    rw [m2, HYZ] at u
    omega
  · -- sums above `m''_a`
    have u := up2 hXY hYZ hXZ
    rw [m2, HYZ] at u
    rw [show K.m X + 2 + (lp K X - 2) = K.m X + lp K X by ring]; exact u
  · simp only [Config.cc]; rw [hh]; simp only [Config.h] at *; have := K2.d_nonneg (N + 32) X; omega
  · simp only [Config.cc]; rw [hh]; simp only [Config.h] at *; omega
  · exact pathX
  · exact pathZ
  · -- `K_a ≥ M − t_b`
    rw [mZ]
    have tY := tYZ
    rcases le_total (c.L Y - K.t N Y) (c.L Z - K.t N Z) with e | e
    · rw [min_eq_left e] at hmin1; omega
    · rw [min_eq_right e] at hmin1; omega
  · -- `K_b ≥ min(R − t_b, M + 1 − t_a)`
    rw [mX, mZ]
    rcases le_total (c.L X - K.t N X) (c.L Y - K.t N Y) with e | e
    · rw [min_eq_left e] at hmin2
      exact le_trans (min_le_right _ _) (by omega)
    · rw [min_eq_right e] at hmin2
      exact le_trans (min_le_left _ _) (by rw [← tYZ]; omega)
  · -- Lemma w8b-seamid (c)
    have i2 := m2 X; have i3 := m2 Y; have i4 := m2 Z; have i5 := hh X; have i6 := he X
    have i1 := idm
    rw [hU, hPt, hq2] at i1
    omega
  · -- Lemma w8b-seamid (e)
    obtain ⟨s1, s2⟩ := hsi
    rw [hq2] at s1
    have i2 := m2 X; have i3 := m2 Y; have i4 := m2 Z
    have e1 := he X; have e2 := he Y; have e3 := he Z
    omega

end

end BridgePlan.HalfB.Qone
