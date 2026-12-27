import P.Bridge.HalfB.Five

/-!
# Block `HalfB`: Stage 5, Lemma w8b-five (e)

* `hole_forced` (the converse half of (e)): on a clean cut, every hole `w'` of `X` in `(q, N − m_X]` is
  `s − m_X` for some `s ∈ F_X = H_Y + H_Z` (input (I3), saturation in a lift: `sat_lift`; a sum
  `y + z = p + q − w' ≥ p − N` needs two high points).
* `alpha_ne_one`: `α_X ≠ 1`.
* `Pp_pos_iff`: `a_X > 0` iff `α_X > q̂`.
* `hole_le_alpha`: every hole of `X` in `(q, N − m_X]` is at most `α_X − 1`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Config

variable {p : ℕ} [Fact p.Prime]

/-- **Lemma w8b-five (e), converse**: a hole of `X` above `q` is forced by two high points. -/
theorem hole_forced {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N) (hc : c.toConfig.CutHyp N)
    (hqN : 16 * c.q ≤ N) (i : Fin 3) {w' : ℤ} (h1 : c.q < w') (h2 : w' ≤ N - c.toConfig.m i)
    (hw : w' ∉ c.S i) : w' + c.toConfig.m i ∈ c.toConfig.FF N i := by
  set K := c.toConfig with hK
  have hN := hf.N_pos; have hNp := hf.Np
  have hq0 : 0 ≤ c.q := hc.q_nn
  have hD0 := hc.D_nn i
  have hm : K.m i = c.L (j3 i) + c.L (k3 i) - p - c.q := rfl
  have hD : K.D i = c.L (j3 i) + c.L (k3 i) - p := rfl
  have hDn := hc.D_le i
  obtain ⟨a, ha, b, hb, k, hk⟩ := sat_lift h c hl i w' (by omega) (by omega) hw
  have ba := c.sub _ a ha; have bb := c.sub _ b hb
  have lY := hf.L_lo (j3 i); have uY := hf.L_hi (j3 i)
  have lZ := hf.L_lo (k3 i); have uZ := hf.L_hi (k3 i)
  have hp0 : (0 : ℤ) < p := by omega
  -- `a + b = p + q − w'`
  have hk1 : k = 1 := by
    rcases lt_trichotomy k 1 with hlt | heq | hgt
    · have : k ≤ 0 := by omega
      have : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le this
      omega
    · exact heq
    · have : (2 : ℤ) ≤ k := by omega
      have : (p : ℤ) * 2 ≤ p * k := mul_le_mul_of_nonneg_left this hp0.le
      omega
  subst hk1
  -- both summands are high
  have haH : Hi c N (j3 i) a := by
    by_contra hn; have := hf.core _ a ha hn; omega
  have hbH : Hi c N (k3 i) b := by
    by_contra hn; have := hf.core _ b hb hn; omega
  unfold Hi at haH hbH
  refine mem_add.2 ⟨c.L (j3 i) - a, ?_, c.L (k3 i) - b, ?_, by omega⟩
  · rw [Config.mem_H, Config.mem_dfc]
    exact ⟨⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using ha, by omega, by
      simp only [hK, HalfAI.LiftCfg.toConfig]; omega⟩, by omega⟩
  · rw [Config.mem_H, Config.mem_dfc]
    exact ⟨⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hb, by omega, by
      simp only [hK, HalfAI.LiftCfg.toConfig]; omega⟩, by omega⟩

namespace Config

variable {K : Config p}

theorem FF_le_tt {n : ℤ} {i : Fin 3} {s : ℤ} (hs : s ∈ K.FF n i) : s ≤ K.t n (j3 i) + K.t n (k3 i) := by
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.1 hs
  have := le_t hv; have := le_t hw; omega

theorem tt_mem {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) : K.t n (j3 i) + K.t n (k3 i) ∈ K.FF n i :=
  mem_add.2 ⟨_, t_mem hn _, _, t_mem hn _, rfl⟩

/-- `α_X ≠ 1`. -/
theorem alpha_ne_one {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) : K.aa n i ≠ 1 := by
  intro h1
  have := FF_hole (tt_mem (K := K) hn i)
  simp only [aa] at h1
  rw [show K.t n (j3 i) + K.t n (k3 i) - K.m i = 0 by omega] at this
  exact this (K.zero_mem i)

end Config

/-- Every hole of `X` in `(q, N − m_X]` is at most `α_X − 1`. -/
theorem hole_le_alpha {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N) (hc : c.toConfig.CutHyp N)
    (hqN : 16 * c.q ≤ N) (i : Fin 3) {w' : ℤ} (h1 : c.q < w') (h2 : w' ≤ N - c.toConfig.m i)
    (hw : w' ∉ c.S i) : w' ≤ c.toConfig.aa N i - 1 := by
  have := FF_le_tt (hole_forced h c hl hf hc hqN i h1 h2 hw)
  simp only [aa]; omega

/-- **`a_X > 0` iff `α_X > q̂`.** -/
theorem Pp_pos_iff {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N) (hc : c.toConfig.CutHyp N)
    (hqN : 16 * c.q ≤ N) (i : Fin 3) :
    0 < c.toConfig.Pp N i ↔ c.q + 1 < c.toConfig.aa N i := by
  set K := c.toConfig
  have hn := hc.n_nn
  constructor
  · intro hP
    unfold Pp at hP
    obtain ⟨w', hw'⟩ := card_pos.1 (by exact_mod_cast hP)
    rw [mem_sdiff, mem_Icc] at hw'
    have : w' ≤ K.aa N i - 1 :=
      hole_le_alpha h c hl hf hc hqN i (by have : K.q = c.q := rfl; omega) hw'.1.2 hw'.2
    have : K.q = c.q := rfl
    omega
  · intro ha
    have hs := tt_mem (K := K) hn i
    have hle := FF_le hc hs
    have hhole := FF_hole hs
    unfold Pp
    have : K.t N (j3 i) + K.t N (k3 i) - K.m i ∈ (Icc (K.q + 1) (N - K.m i)) \ K.S i := by
      rw [mem_sdiff, mem_Icc]
      refine ⟨⟨?_, by omega⟩, hhole⟩
      simp only [aa] at ha; have : K.q = c.q := rfl; omega
    have := card_pos.2 ⟨_, this⟩
    omega

end BridgePlan.HalfB
