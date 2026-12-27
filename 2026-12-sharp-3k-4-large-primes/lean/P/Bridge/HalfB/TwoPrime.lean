import P.Bridge.HalfB.QoneB

/-!
# Block `HalfB`: the translated trio `T''` (proof of Lemma w8b-qone, Step 3)

`Δ = {A, B, C}`: `X'' = X^Δ − n_X` with `n_X = lp_X = 2 + j_X`, `L''_X = L_X + 2 − n_X`, forbidden lift
`q'' = 5 − Σ n_X` (`c2`). Facts:
* `c2_lift`: `T''` is a lift of the residue trio `T^Δ` (`ZS` with all origins deleted).
* `c2_cut`: the cut facts of `T''` with `N + 32` (given `j_X ≤ 1`).
* `c2_H`: the high deficits of `T''` are those of `T`.
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Qone

variable {p : ℕ} [Fact p.Prime]

/-- All origins deleted. -/
def allT : Fin 3 → Bool := fun _ => true

section

variable {c : HalfAI.LiftCfg p} {N : ℤ}

theorem chg_ge (hQ : QCut c.toConfig N) {i : Fin 3} {a : ℤ} (ha : a ∈ chg c.toConfig N i true) :
    lp c.toConfig i ≤ a := by
  have hb := hQ.big
  have hl := lp_spec hQ i
  rcases kind hQ ha with h | ⟨h1, h2, h3, h4⟩ | ⟨x, hx, rfl, h1, h2⟩ | ⟨x, hx, rfl, h1, h2⟩
  · have := hl.2.2 _ (hQ.full i ((p : ℤ) / 8) (by omega) (by omega)) (by omega); omega
  · exact hl.2.2 a h1 (by have := h4 rfl; omega)
  · have := hl.2.2 x hx (by omega); omega
  · have := hl.2.2 x hx (by have := hQ.L_lo i; have := hQ.Np; omega); omega

theorem lp_le8 (hQ : QCut c.toConfig N) (i : Fin 3) : lp c.toConfig i ≤ (p : ℤ) / 8 := by
  have hb := hQ.big
  exact (lp_spec hQ i).2.2 _ (hQ.full i ((p : ℤ) / 8) (by omega) (by omega)) (by omega)

theorem sum_lp (hQ : QCut c.toConfig N) :
    6 ≤ lp c.toConfig 0 + lp c.toConfig 1 + lp c.toConfig 2 := by
  have := (lp_spec hQ 0).2.1; have := (lp_spec hQ 1).2.1; have := (lp_spec hQ 2).2.1; omega

theorem avoid_all (hQ : QCut c.toConfig N) :
    ∀ a ∈ chg c.toConfig N 0 true, ∀ b ∈ chg c.toConfig N 1 true, ∀ e ∈ chg c.toConfig N 2 true,
      ¬ ((p : ℤ) ∣ a + b + e - 5) := by
  have := avoid5 hQ allT (fun i => if allT i = true then lp c.toConfig i else 0) (hn_lp hQ allT)
    (by simp only [allT, if_true]; exact sum_lp hQ)
  simpa [allT] using this

/-- **The translated trio `T''`.** -/
noncomputable def c2 (c : HalfAI.LiftCfg p) (N : ℤ) (hQ : QCut c.toConfig N) : HalfAI.LiftCfg p where
  S i := (chg c.toConfig N i true).image (fun a => a - lp c.toConfig i)
  L i := c.L i + 2 - lp c.toConfig i
  q := 5 - (lp c.toConfig 0 + lp c.toConfig 1 + lp c.toConfig 2)
  sub i x hx := by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    have := chg_ge hQ ha; have := le_chg hQ ha
    exact ⟨by omega, by simp only [HalfAI.LiftCfg.toConfig] at this; omega⟩
  zero_mem i := mem_image.2 ⟨_, lp_chg hQ true (lp_le8 hQ i), by ring⟩
  L_mem i := mem_image.2 ⟨_, top_chg hQ i true, by simp only [HalfAI.LiftCfg.toConfig]⟩
  L_lt i := by
    have := (lp_spec hQ i).2.1; have := c.L_lt i; have := hQ.L_hi i; have := hQ.big; have := hQ.Np
    simp only [HalfAI.LiftCfg.toConfig] at *; omega
  avoid := by
    intro x hx y hy z hz hd
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    obtain ⟨e, he, rfl⟩ := mem_image.1 hz
    apply avoid_all hQ a ha b hb e he
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, by linarith⟩

theorem c2_S (hQ : QCut c.toConfig N) (i : Fin 3) :
    (c2 c N hQ).S i = (chg c.toConfig N i true).image (fun a => a - lp c.toConfig i) := rfl
theorem c2_L (hQ : QCut c.toConfig N) (i : Fin 3) : (c2 c N hQ).L i = c.L i + 2 - lp c.toConfig i := rfl
theorem c2_q (hQ : QCut c.toConfig N) :
    (c2 c N hQ).q = 5 - (lp c.toConfig 0 + lp c.toConfig 1 + lp c.toConfig 2) := rfl

/-- `T''` is a lift of the residue trio `T^Δ`. -/
theorem c2_lift (hQ : QCut c.toConfig N) {d : ZMod p} (hd : d ≠ 0) {t : Fin 3 → ZMod p}
    (ht : (1 : ZMod p) * d + t 0 + t 1 + t 2 = 0) :
    (c2 c N hQ).IsLiftOf (side (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2)) := by
  refine ⟨d, hd, fun i => tt d t i + d * (lp c.toConfig i : ZMod p), fun i => ?_, ?_⟩
  · have e : ∀ j, side (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
        (ZS c.toConfig N d t allT 2) j = ZS c.toConfig N d t allT j := by
      intro j; fin_cases j <;> rfl
    rw [e, ZS, c2_S, image_image]
    apply image_congr
    intro z _
    simp only [Function.comp, allT]
    push_cast; ring
  · rw [c2_q]
    simp only [tt, Fin.isValue, if_true, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, if_false]
    push_cast
    linear_combination ht

/-- Elements of `T''`. -/
theorem c2_mem (hQ : QCut c.toConfig N) {i : Fin 3} {s : ℤ} (hs : s ∈ (c2 c N hQ).S i) :
    s + lp c.toConfig i ∈ chg c.toConfig N i true := by
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
  simpa using ha

/-- **The cut facts of `T''`** (with `N + 32`, given `j_X ≤ 1`). -/
theorem c2_cut (hQ : QCut c.toConfig N) (hlp : ∀ i, lp c.toConfig i ≤ 3) :
    CutFacts (c2 c N hQ) (N + 32) := by
  have hb := hQ.big; have hN := hQ.N64; have hNp := hQ.Np
  have l2 := fun i => (lp_spec hQ i).2.1
  refine ⟨by omega, by omega, fun i => ?_, fun i => ?_, fun i s hs hhi => ?_, ?_⟩
  · have := hQ.L_lo i; have := l2 i; have := hlp i
    rw [c2_L]; simp only [HalfAI.LiftCfg.toConfig] at *; omega
  · have := hQ.L_hi i; have := l2 i; have := hlp i
    rw [c2_L]; simp only [HalfAI.LiftCfg.toConfig] at *; omega
  · have ha := c2_mem hQ hs
    unfold Hi at hhi; rw [c2_L] at hhi
    have := l2 i; have := hlp i
    rcases kind hQ ha with h | ⟨h1, h2, h3, h4⟩ | ⟨x, hx, e, h1, h2⟩ | ⟨x, hx, e, h1, h2⟩
    · omega
    · omega
    · omega
    · have kL : c.toConfig.L i = c.L i := rfl
      omega
  · have hmem : ∀ i, (N + 32 : ℤ) ∈ (c2 c N hQ).S i := by
      intro i
      rw [c2_S]
      refine mem_image.2 ⟨N + 32 + lp c.toConfig i, ?_, by ring⟩
      have := l2 i; have := hlp i
      rw [mem_chg]
      refine ⟨fun _ => by omega, Or.inr ⟨N + 32 + lp c.toConfig i, hQ.fullN i _ (by omega) (by omega), ?_⟩⟩
      unfold ff; rw [if_pos (by omega)]
    exact ⟨hmem 0, hmem 1, hmem 2⟩

/-- **The high deficits of `T''` are those of `T`.** -/
theorem c2_H (hQ : QCut c.toConfig N) (hf : CutFacts c N) {n : ℤ} (hn1 : N ≤ n)
    (hn2 : 8 * n ≤ p) (i : Fin 3) : (c2 c N hQ).toConfig.H n i = c.toConfig.H N i := by
  have hb := hQ.big; have hN := hQ.N64; have hNp := hQ.Np
  have hl := hQ.L_lo i; have hu := hQ.L_hi i
  ext v
  rw [Config.mem_H, Config.mem_H, Config.mem_dfc, Config.mem_dfc]
  simp only [HalfAI.LiftCfg.toConfig]
  rw [c2_L]
  constructor
  · rintro ⟨⟨hs, h0, h1⟩, hv⟩
    have ha := c2_mem hQ hs
    have e : c.L i + 2 - lp c.toConfig i - v + lp c.toConfig i = c.L i + 2 - v := by ring
    rw [e] at ha
    simp only [HalfAI.LiftCfg.toConfig] at hl hu
    rcases kind hQ ha with h | ⟨h1, h2, h3, h4⟩ | ⟨x, hx, e, h1, h2⟩ | ⟨x, hx, e, h1, h2⟩
    · omega
    · omega
    · omega
    · have kL : c.toConfig.L i = c.L i := rfl
      have hxv : x = c.L i - v := by omega
      subst hxv
      exact ⟨⟨hx, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨hs, h0, h1⟩, hv⟩
    have h16 := H_small c hf i v (by
      rw [Config.mem_H, Config.mem_dfc]; exact ⟨⟨hs, h0, h1⟩, hv⟩)
    have hl2 := (lp_spec hQ i).2.1
    have kL : c.toConfig.L i = c.L i := rfl
    have ha : c.L i - v + 2 ∈ chg c.toConfig N i true := by
      rw [mem_chg]
      refine ⟨fun _ => by omega, Or.inr ⟨_, hs, ?_⟩⟩
      unfold ff
      rw [if_neg (by omega), if_pos (by omega)]
    refine ⟨⟨mem_image.2 ⟨_, ha, by ring⟩, by omega, ?_⟩, by omega⟩
    have := le_chg hQ ha; have := lp_le8 hQ i; omega

end

end BridgePlan.HalfB.Qone
