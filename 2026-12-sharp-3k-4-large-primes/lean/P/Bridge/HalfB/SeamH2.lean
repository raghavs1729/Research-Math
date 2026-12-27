import P.Bridge.HalfB.SeamPick
import P.Bridge.HalfB.PosC

/-!
# Block `HalfB`: Proposition w8b-seam, Step 2: `h ≥ 2` at a negative lift

`F_card_ge_D`: `F_card_ge_three` (Lemma w8b-pos (c), from (I5) via Lemma w8-collide) with
its hypothesis `CutHyp` (which assumes `q ≥ 0`) replaced by the only fact its proof uses,
`D_X ≤ n`. `h_ge_two`: every `h_X ≥ 2` at a negative lift (text: "Moreover `h ≥ 2`").
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem F_card_ge_D [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {n : ℤ}
    (i : Fin 3) (hY : (c.S (j3 i)).card ≤ (c.S i).card) (hZ : (c.S (k3 i)).card ≤ (c.S i).card)
    (hDn : c.toConfig.D i ≤ n) :
    3 ≤ (c.toConfig.FF n i).card := by
  classical
  set K := c.toConfig with hK
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hext : Extremal (side A B C (j3 i)) (side A B C (k3 i)) (side A B C i) := by
    have := extremal_rot (extremal_pair A B C h (j3 i) (k3 i) (by fin_cases i <;> decide))
    rwa [side_third] at this
  have hrr : trioR (side A B C (j3 i)) (side A B C (k3 i)) (side A B C i) = trioR A B C := by
    rw [trioR_rot, ← side_third A B C i, trioR_pair A B C _ _ (by fin_cases i <;> decide)]
  have cs := fun l => card_side c hl l
  -- three collisions
  set E := c.S (j3 i) + c.S (k3 i)
  have hcol : 3 ≤ ((E.filter (fun s : ℤ => s + (p : ℤ) ∈ E)).card : ℤ) := by
    rcases le_total (c.S (j3 i)).card (c.S (k3 i)).card with hle | hle
    · obtain ⟨U', V', hU, hV, hloss⟩ := loss_le_collisions c hl (j3 i) (k3 i)
      have := loss_ge_three hext (by rw [cs, cs]; exact hle) (by rw [cs, cs]; exact hZ)
        (by rw [hrr]; exact hr) U' V' hU hV
      linarith
    · obtain ⟨U', V', hU, hV, hloss⟩ := loss_le_collisions c hl (k3 i) (j3 i)
      have := loss_ge_three (extremal_swap hext) (by rw [cs, cs]; exact hle)
        (by rw [cs, cs]; exact hY) (by rw [trioR_swap, hrr]; exact hr) U' V' hU hV
      rw [add_comm (c.S (k3 i))] at hloss
      linarith
  -- into `F_X`
  have hDi : K.D i = c.L (j3 i) + c.L (k3 i) - p := rfl
  have hsub : (E.filter (fun s : ℤ => s + (p : ℤ) ∈ E)).image (fun s => K.D i - s) ⊆ K.FF n i := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    obtain ⟨hsE, hsp⟩ := mem_filter.1 hs
    obtain ⟨y, hy, z, hz, hyz⟩ := mem_add.1 hsp
    have by' := c.sub _ y hy; have bz := c.sub _ z hz
    have hs0 : 0 ≤ s := by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hsE
      have := c.sub _ a ha; have := c.sub _ b hb; omega
    refine mem_add.2 ⟨c.L (j3 i) - y, ?_, c.L (k3 i) - z, ?_, by omega⟩
    · rw [Config.mem_H, Config.mem_dfc]
      exact ⟨⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hy, by omega, by
        simp only [hK, HalfAI.LiftCfg.toConfig]; omega⟩, by omega⟩
    · rw [Config.mem_H, Config.mem_dfc]
      exact ⟨⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hz, by omega, by
        simp only [hK, HalfAI.LiftCfg.toConfig]; omega⟩, by omega⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ (sub_right_injective)] at this
  omega

/-- **Step 2**: `h_X ≥ 2` for every `X` at a negative lift. -/
theorem h_ge_two [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (hq0 : c.q ≤ -1) (i : Fin 3) : 2 ≤ c.toConfig.h N i := by
  set K := c.toConfig with hK
  have hr1 : 1 ≤ trioR A B C := by omega
  obtain ⟨hP, hss, hal, -⟩ := step2 h hr1 c hl hf hq hq0
  obtain ⟨hw, hm1, -⟩ := neg_facts c hf hq hq0 (D_nonneg h c hl)
  have p0 : 0 ≤ K.P N 0 := by unfold Config.P; positivity
  have p1 : 0 ≤ K.P N 1 := by unfold Config.P; positivity
  have p2 : 0 ≤ K.P N 2 := by unfold Config.P; positivity
  simp only [Config.Ptot] at hP
  have i0 := K.a_identity hw 0; have i1 := K.a_identity hw 1; have i2 := K.a_identity hw 2
  simp only [Config.U, Config.Ptot, j3, k3, Fin.isValue, Fin.reduceAdd] at i0 i1 i2
  have e0 := e_nonneg h c hl 0; have e1 := e_nonneg h c hl 1; have e2 := e_nonneg h c hl 2
  have s0 := hss 0; have s1 := hss 1; have s2 := hss 2
  have a0 := hal 0; have a1 := hal 1; have a2 := hal 2
  have hq' : K.q = c.q := rfl
  -- `3 h_V ≥ U − 1`
  have hU : ∀ V : Fin 3, K.h N 0 + K.h N 1 + K.h N 2 - 1 ≤ 3 * K.h N V := by
    intro V; fin_cases V <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hpos : ∀ V : Fin 3, 1 ≤ K.h N V := by
    intro V; unfold Config.h
    have := card_pos.2 ⟨_, Config.zero_mem_H (K := K) hf.N_pos.le V⟩; omega
  -- a set of maximal size
  obtain ⟨X, -, hX⟩ := Finset.exists_max_image univ (fun i => (c.S i).card) univ_nonempty
  have hD : K.D X ≤ N := by
    have h1 : K.m X ≤ N := hw.1 X
    have e : K.m X = K.D X - K.q := rfl
    have h2 : K.q ≤ -1 := hq0
    omega
  have h3 := F_card_ge_D h hr c hl X (hX _ (mem_univ _)) (hX _ (mem_univ _)) hD
  have hle : (K.FF N X).card ≤ (K.H N (j3 X)).card * (K.H N (k3 X)).card := card_add_le
  have hY := hU (j3 X); have hZ := hU (k3 X); have hXX := hU X
  have hpY := hpos (j3 X); have hpZ := hpos (k3 X); have hpX := hpos X
  have hsum := sum3 (fun V => K.h N V) (show X ≠ j3 X by fin_cases X <;> decide)
    (show j3 X ≠ k3 X by fin_cases X <;> decide) (show X ≠ k3 X by fin_cases X <;> decide)
  by_contra hlt
  push Not at hlt
  have hi := hpos i
  have hi1 : K.h N i = 1 := by omega
  have hV := hU i
  -- all counts at most 2 and one of `h_Y, h_Z` is 1
  have bY : K.h N (j3 X) ≤ 2 := by omega
  have bZ : K.h N (k3 X) ≤ 2 := by omega
  have one : K.h N (j3 X) = 1 ∨ K.h N (k3 X) = 1 := by
    have : i = X ∨ i = j3 X ∨ i = k3 X := by fin_cases i <;> fin_cases X <;> simp [j3, k3] <;> decide
    rcases this with rfl | rfl | rfl <;> omega
  simp only [Config.h] at bY bZ one
  have : ((K.H N (j3 X)).card : ℤ) * (K.H N (k3 X)).card ≤ 2 := by
    rcases one with e | e <;> rw [e] <;> linarith
  have h4 : ((K.FF N X).card : ℤ) ≤ 2 := le_trans (by exact_mod_cast hle) this
  have h3' : 3 ≤ (K.FF N X).card := h3
  omega

end BridgePlan.HalfB
