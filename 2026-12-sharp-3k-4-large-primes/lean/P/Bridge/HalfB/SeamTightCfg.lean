import P.Bridge.HalfB.SeamProf

/-!
# Block `HalfB`: the tight seam colourings of a configuration at a negative lift

Helpers for Proposition w8b-seam, Step 3:
* `Tight.card_H_G`: `|H| + g = t + 1`; `Tight.Pair.blanks_ge`: Lemma w8b-colour with `v = t`
  (at least `t − 2g` blanks); `Tight.prof_eq` (gap type, Step 2 (iii)): `k − j` is red iff `j` is
  blue.
* `contact_len`: the contact bound (w8b-K) as a bound on `Q − y − z` for interior deficits `y, z`.
* `runs_side_le`: the runs of a side in the lift's direction are at most the ordinary runs of the
  integer set.
-/

open Finset

namespace BridgePlan.HalfB

open LowDensity

namespace Tight

variable {H : Finset ℤ} {t k : ℤ} {blue red : Finset ℤ}

theorem card_H_G (hH : ∀ w ∈ H, 0 ≤ w) (hle : ∀ w ∈ H, w ≤ t) (h0 : (0 : ℤ) ∈ H) (ht : 0 ≤ t) :
    (H.card : ℤ) + (G H t).card = t + 1 := by
  have e : H = insert 0 ((Icc 1 t).filter (· ∈ H)) := by
    ext w; simp only [mem_insert, mem_filter, mem_Icc]
    constructor
    · intro hw; have := hH w hw; have := hle w hw
      rcases (show w = 0 ∨ 1 ≤ w by omega) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, hle w hw⟩, hw⟩
    · rintro (rfl | ⟨-, h⟩)
      · exact h0
      · exact h
  have hn : (0 : ℤ) ∉ (Icc 1 t).filter (· ∈ H) := by simp
  have h1 := card_filter_add_card_filter_not (s := Icc 1 t) (· ∈ H)
  have h2 : ((Icc 1 t).card : ℤ) = t := by rw [Int.card_Icc]; omega
  have h3 : (G H t) = (Icc 1 t).filter (fun u => ¬ u ∈ H) := rfl
  have hc : H.card = ((Icc 1 t).filter (· ∈ H)).card + 1 := by
    conv_lhs => rw [e]
    exact card_insert_of_notMem hn
  rw [hc, h3]
  push_cast
  have : (((Icc 1 t).filter (· ∈ H)).card : ℤ) + ((Icc 1 t).filter (fun u => ¬ u ∈ H)).card =
    (Icc 1 t).card := by exact_mod_cast h1
  omega

theorem Pair.blanks_ge {β ρ : ℤ} (P : Pair H t k blue red β ρ) :
    t - 2 * ((G H t).card : ℤ) ≤ (blanks k blue red).card := by
  have hgc := P.good_card
  have : ((Icc 1 t).filter (fun u => u ∈ H ∨ Pair.J t β ρ u ∈ H)).card ≤ (Icc 1 t).card :=
    card_le_card (filter_subset _ _)
  rw [Int.card_Icc] at this
  have := P.good_le_blanks
  have := P.col.t1
  omega

/-- Gap type: `k − j` is red iff `j` is blue. -/
theorem prof_eq (c : Col H t k blue red)
    (ht : ((blanks k blue red).card : ℤ) + 2 * (G H t).card ≤ t) (hk : t + 1 ≤ k)
    (hne : (G H t).Nonempty) {j : ℤ} (hj0 : 0 ≤ j) (hjk : j ≤ k) : (k - j ∈ red ↔ j ∈ blue) := by
  rcases (show k = t + 1 ∨ t + 2 ≤ k by omega) with he | he
  · have r := (tight_c c ht he (j := k - j) (by omega) (by omega)).2
    have b := (tight_c c ht he hj0 hjk).1
    rw [r, b]
    constructor
    · rintro (h | h)
      · left; omega
      · right; exact h
    · rintro (h | h)
      · left; omega
      · right; exact h
  · obtain ⟨-, -, hk2, hj⟩ := tight_d c ht he hne
    rw [(hj (k - j) (by omega) (by omega)).2, (hj j hj0 hjk).1]
    omega

end Tight

variable {p : ℕ} [Fact p.Prime]

/-- The contact bound (w8b-K) as a bound on interior deficits. -/
theorem contact_len [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (i : Fin 3) :
    ∃ y ∈ c.toConfig.V N (j3 i), ∃ z ∈ c.toConfig.V N (k3 i),
      c.toConfig.t N i + 1 - max (c.toConfig.aa N (j3 i)) (c.toConfig.aa N (k3 i)) ≤
        c.toConfig.Qs - y - z := by
  classical
  set K := c.toConfig with hK
  have hN := hf.N_pos
  have hn : 0 ≤ N := hN.le
  obtain ⟨y, hy, z, hz, hy0, hz0, hmin⟩ := seam6 h hr c hl hf (j3 i) (k3 i) (by fin_cases i <;> decide)
  have tY := H_small c hf _ _ (Config.t_mem (K := K) hn (j3 i))
  have tZ := H_small c hf _ _ (Config.t_mem (K := K) hn (k3 i))
  have hmin' : c.L (j3 i) - K.t N (j3 i) ≤ y + z ∨ c.L (k3 i) - K.t N (k3 i) ≤ y + z := by
    rcases le_total (c.L (j3 i) - K.t N (j3 i)) (c.L (k3 i) - K.t N (k3 i)) with e | e
    · left; rw [min_eq_left e] at hmin; exact hmin
    · right; rw [min_eq_right e] at hmin; exact hmin
  have hQs : K.Qs = c.L i + c.L (j3 i) + c.L (k3 i) - p - c.q := by
    simp only [Config.Qs, hK, HalfAI.LiftCfg.toConfig]
    fin_cases i <;> simp [j3, k3] <;> ring
  have hq1 : -N ≤ 16 * c.q := by have := neg_abs_le c.q; linarith
  have hq2 : 16 * c.q ≤ N := by have := le_abs_self c.q; linarith
  obtain ⟨a1, a2, a3, a4⟩ := path_arith p N (c.L i) (c.L (j3 i)) (c.L (k3 i)) y z _ _ c.q hN hf.Np
    (hf.L_lo i) (hf.L_lo _) (hf.L_lo _) (hf.L_hi i) (hf.L_hi _) (hf.L_hi _)
    (hf.core _ y hy hy0) (hf.core _ z hz hz0) tY tZ hq1 hq2 hmin'
  rw [← hQs] at a2 a4
  have hyV : c.L (j3 i) - y ∈ K.V N (j3 i) := by
    have hb := c.sub _ y hy
    exact (Config.mem_V_iff (K := K) hb.1 hb.2 (by simp only [Config.J, mem_Icc]; exact ⟨a1, a2⟩)).2 hy
  have hzV : c.L (k3 i) - z ∈ K.V N (k3 i) := by
    have hb := c.sub _ z hz
    exact (Config.mem_V_iff (K := K) hb.1 hb.2 (by simp only [Config.J, mem_Icc]; exact ⟨a3, a4⟩)).2 hz
  refine ⟨_, hyV, _, hzV, ?_⟩
  have eY : K.aa N (j3 i) = K.t N (k3 i) + K.t N i + 1 - K.m (j3 i) := by
    simp only [Config.aa, Config.j3_k3, Config.k3_j3]
  have eZ : K.aa N (k3 i) = K.t N i + K.t N (j3 i) + 1 - K.m (k3 i) := by
    simp only [Config.aa, Config.j3_k3', Config.k3_k3]
  have mY : K.m (j3 i) = K.Qs - c.L (j3 i) := by
    have := K.L_sub_Qs (j3 i); have e : K.L (j3 i) = c.L (j3 i) := rfl; omega
  have mZ : K.m (k3 i) = K.Qs - c.L (k3 i) := by
    have := K.L_sub_Qs (k3 i); have e : K.L (k3 i) = c.L (k3 i) := rfl; omega
  have m1 := le_max_left (K.aa N (j3 i)) (K.aa N (k3 i))
  have m2 := le_max_right (K.aa N (j3 i)) (K.aa N (k3 i))
  rcases hmin' with e | e <;> omega

/-- Runs of a side in the lift's direction are at most the ordinary runs of the integer set. -/
theorem runs_side_le {A B C : Finset (ZMod p)} (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ i, runs (side A B C i) d ≤ zruns (c.S i) 1 := by
  classical
  obtain ⟨d, hd, t, hX, -⟩ := hl
  refine ⟨d, hd, fun i => ?_⟩
  unfold runs zruns
  rw [hX i]
  have hsub : ((c.S i).image (fun z : ℤ => d * (z : ZMod p) + t i)).filter
      (fun x => x - d ∉ (c.S i).image (fun z : ℤ => d * (z : ZMod p) + t i)) ⊆
      ((c.S i).filter (fun z => z - 1 ∉ c.S i)).image (fun z : ℤ => d * (z : ZMod p) + t i) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx1
    refine mem_image.2 ⟨z, mem_filter.2 ⟨hz, fun h => hx2 (mem_image.2 ⟨z - 1, h, ?_⟩)⟩, rfl⟩
    push_cast; ring
  exact le_trans (card_le_card hsub) card_image_le

end BridgePlan.HalfB
