import P.Bridge.HalfB.TipsIdent
import P.Bridge.HalfB.PosC
import P.Bridge.HalfB.IntAP

/-!
# Block `HalfB`: tools for Proposition w8b-noshort

* `ap_char`, `prog_of_theta`, `commonProg_of_theta`: `θ_X = θ_Y = 0` with all counts `≥ 2` makes the three
  high-deficit sets progressions from `0` with one step (Lemma w8-apeq = `IntAP.common_step`).
* `small_counts_false`: counts `(1, 1, ≤ 2)` contradict Lemma w8b-pos (c).
* `long_struct`: equality in Lemma w8b-pos (b) for a long set with `P⁺ = 0`:
  `J_Y = {v ∈ [0, q] : D_Y − v ∈ F_Y}`, `D_Y = max F_Y`.
* `V_eq_of_d0`, `eq_of_parts`: equal parts give equal sides (as in `good_eq`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

theorem ap_char {H : Finset ℤ} {d : ℤ} (hd : 0 < d) {N : ℕ}
    (hH : H = (range N).image (fun j : ℕ => (0 : ℤ) + d * j)) (v : ℤ) :
    v ∈ H ↔ 0 ≤ v ∧ d ∣ v ∧ v ≤ d * ((N : ℤ) - 1) := by
  rw [hH, mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    have hj' : (j : ℤ) ≤ (N : ℤ) - 1 := by omega
    refine ⟨by positivity, ⟨j, by ring⟩, by
      have := mul_le_mul_of_nonneg_left hj' hd.le; linarith⟩
  · rintro ⟨h0, ⟨t, rfl⟩, h1⟩
    have ht0 : 0 ≤ t := by
      by_contra hn; push Not at hn
      have := mul_neg_of_pos_of_neg hd hn; linarith
    have ht1 : t ≤ (N : ℤ) - 1 := le_of_mul_le_mul_left h1 hd
    exact ⟨t.toNat, mem_range.2 (by omega), by rw [Int.toNat_of_nonneg ht0]; ring⟩

theorem min_H {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) (hne : (K.H n i).Nonempty) : (K.H n i).min' hne = 0 :=
  le_antisymm (min'_le _ _ (zero_mem_H hn i)) (le_min' _ _ _ (fun _ hv => H_nonneg hv))

/-- `θ_X = 0` with `h_Y, h_Z ≥ 2`: `H_Y`, `H_Z` are progressions from `0` with one step. -/
theorem prog_of_theta {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) (hth : K.th n i = 0)
    (hY : 2 ≤ K.h n (j3 i)) (hZ : 2 ≤ K.h n (k3 i)) :
    ∃ d > 0, (∀ v, v ∈ K.H n (j3 i) ↔ 0 ≤ v ∧ d ∣ v ∧ v ≤ d * (K.h n (j3 i) - 1)) ∧
      (∀ v, v ∈ K.H n (k3 i) ↔ 0 ≤ v ∧ d ∣ v ∧ v ≤ d * (K.h n (k3 i) - 1)) := by
  have hY' : 2 ≤ (K.H n (j3 i)).card := by unfold h at hY; omega
  have hZ' : 2 ≤ (K.H n (k3 i)).card := by unfold h at hZ; omega
  have hs : (K.H n (j3 i) + K.H n (k3 i)).card + 1 ≤ (K.H n (j3 i)).card + (K.H n (k3 i)).card := by
    unfold th FF h at hth; omega
  obtain ⟨d, hd, e1, e2⟩ := IntAP.common_step _ _ hY' hZ' hs
  rw [min_H hn] at e1 e2
  exact ⟨d, hd, fun v => by rw [ap_char hd e1 v]; rfl, fun v => by rw [ap_char hd e2 v]; rfl⟩

theorem step_unique {H : Finset ℤ} {d d' : ℤ} (hd : 0 < d) (hd' : 0 < d') {c : ℤ} (hc : 2 ≤ c)
    (h1 : ∀ v, v ∈ H ↔ 0 ≤ v ∧ d ∣ v ∧ v ≤ d * (c - 1))
    (h2 : ∀ v, v ∈ H ↔ 0 ≤ v ∧ d' ∣ v ∧ v ≤ d' * (c - 1)) : d = d' := by
  have a : d ∈ H := (h1 d).2 ⟨hd.le, dvd_refl _, by nlinarith⟩
  have b : d' ∈ H := (h2 d').2 ⟨hd'.le, dvd_refl _, by nlinarith⟩
  exact Int.dvd_antisymm hd.le hd'.le ((h1 d').1 b).2.1 ((h2 d).1 a).2.1

/-- `θ_X = θ_Y = 0` (`Y = j3 X`) with all counts `≥ 2`: common-step progression tips. -/
theorem commonProg_of_theta {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) (h1 : K.th n i = 0)
    (h2 : K.th n (j3 i) = 0) (hc : ∀ l, 2 ≤ K.h n l) : ∃ g ≥ 1, CommonProg K n g := by
  obtain ⟨d, hd, a1, a2⟩ := prog_of_theta hn i h1 (hc _) (hc _)
  obtain ⟨d', hd', b1, b2⟩ := prog_of_theta hn (j3 i) h2 (hc _) (hc _)
  rw [j3_k3] at b1
  rw [k3_j3] at b2
  have e := step_unique hd hd' (hc (k3 i)) a2 b1
  subst e
  refine ⟨d, hd, fun l v => ?_⟩
  fin_cases i <;> fin_cases l <;> simp only [j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.reduceAdd] at a1 a2 b1 b2 ⊢ <;> first | exact a1 v | exact a2 v | exact b2 v

/-- Counts `(1, 1, ≤ 2)` in any order contradict Lemma w8b-pos (c). -/
theorem small_counts_false [PlanHyps] {A B C : Finset (ZMod p)} [Fact p.Prime] (h : LowDensity.Extremal A B C)
    (hr : 10 ≤ LowDensity.trioR A B C) (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C))
    {n : ℤ} (hc : c.toConfig.CutHyp n) (hsmall : ∀ i, c.toConfig.h n (j3 i) * c.toConfig.h n (k3 i) ≤ 2) :
    False := by
  -- a side of maximal size
  obtain ⟨i, hY, hZ⟩ : ∃ i : Fin 3, (c.S (j3 i)).card ≤ (c.S i).card ∧
      (c.S (k3 i)).card ≤ (c.S i).card := by
    have a := (c.S 0).card; have b := (c.S 1).card
    rcases le_total (c.S 1).card (c.S 0).card with h1 | h1 <;>
      rcases le_total (c.S 2).card (c.S 0).card with h2 | h2 <;>
      rcases le_total (c.S 2).card (c.S 1).card with h3 | h3
    all_goals first
      | exact ⟨0, h1, h2⟩
      | exact ⟨1, h3, by simp only [k3, Fin.isValue, Fin.reduceAdd]; omega⟩
      | exact ⟨2, by simp only [j3, Fin.isValue, Fin.reduceAdd]; omega,
          by simp only [k3, Fin.isValue, Fin.reduceAdd]; omega⟩
  have h3 := F_card_ge_three h hr c hl hc i hY hZ
  have := card_add_le (s := c.toConfig.H n (j3 i)) (t := c.toConfig.H n (k3 i))
  have hs := hsmall i
  simp only [Config.h] at hs
  unfold FF at h3
  have : ((c.toConfig.H n (j3 i) + c.toConfig.H n (k3 i)).card : ℤ) ≤
      ((c.toConfig.H n (j3 i)).card : ℤ) * (c.toConfig.H n (k3 i)).card := by exact_mod_cast this
  omega

/-- **Equality in Lemma w8b-pos (b)** for a long set with `P⁺ = 0`. -/
theorem long_struct {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) (hlong : K.q < K.D i) (hP : K.Pp n i = 0)
    (heq : ((K.FF n i).card : ℤ) = K.m i + (K.JJ i).card) :
    K.D i ∈ K.FF n i ∧ (∀ s ∈ K.FF n i, s ≤ K.D i) ∧
      ∀ v, v ∈ K.JJ i ↔ 0 ≤ v ∧ v ≤ K.q ∧ K.D i - v ∈ K.FF n i := by
  classical
  have hm : K.m i = K.D i - K.q := rfl
  have hhigh := FF_high_card hc i
  rw [hP] at hhigh
  have hempty : (K.FF n i).filter (fun s' => K.D i < s') = ∅ := by
    rw [← card_eq_zero]; omega
  have hle : ∀ s ∈ K.FF n i, s ≤ K.D i := by
    intro s hs; by_contra hn; push Not at hn
    have : s ∈ (K.FF n i).filter (fun s' => K.D i < s') := mem_filter.2 ⟨hs, hn⟩
    rw [hempty] at this; simp at this
  -- split `F` at `m`
  set F1 := (K.FF n i).filter (fun s' => s' < K.m i)
  set F2 := (K.FF n i).filter (fun s' => ¬ s' < K.m i)
  have sp := card_filter_add_card_filter_not (s := K.FF n i) (fun s' => s' < K.m i)
  have c1 : (F1.card : ℤ) ≤ K.m i := by
    have : F1 ⊆ Icc 0 (K.m i - 1) := by
      intro a ha; rw [mem_filter] at ha; rw [mem_Icc]; exact ⟨FF_nonneg ha.1, by omega⟩
    have := card_le_card this
    rw [Int.card_Icc] at this
    have e : ((K.m i - 1 + 1 - 0).toNat : ℤ) = K.m i := by rw [Int.toNat_of_nonneg] <;> omega
    have : (F1.card : ℤ) ≤ ((K.m i - 1 + 1 - 0).toNat : ℤ) := by exact_mod_cast this
    omega
  have hsub : F2.image (fun s' => K.D i - s') ⊆ K.JJ i := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
    rw [mem_filter, not_lt] at hs
    exact FF_mid hs.1 hs.2 (hle s hs.1)
  have c2 : (F2.image (fun s' => K.D i - s')).card = F2.card :=
    card_image_of_injective _ (sub_right_injective)
  have c3 := card_le_card hsub
  have hJ : F2.image (fun s' => K.D i - s') = K.JJ i := by
    apply eq_of_subset_of_card_le hsub
    rw [c2]
    have sp' : ((F1.card : ℤ) + F2.card) = (K.FF n i).card := by exact_mod_cast sp
    have : ((K.JJ i).card : ℤ) ≤ F2.card := by linarith
    exact_mod_cast this
  refine ⟨?_, hle, fun v => ?_⟩
  · have h0 : (0 : ℤ) ∈ K.JJ i := zero_mem_JJ hc.q_nn i
    rw [← hJ] at h0
    obtain ⟨s, hs, hs0⟩ := mem_image.1 h0
    rw [show K.D i = s by omega]; exact (mem_filter.1 hs).1
  · constructor
    · intro hv
      have hv' := hv
      simp only [JJ, mem_filter, mem_Icc] at hv'
      rw [← hJ] at hv
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
      refine ⟨hv'.1.1, hv'.1.2, by rw [sub_sub_cancel]; exact (mem_filter.1 hs).1⟩
    · rintro ⟨h0, hq, hF⟩
      rw [← hJ]
      exact mem_image.2 ⟨K.D i - v, mem_filter.2 ⟨hF, by omega⟩, by ring⟩

/-- With `d_X = d_Y = 0` (`Y = j3 X`), the interiors of `X` and `Y` agree. -/
theorem V_eq_of_d0 {n : ℤ} (i : Fin 3) (dX : K.d n i = 0) (dY : K.d n (j3 i) = 0) {w : ℤ}
    (hw : w ∈ K.J n) : w ∈ K.V n i ↔ w ∈ K.V n (j3 i) := by
  have hw' : K.Qs - w ∈ K.J n := by simp only [J, mem_Icc] at hw ⊢; omega
  have rX := refl_of_d0 (K := K) dX hw'
  have rY := refl_of_d0 (K := K) dY hw
  rw [j3_k3, k3_j3] at rY
  rw [rY, rX, sub_sub_cancel, not_not]

/-- Equal parts give equal sides (`X = i`, `Y = j3 i`). -/
theorem eq_of_parts {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) (hL : K.L i = K.L (j3 i))
    (hlow : ∀ v, 0 ≤ v → v ≤ K.q → (v ∈ K.S i ↔ v ∈ K.S (j3 i)))
    (hPX : K.Pp n i = 0) (hPY : K.Pp n (j3 i) = 0)
    (hV : ∀ w ∈ K.J n, w ∈ K.V n i ↔ w ∈ K.V n (j3 i))
    (hH : ∀ v, v ∈ K.H n i ↔ v ∈ K.H n (j3 i)) : K.S i = K.S (j3 i) := by
  have hmeq : K.m i = K.m (j3 i) := by
    have e1 := K.L_sub_Qs i; have e2 := K.L_sub_Qs (j3 i); omega
  have hq := hc.q_nn
  have hQ := K.L_sub_Qs i
  have full : ∀ l : Fin 3, K.Pp n l = 0 → ∀ s, K.q + 1 ≤ s → s ≤ n - K.m l → s ∈ K.S l := by
    intro l hP s h1 h2; by_contra hs
    have : s ∈ (Icc (K.q + 1) (n - K.m l)) \ K.S l := mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hs⟩
    unfold Pp at hP
    have := card_pos.2 ⟨_, this⟩; omega
  ext s
  by_cases hs0 : 0 ≤ s ∧ s ≤ K.L i
  swap
  · constructor
    · intro h; have := K.sub i h; simp only [mem_Icc] at this; exact absurd this hs0
    · intro h; have := K.sub _ h; simp only [mem_Icc] at this; exact absurd ⟨this.1, by omega⟩ hs0
  obtain ⟨s0, sL⟩ := hs0
  by_cases c2 : s ≤ K.q
  · exact hlow s s0 c2
  by_cases c3 : s ≤ n - K.m i
  · exact ⟨fun _ => full _ hPY s (by omega) (by omega), fun _ => full _ hPX s (by omega) c3⟩
  by_cases c4 : s ≤ K.L i - n - 1
  · have hJ : K.L i - s ∈ K.J n := by simp only [J, mem_Icc]; omega
    rw [← mem_V_iff s0 sL hJ, ← mem_V_iff (n := n) (i := j3 i) s0 (by omega)
      (by rw [← hL]; exact hJ), ← hL]
    exact hV _ hJ
  · have hn : K.L i - s ≤ n := by omega
    rw [← mem_H_iff' (n := n) s0 sL hn, ← mem_H_iff' (n := n) (i := j3 i) s0 (by omega)
      (by rw [← hL]; exact hn), ← hL]
    exact hH _

end BridgePlan.HalfB.Config
