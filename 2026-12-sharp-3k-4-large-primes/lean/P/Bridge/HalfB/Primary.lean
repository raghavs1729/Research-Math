import P.Bridge.HalfB.IntegerHyp
import P.Bridge.HalfB.SeamStep1
import P.Bridge.HalfB.IntAP

/-!
# Block `HalfB`: Lemma w8b-primary in abstract form

w8b-s5.tex, Lemma w8b-primary (the primary bound) and its claim (tp5).

Abstract data: the high-deficit sets `H_B, H_C` (nonnegative, containing `0`, maxima `t_B, t_C`),
`m = m_A ≥ 1`, `P = P_A`, `ω_V`, `θ_V`; `x = α_A = t_B + t_C + 1 − m`, `ψ_V = t_V − ω_V`. Inputs (`PAx`):
`m ∉ H_B + H_C`, at most `P` sums above `m` (Lemma w8b-pos (b)), `ω_V ≤ 2h_V − 2`, the paths of
Lemma w8b-five (g) (`ω_V ≤ v + 2|H_V ∩ (v, ∞)|` for `0 ≤ v ≤ t_V − max(0, x)`, as `α_A` is the
largest), Lemma w8b-five (c) (`2h_V ≥ 1 + P + θ_V`) and (d) (`θ_B, θ_C` not both `0`).
* `consec`: a subset of `[m+1, m+k−1]` with more than `k/2` elements has two consecutive integers.
* `tp5`: (tp5), using `IntegerLemma` (the paper's Lemma integer) and the equality case of integer
  Cauchy–Davenport (`IntAP.common_step`, the paper's Lemma w8-apeq).
* `primary`: `χ = 2P − x + 2(ψ_B + ψ_C) ≥ 0`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Primary

open Local

/-- A subset of `[m + 1, m + k − 1]` with more than `k / 2` elements has two consecutive integers. -/
theorem consec {R : Finset ℤ} {m k : ℤ} (hR : ∀ w ∈ R, m + 1 ≤ w ∧ w ≤ m + k - 1)
    (hne : R.Nonempty) (hk : k < 2 * (R.card : ℤ)) : ∃ a, a ∈ R ∧ a + 1 ∈ R := by
  by_contra hno
  push Not at hno
  have hd : Disjoint R (R.image (· + 1)) := by
    rw [disjoint_left]; intro a ha hb
    obtain ⟨b, hb', rfl⟩ := mem_image.1 hb; exact hno b hb' ha
  have hs : R ∪ R.image (· + 1) ⊆ Icc (m + 1) (m + k) := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · have := hR w hw; exact mem_Icc.2 ⟨this.1, by omega⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hw; have := hR b hb; exact mem_Icc.2 ⟨by omega, by omega⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective 1), Int.card_Icc] at hc
  obtain ⟨a, ha⟩ := hne
  have := hR a ha
  have : ((m + k + 1 - (m + 1)).toNat : ℤ) = k := by rw [Int.toNat_of_nonneg (by omega)]; ring
  omega

theorem max_eq {H : Finset ℤ} {t : ℤ} (hne : H.Nonempty) (ht : t ∈ H) (hle : ∀ w ∈ H, w ≤ t) :
    H.max' hne = t := le_antisymm (max'_le _ _ _ hle) (le_max' _ _ ht)

theorem min_eq {H : Finset ℤ} (hne : H.Nonempty) (h0 : (0 : ℤ) ∈ H) (hnn : ∀ w ∈ H, 0 ≤ w) :
    H.min' hne = 0 := le_antisymm (min'_le _ _ h0) (le_min' _ _ _ hnn)

theorem cnt_pos {H : Finset ℤ} {t v : ℤ} (ht : t ∈ H) (h : v < t) : 1 ≤ cnt H v := by
  unfold cnt
  have : 0 < (H.filter (fun w => v < w)).card := card_pos.2 ⟨t, mem_filter.2 ⟨ht, h⟩⟩
  omega

/-- With two consecutive integers in `V`, `gcd(U − U + V − V) = 1`. -/
theorem gcd_one {U V : Finset ℤ} (hU : U.Nonempty) {a : ℤ} (ha : a ∈ V) (ha1 : a + 1 ∈ V) :
    (U - U + (V - V)).gcd id = 1 := by
  obtain ⟨u, hu⟩ := hU
  have h1 : (1 : ℤ) ∈ U - U + (V - V) :=
    mem_add.2 ⟨0, mem_sub.2 ⟨u, hu, u, hu, by ring⟩, 1, mem_sub.2 ⟨a + 1, ha1, a, ha, by ring⟩, by ring⟩
  have hd : (U - U + (V - V)).gcd id ∣ 1 := Finset.gcd_dvd h1
  have hn : 0 ≤ (U - U + (V - V)).gcd id := by
    have := Finset.normalize_gcd (s := U - U + (V - V)) (f := id)
    rw [← Int.abs_eq_normalize] at this
    rw [← this]; exact abs_nonneg _
  exact Int.eq_one_of_dvd_one hn hd

/-- A progression from `0` containing two consecutive integers has step `1`. -/
theorem step_one {H : Finset ℤ} {d : ℤ} (hd : 0 < d)
    (hH : H = (range H.card).image (fun j : ℕ => (0 : ℤ) + d * j)) {b : ℤ} (hb : b ∈ H)
    (hb1 : b + 1 ∈ H) : ∀ w ∈ H, w ≤ H.card - 1 := by
  rw [hH] at hb hb1
  obtain ⟨j1, -, e1⟩ := mem_image.1 hb
  obtain ⟨j2, -, e2⟩ := mem_image.1 hb1
  have : d * ((j2 : ℤ) - j1) = 1 := by linarith
  have hd1 : d = 1 := Int.eq_one_of_mul_eq_one_right hd.le this
  intro w hw
  rw [hH] at hw
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
  rw [mem_range] at hj
  have : (j : ℤ) ≤ (range H.card).card - 1 := by rw [card_range]; omega
  rw [hd1, card_range] at *
  omega

/-- **(tp5)**: if `R ⊆ [m+1, m+k−1]` has `2|R| > k`, the `|H_B + R| ≤ P` sums and `P ≤ 2h − 1`, then
`P ≥ min(t + |R|, h + 2|R| − 2)`. -/
theorem tp5 (hI : IntegerLemma) {HB R : Finset ℤ} {t m k P : ℤ} (h0 : (0 : ℤ) ∈ HB)
    (hnn : ∀ w ∈ HB, 0 ≤ w) (ht : t ∈ HB) (hle : ∀ w ∈ HB, w ≤ t)
    (hR : ∀ w ∈ R, m + 1 ≤ w ∧ w ≤ m + k - 1) (hne : R.Nonempty) (hk : k < 2 * (R.card : ℤ))
    (hP : ((HB + R).card : ℤ) ≤ P) (hP2 : P ≤ 2 * HB.card - 1) :
    t + R.card ≤ P ∨ (HB.card : ℤ) + 2 * R.card - 2 ≤ P := by
  classical
  have hBne : HB.Nonempty := ⟨0, h0⟩
  obtain ⟨a, ha, ha1⟩ := consec hR hne hk
  have hcd := cd_card hBne hne
  have hrh : (R.card : ℤ) ≤ HB.card := by linarith
  by_cases hs : ((HB + R).card : ℤ) ≤ HB.card + 2 * R.card - 3
  swap
  · right; push Not at hs; linarith
  left
  have hdB : HB.max' hBne - HB.min' hBne = t := by rw [max_eq hBne ht hle, min_eq hBne h0 hnn]; ring
  have hmin : min (HB.card : ℤ) R.card = R.card := min_eq_right hrh
  -- the translate case
  have trans_case : (R.card : ℤ) = HB.card → t + R.card ≤ P := by
    intro hrc
    have hs2 : (HB + R).card + 1 ≤ HB.card + R.card := by
      have : ((HB + R).card : ℤ) = 2 * HB.card - 1 := by linarith
      omega
    rcases (show HB.card = 1 ∨ 2 ≤ HB.card by have := hBne.card_pos; omega) with h1 | h2
    · have : t = 0 := by
        obtain ⟨u, hu⟩ := card_eq_one.1 h1
        rw [hu] at ht h0; rw [mem_singleton] at ht h0; omega
      rw [this]; push_cast [h1] at hrc hcd ⊢; linarith
    · obtain ⟨d, hd, e1, e2⟩ := IntAP.common_step HB R h2 (by omega) hs2
      rw [min_eq hBne h0 hnn] at e1
      have hR1 : ∀ w ∈ R, ∃ j : ℕ, w = R.min' hne + d * j := by
        intro w hw
        have := hw
        rw [e2] at this
        obtain ⟨j, -, hj⟩ := mem_image.1 this
        exact ⟨j, hj.symm⟩
      obtain ⟨j1, hj1⟩ := hR1 a ha
      obtain ⟨j2, hj2⟩ := hR1 _ ha1
      have : d * ((j2 : ℤ) - j1) = 1 := by linarith
      have hd1 : d = 1 := Int.eq_one_of_mul_eq_one_right hd.le this
      have htle : t ≤ HB.card - 1 := by
        have := ht
        rw [e1] at this
        obtain ⟨j, hj, hj'⟩ := mem_image.1 this
        rw [mem_range] at hj
        rw [← hj', hd1]; push_cast; omega
      linarith
  rcases le_total (R.max' hne - R.min' hne) (HB.max' hBne - HB.min' hBne) with hdi | hdi
  · -- `U = H_B`, `V = R`
    by_cases hT : ∃ c : ℤ, R = HB.image (· + c)
    · obtain ⟨c, hc⟩ := hT
      apply trans_case
      rw [hc, card_image_of_injective _ (add_left_injective c)]
    · have := hI HB R hBne hne (gcd_one hBne ha ha1) hdi 0 (by rw [if_neg hT]) (by
        rw [Nat.cast_min]; omega)
      rw [hdB] at this
      linarith [this.1]
  · -- `U = R`, `V = H_B`
    by_cases hT : ∃ c : ℤ, HB = R.image (· + c)
    · obtain ⟨c, hc⟩ := hT
      apply trans_case
      rw [hc, card_image_of_injective _ (add_left_injective c)]
    · have hg : (R - R + (HB - HB)).gcd id = 1 := by
        rw [add_comm]; exact gcd_one hBne ha ha1
      have := hI R HB hne hBne hg hdi 0 (by rw [if_neg hT]) (by
        rw [add_comm R HB, Nat.cast_min]; push_cast; omega)
      rw [hdB, add_comm R HB] at this
      linarith [this.2.1]

/-- The inputs of the primary bound. -/
structure PAx (HB HC : Finset ℤ) (tB tC m P ωB ωC θB θC : ℤ) : Prop where
  sB : (0 : ℤ) ∈ HB ∧ (∀ w ∈ HB, 0 ≤ w) ∧ tB ∈ HB ∧ ∀ w ∈ HB, w ≤ tB
  sC : (0 : ℤ) ∈ HC ∧ (∀ w ∈ HC, 0 ≤ w) ∧ tC ∈ HC ∧ ∀ w ∈ HC, w ≤ tC
  m1 : 1 ≤ m
  nm : m ∉ HB + HC
  up : ups HB HC m ≤ P
  oB : ωB ≤ 2 * HB.card - 2
  oC : ωC ≤ 2 * HC.card - 2
  pB : ∀ v : ℤ, 0 ≤ v → v ≤ tB - max 0 (tB + tC + 1 - m) → ωB ≤ v + 2 * cnt HB v
  pC : ∀ v : ℤ, 0 ≤ v → v ≤ tC - max 0 (tB + tC + 1 - m) → ωC ≤ v + 2 * cnt HC v
  cB : 1 + P + θB ≤ 2 * HB.card
  cC : 1 + P + θC ≤ 2 * HC.card
  θB0 : 0 ≤ θB
  θC0 : 0 ≤ θC
  dd : ¬ (θB = 0 ∧ θC = 0)

/-- The sums `H_B + (H_C ∩ (m, ∞))` exceed `m`: there are at most `ups` of them. -/
theorem sum_R_le {HB HC : Finset ℤ} {m : ℤ} (hnn : ∀ w ∈ HB, 0 ≤ w) :
    ((HB + HC.filter (fun w => m < w)).card : ℤ) ≤ ups HB HC m := by
  unfold ups
  exact_mod_cast card_le_card fun s hs => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    have := hnn a ha; have := (mem_filter.1 hb).2
    exact mem_filter.2 ⟨add_mem_add ha (mem_filter.1 hb).1, by omega⟩

/-- The case `t_B < m < t_C` (the roles of `B, C` are fixed). -/
theorem case_mixed (hI : IntegerLemma) {HB HC : Finset ℤ} {tB tC m P ωB ωC θB θC : ℤ}
    (ax : PAx HB HC tB tC m P ωB ωC θB θC) (h1 : tB < m) (h2 : m < tC) :
    2 * (ωB + ωC - m + 1) ≤ (tB + tC + 1 - m) + 2 * P := by
  obtain ⟨⟨zB, nnB, tmB, ltB⟩, ⟨zC, nnC, tmC, ltC⟩, m1, nm, up, oB, oC, pB, pC, cB, cC, θB0, θC0, -⟩ := ax
  have tB0 := nnB _ tmB
  -- `l + r_0 ≤ P`, `l ≤ t + 1 − h`, `h + r_0 − 1 ≤ P`, `r_0 ≤ k − 1`
  have c2 := cnt_le_ups' (H' := HC) tmB nm (u := m - tB - 1) (by omega)
  have lg := low_le_gaps nnB ltB tB0 nm
  have cp := cnt_pred (H := HC) (m := m) zB (by rw [add_comm]; exact nm)
  have hr1 : 1 ≤ cnt HC m := cnt_pos tmC h2
  have cd := cd_ups nnB ⟨_, zB⟩ hr1
  have rk : cnt HC m ≤ tC - m := cnt_le_width ltC m h2.le
  have hcard : (HB.card : ℤ) ≤ tB + 1 := card_le_top nnB ltB tB0
  -- path for `C` at `v = m − t − 1`
  have pc := pC (m - tB - 1) (by omega) (by
    have : max 0 (tB + tC + 1 - m) = tB + tC + 1 - m := max_eq_right (by omega)
    rw [this]; omega)
  by_contra hcon
  push Not at hcon
  have hP2 : P ≤ 2 * (HB.card : ℤ) - 1 := by linarith
  have hd1 : tB + (tC - m + 1) + 2 * |tB - 2 * HB.card + 2| < 2 * P := by
    rcases abs_cases (tB - 2 * (HB.card : ℤ) + 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  have h4 : 2 * P < tB + 4 * cnt HC m - (tC - m + 1) := by omega
  have hk3 : |tB - 2 * (HB.card : ℤ) + 2| + 3 ≤ tC - m + 1 := by omega
  have hP3 : P ≤ HB.card + 2 * cnt HC m - 3 := by
    rcases abs_cases (tB - 2 * (HB.card : ℤ) + 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hk3 <;> omega
  -- (tp5)
  have hRne : (HC.filter (fun w => m < w)).Nonempty := ⟨tC, mem_filter.2 ⟨tmC, h2⟩⟩
  have e : ((HC.filter (fun w => m < w)).card : ℤ) = cnt HC m := rfl
  have t5 := tp5 hI zB nnB tmB ltB (R := HC.filter (fun w => m < w)) (m := m) (k := tC - m + 1)
    (fun w hw => by have := ltC w (mem_filter.1 hw).1; have := (mem_filter.1 hw).2; omega)
    hRne (by rw [e]; omega) (le_trans (sum_R_le nnB) up) hP2
  rw [e] at t5
  omega

/-- **Lemma w8b-primary**: `χ = 2P − α_A + 2(ψ_B + ψ_C) ≥ 0`. -/
theorem primary (hI : IntegerLemma) {HB HC : Finset ℤ} {tB tC m P ωB ωC θB θC : ℤ}
    (ax : PAx HB HC tB tC m P ωB ωC θB θC) :
    0 ≤ 2 * P - (tB + tC + 1 - m) + 2 * ((tB - ωB) + (tC - ωC)) := by
  have ax' := ax
  obtain ⟨⟨zB, nnB, tmB, ltB⟩, ⟨zC, nnC, tmC, ltC⟩, m1, nm, up, oB, oC, pB, pC, cB, cC, θB0, θC0,
    dd⟩ := ax
  have tB0 := nnB _ tmB; have tC0 := nnC _ tmC
  have P0 : 0 ≤ P := le_trans (by unfold ups; positivity) up
  -- `x ≤ 0`
  by_cases hx0 : tB + tC + 1 - m ≤ 0
  · have mx : max 0 (tB + tC + 1 - m) = 0 := max_eq_left hx0
    have a := pB tB tB0 (by omega); have b := pC tC tC0 (by omega)
    rw [cnt_top ltB] at a; rw [cnt_top ltC] at b
    omega
  push Not at hx0
  have mx : max 0 (tB + tC + 1 - m) = tB + tC + 1 - m := max_eq_right hx0.le
  suffices 2 * (ωB + ωC - m + 1) ≤ (tB + tC + 1 - m) + 2 * P by omega
  have tBm : tB ≠ m := fun h => nm (by rw [← h, show tB = tB + 0 by ring]; exact add_mem_add tmB zC)
  have tCm : tC ≠ m := fun h => nm (by rw [← h, show tC = 0 + tC by ring]; exact add_mem_add zB tmC)
  rcases lt_or_gt_of_ne tBm with h1 | h1 <;> rcases lt_or_gt_of_ne tCm with h2 | h2
  · -- `t_B, t_C < m`
    have a := pB (m - tC - 1) (by omega) (by omega)
    have b := pC (m - tB - 1) (by omega) (by omega)
    have c1 := cnt_le_ups (H := HB) tmC nm (u := m - tC - 1) (by omega)
    have c2 := cnt_le_ups' (H' := HC) tmB nm (u := m - tB - 1) (by omega)
    have pr := pair_le ltB ltC nm (by omega)
    omega
  · exact case_mixed hI ax' h1 h2
  · -- `t_C < m < t_B`: exchange `B, C`
    have ax2 : PAx HC HB tC tB m P ωC ωB θC θB :=
      ⟨⟨zC, nnC, tmC, ltC⟩, ⟨zB, nnB, tmB, ltB⟩, m1, by rw [add_comm]; exact nm,
        by rw [ups_comm]; exact up, oC, oB, fun v h0 hv => pC v h0 (by rw [mx]; rw [show tC + tB + 1 - m = tB + tC + 1 - m by ring, mx] at hv; omega),
        fun v h0 hv => pB v h0 (by rw [mx]; rw [show tC + tB + 1 - m = tB + tC + 1 - m by ring, mx] at hv; omega), cC, cB, θC0, θB0,
        fun h => dd ⟨h.2, h.1⟩⟩
    have := case_mixed hI ax2 h2 h1
    omega
  · -- `t_B, t_C > m`
    have lp := low_pair nnB nnC (by omega) nm
    have cpB := cnt_pred (H := HB) (m := m) zC nm
    have cpC := cnt_pred (H := HC) (m := m) zB (by rw [add_comm]; exact nm)
    have rBk : cnt HB m ≤ tB - m := cnt_le_width ltB m h1.le
    have rCk : cnt HC m ≤ tC - m := cnt_le_width ltC m h2.le
    have rB1 : 1 ≤ cnt HB m := cnt_pos tmB h1
    have rC1 : 1 ≤ cnt HC m := cnt_pos tmC h2
    -- `P ≥ h_B + 3 r_C − k_C − 1` and symmetrically
    have claim : ∀ {H1 H2 : Finset ℤ} {t1 t2 θ1 θ2 : ℤ}, (0 : ℤ) ∈ H1 → (∀ w ∈ H1, 0 ≤ w) →
        t1 ∈ H1 → (∀ w ∈ H1, w ≤ t1) → t2 ∈ H2 → (∀ w ∈ H2, w ≤ t2) → m < t2 → m < t1 →
        ups H1 H2 m ≤ P → 1 + P + θ1 ≤ 2 * H1.card → 1 + P + θ2 ≤ 2 * H2.card →
        (H1.card : ℤ) + H2.card - 1 ≤ t1 + cnt H2 m → 0 ≤ θ1 → 0 ≤ θ2 → ¬ (θ1 = 0 ∧ θ2 = 0) →
        (H1.card : ℤ) + 3 * cnt H2 m - (t2 - m + 1) - 1 ≤ P := by
      intro H1 H2 t1 t2 θ1 θ2 z1 nn1 tm1 lt1 tm2 lt2 m2 m1' up' c1 c2 hb t0 t0' d'
      have hRne : (H2.filter (fun w => m < w)).Nonempty := ⟨t2, mem_filter.2 ⟨tm2, m2⟩⟩
      have hr1 : 1 ≤ cnt H2 m := cnt_pos tm2 m2
      have cd := cd_ups nn1 ⟨_, z1⟩ hr1
      have rk := cnt_le_width lt2 m m2.le
      by_cases hk : 2 * cnt H2 m ≤ t2 - m + 1
      · omega
      push Not at hk
      have t5 := tp5 hI z1 nn1 tm1 lt1 (R := H2.filter (fun w => m < w)) (m := m) (k := t2 - m + 1)
        (fun w hw => by have := lt2 w (mem_filter.1 hw).1; have := (mem_filter.1 hw).2; omega)
        hRne (by unfold cnt at hk; omega) (le_trans (sum_R_le nn1) up') (by omega)
      have e : ((H2.filter (fun w => m < w)).card : ℤ) = cnt H2 m := rfl
      rw [e] at t5
      rcases t5 with t5 | t5
      · exfalso; apply d'; constructor <;> omega
      · omega
    have hBC : (HB.card : ℤ) + HC.card - 1 ≤ tB + cnt HC m := by omega
    have hCB : (HC.card : ℤ) + HB.card - 1 ≤ tC + cnt HB m := by omega
    have q1 := claim zB nnB tmB ltB tmC ltC h2 h1 up cB cC hBC θB0 θC0 dd
    have q2 := claim zC nnC tmC ltC tmB ltB h1 h2 (by rw [ups_comm]; exact up) cC cB hCB θC0 θB0
      (fun h => dd ⟨h.2, h.1⟩)
    omega

end BridgePlan.HalfB.Primary
