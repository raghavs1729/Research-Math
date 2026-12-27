import P.Bridge.HalfB.TwoC

/-!
# Block `HalfB`: Lemma w8b-twosides, case `q > 0`, (i) `Σσ = 0`

w8b-s4.tex, Lemma w8b-twosides (i). With all `σ_V = 0` the three sets agree on `[0, q]` with a set `S`
that is the complement of its reflection `q − S` and closed under sums at most `q`; `1 ∉ S`,
`q − 1 ∈ S`; the counts are equal, `u_V = 1`, `β'_V = θ_V = 0`, `D_V = 2h − 1 ≥ 3`; `q ≥ 3` forces
`2, 3 ∈ S` and then `q ∈ S`; `q = 1` makes `F_X = [0, 2h − 3] ∪ {2h − 1}`, not a progression although
`θ_X = 0` (`IntAP.common_step`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

theorem iff_of_sg_zero (hq : 0 ≤ K.q) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (h0 : K.sg Z = 0) {j : ℤ} (hj0 : 0 ≤ j) (hjq : j ≤ K.q) : j ∈ K.S X ↔ K.q - j ∉ K.S Y := by
  constructor
  · intro hx hy
    exact K.avoid_perm hXY hYZ hXZ hx hy (K.zero_mem Z) ⟨0, by ring⟩
  · intro hy
    by_contra hx
    have hc := K.cover hq hXY hYZ hXZ
    rw [h0] at hc
    have : ((Icc 0 K.q).filter (fun j => j ∉ K.S X ∧ K.q - j ∉ K.S Y)).Nonempty :=
      ⟨j, mem_filter.2 ⟨mem_Icc.2 ⟨hj0, hjq⟩, hx, hy⟩⟩
    have := card_pos.2 this
    omega

/-- A one-element high-deficit set is `{0}`. -/
theorem H_eq_zero {n : ℤ} (hn : 0 ≤ n) {V : Fin 3} (h1 : K.h n V = 1) : K.H n V = {0} := by
  have h0 := zero_mem_H (K := K) hn V
  unfold h at h1
  obtain ⟨a, ha⟩ := card_eq_one.1 (by exact_mod_cast h1)
  rw [ha] at h0 ⊢; rw [mem_singleton] at h0; rw [h0]

/-- **Lemma w8b-twosides (i)**: `q ≥ 1` and all `σ_V = 0` is impossible. -/
theorem case_i {n : ℤ} (hc : K.CutHyp n) (hq1 : 1 ≤ K.q) (hsg : ∀ V, K.sg V = 0)
    (hbet : ∀ V, 0 ≤ K.bet n V) (hlam : ∀ V, 0 ≤ K.lam n V) (hDodd : ∃ V, 1 ≤ K.D V)
    (hF3 : ∃ V, 3 ≤ (K.FF n V).card) : False := by
  classical
  have hq : 0 ≤ K.q := by omega
  have hn := hc.n_nn
  -- the sides agree on `[0, q]`
  have eqv : ∀ V, ∀ j, 0 ≤ j → j ≤ K.q → (j ∈ K.S V ↔ j ∈ K.S 0) := by
    intro V j hj0 hjq
    by_cases hV : V = 0
    · rw [hV]
    · obtain ⟨W, hW1, hW2⟩ := third3 V 0
      rw [K.iff_of_sg_zero hq (Ne.symm hW1) hW2 hV (hsg _) hj0 hjq,
        K.iff_of_sg_zero hq (show (0 : Fin 3) ≠ W from Ne.symm hW2) hW1 (Ne.symm hV) (hsg _) hj0 hjq]
  have iff01 := fun j (h0 : 0 ≤ j) (h1 : j ≤ K.q) =>
    K.iff_of_sg_zero hq (show (0 : Fin 3) ≠ 1 by decide) (by decide) (by decide) (hsg 2) h0 h1
  -- closure under sums, `q ∉ S`, `1 ∉ S`, `q − 1 ∈ S`
  have hclos : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ K.q → a ∈ K.S 0 → b ∈ K.S 0 → a + b ∈ K.S 0 := by
    intro a b ha hb hab haS hbS
    have hb2 : b ∈ K.S 2 := (eqv 2 b hb (by omega)).2 hbS
    rw [iff01 (a + b) (by omega) hab]
    intro hy
    exact K.avoid3 0 haS (show K.q - (a + b) ∈ K.S (j3 0) from hy) (show b ∈ K.S (k3 0) from hb2) (by ring)
  have hqS : K.q ∉ K.S 0 := fun h =>
    K.avoid3 0 h (K.zero_mem (j3 0)) (K.zero_mem (k3 0)) (by ring)
  have h1S : (1 : ℤ) ∉ K.S 0 := by
    intro h1
    have : ∀ j : ℕ, (j : ℤ) ≤ K.q → (j : ℤ) ∈ K.S 0 := by
      intro j
      induction j with
      | zero => intro _; simpa using K.zero_mem 0
      | succ j ih =>
        intro hj
        have := hclos j 1 (by positivity) (by norm_num) (by push_cast at hj; omega) (ih (by omega)) h1
        push_cast; exact this
    exact hqS (by have := this K.q.toNat (by rw [Int.toNat_of_nonneg hq]); rwa [Int.toNat_of_nonneg hq] at this)
  have hq1S : K.q - 1 ∈ K.S 0 := by
    rw [iff01 (K.q - 1) (by omega) (by omega)]
    rw [show K.q - (K.q - 1) = 1 by ring]
    intro h; exact h1S ((eqv 1 1 (by norm_num) hq1).1 h)
  have hq1V : ∀ V, K.q - 1 ∈ K.S V := fun V => (eqv V _ (by omega) (by omega)).2 hq1S
  -- `s_V = s`, `2s = q + 1`
  have hsV : ∀ V, K.s V = K.s 0 := by
    intro V
    unfold s
    congr 2
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hxq⟩
      have := (mem_Icc.1 (K.sub V hx)).1
      exact ⟨(eqv V x this hxq).1 hx, hxq⟩
    · rintro ⟨hx, hxq⟩
      have := (mem_Icc.1 (K.sub 0 hx)).1
      exact ⟨(eqv V x this hxq).2 hx, hxq⟩
  have h2s : 2 * K.s 0 = K.q + 1 := by
    have := hsg 0; unfold sg at this; have := hsV (j3 0); have := hsV (k3 0); linarith
  -- `u_V ≥ 1` when `D_V ≥ 1`
  have hu1 : ∀ V, 1 ≤ K.D V → 1 ≤ K.uu' V := by
    intro V hV
    unfold uu'
    have : (K.q - 1) ∈ (K.S V).filter (fun x => max 0 (K.q - K.D V) ≤ x ∧ x ≤ K.q) :=
      mem_filter.2 ⟨hq1V V, max_le (by omega) (by omega), by omega⟩
    exact_mod_cast card_pos.2 ⟨_, this⟩
  -- all `P⁺ = 0`
  have hoC := K.oC hc hc.D_nn
  have th0 := fun V => th_nonneg (K := K) hn V
  have pp0 := fun V => Pp_nonneg (K := K) n V
  have u0 := fun V => K.uu'_nonneg V
  obtain ⟨V0, hV0⟩ := hDodd
  have hu0 := hu1 V0 hV0
  have hPp : ∀ V, K.Pp n V = 0 := by
    intro V
    have hsum : K.uu' 0 + K.uu' 1 + K.uu' 2 ≥ 1 := by
      fin_cases V0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hu0 <;>
        linarith [u0 0, u0 1, u0 2]
    have := hbet 0; have := hbet 1; have := hbet 2; have := hlam 0; have := hlam 1; have := hlam 2
    have := th0 0; have := th0 1; have := th0 2; have := pp0 0; have := pp0 1; have := pp0 2
    rw [hsg 0, hsg 1, hsg 2] at hoC
    fin_cases V <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega
  -- `D_V = 2h_V − 1 − β'_V` and (*) `2h_V − h_j − h_k + 1 ≥ β'_V + u_V + θ_V`
  have hP : ∀ V, K.P n V = K.s 0 := fun V => by
    have := P_split hc V; rw [hPp V, hsV V] at this; linarith
  have hD : ∀ V, K.D V = 2 * K.h n V - 1 - K.bet n V := fun V => by
    have := oA hc.window V
    simp only [Ptot, hP] at this
    linarith
  have hstar : ∀ V, K.bet n V + K.uu' V + K.th n V ≤ 2 * K.h n V - K.h n (j3 V) - K.h n (k3 V) + 1 := by
    intro V
    have := factC hc V (hPp V)
    rw [hD V] at this
    unfold th; linarith
  have h1 := fun V => one_le_h (K := K) hn V
  -- equal counts
  obtain ⟨Vm, -, hVm⟩ := exists_min_image univ (fun V => K.h n V) univ_nonempty
  have hall : ∀ V, K.h n V = K.h n Vm := by
    by_contra hne
    push Not at hne
    obtain ⟨V1, hV1⟩ := hne
    have hlt : K.h n Vm < K.h n V1 := lt_of_le_of_ne (hVm V1 (mem_univ _)) (Ne.symm hV1)
    have hj := hVm (j3 Vm) (mem_univ _); have hk := hVm (k3 Vm) (mem_univ _)
    have hstrict : 2 * K.h n Vm - K.h n (j3 Vm) - K.h n (k3 Vm) ≤ -1 := by
      have : V1 = Vm ∨ V1 = j3 Vm ∨ V1 = k3 Vm := by fin_cases Vm <;> fin_cases V1 <;> simp [j3, k3]
      rcases this with rfl | rfl | rfl
      · omega
      · omega
      · omega
    have := hstar Vm
    have := hbet Vm; have := u0 Vm; have := th0 Vm
    have hDm : 1 ≤ K.D Vm := by rw [hD Vm]; linarith [h1 Vm]
    have := hu1 Vm hDm
    linarith
  set hh := K.h n Vm with hhh
  -- `h ≥ 2`
  have hh2 : 2 ≤ hh := by
    by_contra hc2; push Not at hc2
    obtain ⟨V3, hV3⟩ := hF3
    have e1 : K.H n (j3 V3) = {0} := H_eq_zero hn (by rw [hall]; linarith [h1 Vm])
    have e2 : K.H n (k3 V3) = {0} := H_eq_zero hn (by rw [hall]; linarith [h1 Vm])
    unfold FF at hV3; rw [e1, e2] at hV3; simp at hV3
  -- `u = 1`, `β' = θ = 0`, `D = 2h − 1`
  have key : ∀ V, K.uu' V = 1 ∧ K.bet n V = 0 ∧ K.th n V = 0 ∧ K.D V = 2 * hh - 1 := by
    intro V
    have := hstar V; rw [hall V, hall (j3 V), hall (k3 V)] at this
    have hb := hbet V; have hu := u0 V; have ht := th0 V
    have hDV : 1 ≤ K.D V := by rw [hD V, hall V]; linarith
    have := hu1 V hDV
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hD V, hall V]; linarith
  -- `q` is odd; `q ≥ 3` is impossible
  rcases le_or_gt 3 K.q with hq3 | hq3
  · -- `q − 2, q − 3 ∉ S`, so `2, 3 ∈ S`
    have hmiss : ∀ j, 2 ≤ j → j ≤ 3 → K.q - j ∉ K.S 0 := by
      intro j hj2 hj3 hjS
      obtain ⟨hu, -, -, hD0⟩ := key 0
      unfold uu' at hu
      have hsub : ({K.q - 1, K.q - j} : Finset ℤ) ⊆
          (K.S 0).filter (fun x => max 0 (K.q - K.D 0) ≤ x ∧ x ≤ K.q) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.2 ⟨hq1S, max_le (by omega) (by omega), by omega⟩
        · exact mem_filter.2 ⟨hjS, max_le (by omega) (by omega), by omega⟩
      have := card_le_card hsub
      rw [card_pair (by omega)] at this
      omega
    have hmem : ∀ j, 2 ≤ j → j ≤ 3 → j ∈ K.S 0 := by
      intro j hj2 hj3
      rw [iff01 j (by omega) (by omega)]
      intro h; exact hmiss j hj2 hj3 ((eqv 1 _ (by omega) (by omega)).1 h)
    -- every integer of `[2, q]` is in `S`
    have : ∀ j : ℕ, 2 ≤ j → (j : ℤ) ≤ K.q → (j : ℤ) ∈ K.S 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj2 hjq
        rcases (show j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | hj4
        · exact hmem 2 (by norm_num) (by norm_num)
        · exact hmem 3 (by norm_num) (by norm_num)
        · have := hclos ((j - 2 : ℕ) : ℤ) 2 (by positivity) (by norm_num) (by push_cast [show 2 ≤ j by omega]; omega)
            (ih (j - 2) (by omega) (by omega) (by push_cast [show 2 ≤ j by omega]; omega))
            (hmem 2 (by norm_num) (by norm_num))
          push_cast [show 2 ≤ j by omega] at this
          rwa [show (j : ℤ) - 2 + 2 = j by ring] at this
    exact hqS (by have := this K.q.toNat (by omega) (by rw [Int.toNat_of_nonneg hq]);
                  rwa [Int.toNat_of_nonneg hq] at this)
  -- `q = 1`
  have hq1' : K.q = 1 := by omega
  have hs1 : K.s 0 = 1 := by omega
  -- `F_0 = [0, 2h − 1] ∖ {2h − 2}`
  obtain ⟨hu0', hb0, ht0, hD0⟩ := key 0
  have hm0 : K.m 0 = 2 * hh - 2 := by simp only [m]; rw [hD0, hq1']; ring
  have hFsub : K.FF n 0 ⊆ (Icc 0 (2 * hh - 1)).erase (2 * hh - 2) := by
    intro s hs
    have hhigh := FF_high_card hc 0
    rw [hPp 0] at hhigh
    have hsD : s ≤ K.D 0 := by
      by_contra hlt; push Not at hlt
      have : 0 < ((K.FF n 0).filter (fun s' => K.D 0 < s')).card := card_pos.2 ⟨s, mem_filter.2 ⟨hs, hlt⟩⟩
      omega
    refine mem_erase.2 ⟨fun e => ?_, mem_Icc.2 ⟨FF_nonneg hs, by rw [← hD0]; exact hsD⟩⟩
    apply FF_hole hs
    rw [e, hm0, sub_self]; exact K.zero_mem 0
  have hFc : ((K.FF n 0).card : ℤ) = 2 * hh - 1 := by
    have := ht0; unfold th at this; rw [hall (j3 0), hall (k3 0)] at this; linarith
  have hFeq : K.FF n 0 = (Icc 0 (2 * hh - 1)).erase (2 * hh - 2) := by
    apply eq_of_subset_of_card_le hFsub
    rw [card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
    have : ((2 * hh - 1 + 1 - 0).toNat : ℤ) = 2 * hh := by rw [Int.toNat_of_nonneg (by omega)]; ring
    omega
  have h1F : (1 : ℤ) ∈ K.FF n 0 := by
    rw [hFeq]; exact mem_erase.2 ⟨by omega, mem_Icc.2 ⟨by norm_num, by omega⟩⟩
  -- `θ_0 = 0`: `H_1, H_2` are progressions with one step `d`, so `F_0` consists of multiples of `d`
  have hc1 : 2 ≤ (K.H n (j3 0)).card := by have := hall (j3 0); unfold h at this; omega
  have hc2 : 2 ≤ (K.H n (k3 0)).card := by have := hall (k3 0); unfold h at this; omega
  have hsum : (K.H n (j3 0) + K.H n (k3 0)).card + 1 ≤ (K.H n (j3 0)).card + (K.H n (k3 0)).card := by
    have := ht0; unfold th FF h at this; omega
  obtain ⟨d, hd, hA, hB⟩ := IntAP.common_step _ _ hc1 hc2 hsum
  have hmin : ∀ V, (K.H n V).min' (card_pos.1 (by have := h1 V; unfold h at this; omega)) = 0 := by
    intro V
    apply le_antisymm (min'_le _ _ (zero_mem_H hn V))
    exact le_min' _ _ _ (fun v hv => H_nonneg hv)
  have hmulA : ∀ v ∈ K.H n (j3 0), d ∣ v := by
    intro v hv
    rw [hA] at hv
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    rw [hmin]; exact ⟨j, by ring⟩
  have hmulB : ∀ v ∈ K.H n (k3 0), d ∣ v := by
    intro v hv
    rw [hB] at hv
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    rw [hmin]; exact ⟨j, by ring⟩
  have hd1 : d = 1 := by
    obtain ⟨a, ha, b, hb, e⟩ := mem_add.1 h1F
    have : d ∣ 1 := by rw [← e]; exact dvd_add (hmulA a ha) (hmulB b hb)
    have := Int.eq_one_of_dvd_one hd.le this
    exact this
  -- then `2h − 2 = (h − 1) + (h − 1) ∈ F_0`
  have hlast : ∀ V, V = j3 0 ∨ V = k3 0 → hh - 1 ∈ K.H n V := by
    intro V hV
    have hV' : K.H n V = (range (K.H n V).card).image
        (fun j : ℕ => (K.H n V).min' (card_pos.1 (by have := h1 V; unfold h at this; omega)) + d * j) := by
      rcases hV with rfl | rfl
      · exact hA
      · exact hB
    rw [hV']
    refine mem_image.2 ⟨(hh - 1).toNat, mem_range.2 ?_, ?_⟩
    · have := hall V; unfold h at this; omega
    · rw [hmin, hd1, Int.toNat_of_nonneg (by omega)]; ring
  have : 2 * hh - 2 ∈ K.FF n 0 :=
    mem_add.2 ⟨hh - 1, hlast _ (Or.inl rfl), hh - 1, hlast _ (Or.inr rfl), by ring⟩
  rw [hFeq] at this
  exact (mem_erase.1 this).1 rfl

end BridgePlan.HalfB.Config
