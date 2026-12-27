import P.Bridge.Finite.LCase3

/-!
# Lemma L, Case (3a): some positive point of `L` is inner (w4b l.1018–1030)

With `h` the largest positive inner point of `L = Q` and `d = m − h − 1`: every `t ∈ Q` with `t ≥ d`
has `t − d ∈ Q` (1); `V = Q ∩ [0, d) ⊆ [0, d − M]`; `V` is invariant under `+h` modulo `d`, is an
initial interval, `d ∣ h`, and `V = {0, 1}`; hence `ρ_d(B) ≤ 2`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

instance (q m : ℤ) (A B : Finset ℤ) : DecidablePred (LQ.outer q m A B) := fun x => by
  unfold LQ.outer; infer_instance

namespace C3

variable {l m a b p q z : ℤ} {A B : Finset ℤ} (c : C3 l m a b p q z A B)
include c

theorem case3a (hex : ∃ y ∈ B, 0 < y ∧ y < q ∧ ¬ LQ.outer q m A B y) : FewRuns A B m := by
  have h := c.lq
  have hq1 := h.hq1; have hq2 := h.hq2; have hmg := h.ld.m_ge
  have hM := c.hM; have hE := c.hE; have hzq := c.hzq; have hzm := c.hzF.2.1
  have hB0 : ∀ y ∈ B, 0 ≤ y := fun y hy => (h.ld.hB y hy).1
  have hFlow : ∀ y, 0 ≤ y → y < q → inF q m A y → y ∈ B := by
    intro y h0 h1 hy; by_contra hb; have := c.hzu y hy hb; omega
  have hFup : ∀ x, q ≤ x → x < m → inF q m A x → x = z := by
    intro x h0 h1 hx
    have hxq : x ≠ q := h.ne_q hx
    by_contra hne
    exact hne (c.hzu x hx (fun hb => by have := c.hQlow x hb h1; omega))
  -- the largest positive inner point `hh`
  set S := (Ico 1 q).filter (fun y => y ∈ B ∧ ¬ LQ.outer q m A B y) with hS
  have hne : S.Nonempty := by
    obtain ⟨y, hy, h0, hq, hin⟩ := hex
    exact ⟨y, mem_filter.2 ⟨mem_Ico.2 ⟨h0, hq⟩, hy, hin⟩⟩
  set hh := S.max' hne
  have hhS : hh ∈ S := S.max'_mem hne
  have hhmax : ∀ y ∈ S, y ≤ hh := fun y hy => S.le_max' y hy
  obtain ⟨hhI, hhB, hhin⟩ := mem_filter.1 hhS
  obtain ⟨hh1, hhq⟩ := mem_Ico.1 hhI
  have hmaxo : ∀ y ∈ B, hh < y → y < q → LQ.outer q m A B y := by
    intro y hy h1 h2
    by_contra hin
    have := hhmax y (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, h2⟩, hy, hin⟩)
    omega
  have hhF : inF q m A hh := h.inF_of_B hhB (by omega)
  -- `hh + 1 ∈ B`, outer
  have hh1F : inF q m A (hh + 1) := by
    have := h.F3 c.h1B (by omega) (by norm_num) hhB (by omega) (by omega) c.ho1 hhin
    rwa [Int.emod_eq_of_lt (by omega) (by omega), add_comm] at this
  have hh1q : hh + 1 < q := by
    have := h.ne_q hh1F; omega
  have hh1B : hh + 1 ∈ B := hFlow _ (by omega) hh1q hh1F
  have hh1o : LQ.outer q m A B (hh + 1) := hmaxo _ hh1B (by omega) hh1q
  set d := m - hh - 1 with hd
  have hdM : m - q + 1 ≤ d := by omega
  -- (1)
  have step1 : ∀ t ∈ B, t < m → d ≤ t → t - d ∈ B := by
    intro t ht htm hdt
    have htq := c.hQlow t ht htm
    have := h.F2_outer hh1F hh1o ht htm (by omega) (by omega)
    rw [emod_eq_of_dvd (r := t - d) (by omega) (by omega) ⟨1, by omega⟩] at this
    exact hFlow _ (by omega) (by omega) this
  have step1k : ∀ k : ℕ, ∀ t ∈ B, t < m → (k : ℤ) * d ≤ t → t - k * d ∈ B := by
    intro k
    induction k with
    | zero => intro t ht _ _; simpa using ht
    | succ k ih =>
      intro t ht htm hk
      push_cast at hk ⊢
      have := ih t ht htm (by nlinarith)
      have h2 := step1 _ this (by nlinarith) (by nlinarith)
      rwa [show t - k * d - d = t - (k + 1) * d by ring] at h2
  -- (2)
  have step2 : ∀ t ∈ B, t < m → d + 1 - (m - q) ≤ t → t ≤ d - 1 → t = d - (m - z) := by
    intro t ht htm h1 h2
    have := h.F2_outer hh1F hh1o ht htm (by omega) (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    have := hFup _ (by omega) (by omega) this
    omega
  -- (3) `d − E ∉ B`
  have hwB : d - (m - z) ∉ B := by
    intro hw
    have hwq := c.hQlow _ hw (by omega)
    have hz1F : ¬ inF q m A (z - 1) := by
      intro hF
      by_cases e : z - 1 = q
      · rw [e] at hF; exact h.q_notF hF
      · have := hFup _ (by omega) (by omega) hF; omega
    have hwin : ¬ LQ.outer q m A B (d - (m - z)) := by
      intro ho
      have := h.F3 hw (by omega) (by omega) hhB (by omega) (by omega) ho hhin
      rw [Int.emod_eq_of_lt (by omega) (by omega), show d - (m - z) + hh = z - 1 by omega] at this
      exact hz1F this
    by_cases hz : z = q + 1
    · have := h.F2_inner hhF (by omega) hhin hw (by omega) (Or.inl (by omega))
      rw [Int.emod_eq_of_lt (by omega) (by omega), show hh + (d - (m - z)) = q by omega] at this
      exact h.q_notF this
    · have := h.F3 c.h1B (by omega) (by norm_num) hw (by omega) (by omega) c.ho1 hwin
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
      have hne := h.ne_q this
      have hB' := hFlow _ (by omega) (by omega) this
      have := step2 _ hB' (by omega) (by omega) (by omega)
      omega
  -- (4) `V ⊆ [0, d − M]`
  have hV : ∀ t ∈ B, t ≤ d - 1 → t ≤ d - (m - q) := by
    intro t ht h1
    by_contra hc
    have := step2 t ht (by omega) (by omega) h1
    exact hwB (this ▸ ht)
  -- (5) `hh + V ⊆ Q`
  have hVc : ∀ t ∈ B, t ≤ d - 1 → hh + t ∈ B := by
    intro t ht h1
    have := hV t ht h1; have := hB0 t ht
    have h2 := h.F2_inner hhF (by omega) hhin ht (by omega) (Or.inl (by omega))
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
    exact hFlow _ (by omega) (by omega) h2
  -- (6) `hh ≥ d`
  have hhd : d ≤ hh := by
    obtain ⟨y, hy, hym, hyF⟩ := h.F1 hhF (by omega)
    have hyq := c.hQlow y hy hym
    have hy0 : y ≠ 0 := by
      intro e; rw [e, add_zero, Int.emod_eq_of_lt (by omega) (by omega)] at hyF; exact hyF hhF
    have hyin : ¬ LQ.outer q m A B y := by
      intro ho
      have := h.F3 hy hym hy0 hhB (by omega) (by omega) ho hhin
      rw [add_comm] at this; exact hyF this
    have hyh : y ≤ hh := by
      by_contra hc
      exact hyin (hmaxo y hy (by omega) hyq)
    have hyd : d ≤ y := by
      by_contra hc
      have := hVc y hy (by omega)
      rw [Int.emod_eq_of_lt (by have := hB0 y hy; omega) (by omega)] at hyF
      exact hyF (h.inF_of_B this (by omega))
    omega
  -- reductions modulo `d`
  have hmod : ∀ t ∈ B, t < m → t % d ∈ B := by
    intro t ht htm
    have := step1k (t / d).toNat t ht htm (by
      have := Int.ediv_mul_le t (show d ≠ 0 by omega)
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (hB0 t ht) (by omega))]; linarith)
    rwa [Int.toNat_of_nonneg (Int.ediv_nonneg (hB0 t ht) (by omega)),
      show t - t / d * d = t % d by rw [Int.emod_def]; ring] at this
  set V := (Ico 0 d).filter (· ∈ B) with hVdef
  have hmemV : ∀ t, t ∈ V ↔ 0 ≤ t ∧ t < d ∧ t ∈ B := by
    intro t; simp only [hVdef, mem_filter, mem_Ico, and_assoc]
  have hφ : ∀ t ∈ V, (hh + t) % d ∈ V := by
    intro t ht
    obtain ⟨h0, h1, hB⟩ := (hmemV t).1 ht
    have := hVc t hB (by omega)
    exact (hmemV _).2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      hmod _ this (by omega)⟩
  have hφsurj : V.image (fun t => (hh + t) % d) = V := by
    apply eq_of_subset_of_card_le
    · intro s hs; obtain ⟨t, ht, rfl⟩ := mem_image.1 hs; exact hφ t ht
    · rw [card_image_of_injOn]
      intro x hx y hy e
      obtain ⟨hx0, hx1, -⟩ := (hmemV x).1 hx
      obtain ⟨hy0, hy1, -⟩ := (hmemV y).1 hy
      simp only at e
      have : d ∣ (hh + x) - (hh + y) := Int.ModEq.dvd e.symm
      rw [show hh + x - (hh + y) = x - y by ring] at this
      exact eq_of_dvd_of_bounds hx0 hx1 hy0 hy1 this
  have h0V : (0 : ℤ) ∈ V := (hmemV 0).2 ⟨le_rfl, by omega, h.ld.h0B⟩
  -- (7) `d ∈ B`
  have hdB : d ∈ B := by
    rw [← hφsurj] at h0V
    obtain ⟨t, ht, e⟩ := mem_image.1 h0V
    obtain ⟨ht0, ht1, htB⟩ := (hmemV t).1 ht
    have hht := hVc t htB (by omega)
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero e
    have hk1 : 1 ≤ k := by
      by_contra hc; push Not at hc
      have : d * k ≤ 0 := by nlinarith
      omega
    have := step1k (k - 1).toNat (hh + t) hht (by have := hVc; omega) (by
      rw [Int.toNat_of_nonneg (by omega)]; nlinarith)
    rwa [Int.toNat_of_nonneg (by omega), show hh + t - (k - 1) * d = d by rw [hk]; ring] at this
  -- (8) `V` is down-closed
  have hdown : ∀ t ∈ B, 1 ≤ t → t ≤ d - 1 → t - 1 ∈ B := by
    intro t ht h1 h2
    have hht := hVc t ht h2
    have := hV t ht h2
    have ho := hmaxo _ hht (by omega) (by omega)
    have h3 := h.F2_outer (h.inF_of_B hht (by omega)) ho hdB (by omega) (by omega) (by omega)
    rw [emod_eq_of_dvd (r := t - 1) (by omega) (by omega) ⟨1, by omega⟩] at h3
    exact hFlow _ (by omega) (by omega) h3
  -- `f = max V`
  set f := V.max' ⟨0, h0V⟩
  have hfV : f ∈ V := V.max'_mem _
  have hfmax : ∀ t ∈ V, t ≤ f := fun t ht => V.le_max' t ht
  obtain ⟨hf0, hfd, hfB⟩ := (hmemV f).1 hfV
  have hfM := hV f hfB (by omega)
  have hint : ∀ t, 0 ≤ t → t ≤ f → t ∈ B := fun t h0 h1 =>
    pred_down (fun t => t ∈ B) f 0 hfB (fun w hw h1 h2 => hdown w hw (by omega) (by omega)) t h0 h1
  have hf1 : f + 1 ∉ B := by
    intro hb
    have := hfmax (f + 1) ((hmemV _).2 ⟨by omega, by omega, hb⟩)
    omega
  -- (9) `d ∣ hh`
  have hdh : hh % d = 0 := by
    by_contra hr
    have hrV : hh % d ∈ V := by
      have := hφ 0 h0V; rwa [add_zero] at this
    obtain ⟨hr0, hr1, hrB⟩ := (hmemV _).1 hrV
    have hrf := hfmax _ hrV
    have hpre : f + 1 - hh % d ∈ V :=
      (hmemV _).2 ⟨by omega, by omega, hint _ (by omega) (by omega)⟩
    have := hφ _ hpre
    have e : (hh + (f + 1 - hh % d)) % d = f + 1 := by
      rw [show hh + (f + 1 - hh % d) = (f + 1) + (hh - hh % d) by ring]
      have hdv : d ∣ hh - hh % d := dvd_sub_emod d hh
      rw [Int.add_emod, Int.emod_eq_zero_of_dvd hdv, add_zero, Int.emod_emod_of_dvd _ (dvd_refl _),
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e] at this
    exact hf1 ((hmemV _).1 this).2.2
  -- (10) `f ≤ 1`
  have hf : f ≤ 1 := by
    by_contra hf2; push Not at hf2
    have h2B : (2 : ℤ) ∈ B := hint 2 (by norm_num) (by omega)
    have hh2 := hVc 2 h2B (by omega)
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hdh
    have hk1 : 1 ≤ k := by
      by_contra hc; push Not at hc
      have : d * k ≤ 0 := by nlinarith
      omega
    have hd2 : d + 2 ∈ B := by
      have := step1k (k - 1).toNat (hh + 2) hh2 (by omega) (by
        rw [Int.toNat_of_nonneg (by omega)]; nlinarith)
      rwa [Int.toNat_of_nonneg (by omega), show hh + 2 - (k - 1) * d = d + 2 by rw [hk]; ring] at this
    have hhf := hVc f hfB (by omega)
    have ho := hmaxo _ hhf (by omega) (by omega)
    have h3 := h.F2_outer (h.inF_of_B hhf (by omega)) ho hd2 (by omega) (by omega) (by omega)
    rw [emod_eq_of_dvd (r := f + 1) (by omega) (by omega) ⟨1, by omega⟩] at h3
    exact hf1 (hFlow _ (by omega) (by omega) h3)
  -- (11) `ρ_d(B) ≤ 2`
  refine ⟨d, by omega, by omega, Or.inr ?_⟩
  apply zruns_le_three' B d 0 1 0
  intro w hw hwd
  have hw0 := hB0 w hw
  by_cases hwm : w = m
  · exfalso; apply hwd; rw [hwm, show m - d = hh + 1 by omega]; exact hh1B
  · have hwm' : w < m := by have := (h.ld.hB w hw).2; omega
    by_cases hdw : d ≤ w
    · exact absurd (step1 w hw hwm' hdw) hwd
    · have := hfmax w ((hmemV w).2 ⟨hw0, by omega, hw⟩)
      omega

end C3

end BridgePlan.Finite
