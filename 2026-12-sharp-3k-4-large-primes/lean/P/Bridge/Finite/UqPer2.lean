import P.Bridge.Finite.UqPer

/-!
# UNEQUAL: Lemma `lem:uneqper`, the proof
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

namespace UD

variable {m l a b : ℤ} {A B : Finset ℤ} (h : UD m l a b A B)
include h

set_option maxHeartbeats 1600000 in
/-- Type (IV) in Lemma `lem:uneqper`: the count of the paper. -/
theorem per_IV (hKn : KneserRes) {K hh pu pv : ℤ} (hK0 : 0 < K) (hKm : K ∣ m)
    (hhdef : hh = m / K) (hh2 : 2 ≤ hh)
    (hpu : pu = hh * ((resid A K).card : ℤ)) (hpv : pv = hh * ((resid B K).card : ℤ))
    (hia : (A.card : ℤ) ≤ pu) (hjb : ((resid B m).card : ℤ) ≤ pv)
    (hSUV : resid (resid A K + resid B K) K = resid (A + B) K)
    (hSap : ∀ g, 0 < g → g < K → ∃ c ∈ resid (A + B) K, (c + g) % K ∉ resid (A + B) K)
    (hv3 : 3 ≤ (resid B K).card)
    (hS : ((resid (A + B) K).card : ℤ) + 1 = (resid A K).card + (resid B K).card)
    (hijb : (pu - A.card) + (pv - (resid B m).card) + betaR (A + B) m A ≤ hh)
    (hIV : ((resid (resid A K + resid B K) K).card : ℤ) + 1 = K ∧
      ∀ x ∈ resid A K, ∀ y ∈ resid B K, ∃ x' ∈ resid A K, ∃ y' ∈ resid B K, x' ≠ x ∧
        (x' + y') % K = (x + y) % K) : False := by
  classical
  have hm := h.mpos
  have hb0 := h.beta_nonneg
  have hcQ := h.cQ
  have hcA := h.cA
  have hab := h.hab
  have ha := h.ha
  obtain ⟨hIVc, hrep⟩ := hIV
  rw [hSUV] at hIVc
  have hUb : ∀ x ∈ resid A K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hVb : ∀ x ∈ resid B K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hSb : ∀ x ∈ resid (A + B) K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have h0V : (0 : ℤ) ∈ resid B K := mem_resid.2 ⟨0, h.h0B, by simp⟩
  have hUS : resid A K ⊆ resid (A + B) K := fun x hx => by
    rw [← hSUV]
    exact mem_resid.2 ⟨x + 0, add_mem_add hx h0V, by
      rw [add_zero, Int.emod_eq_of_lt (hUb x hx).1 (hUb x hx).2]⟩
  have hCc : (((resid (A + B) K) \ resid A K).card : ℤ) = (resid B K).card - 1 := by
    rw [card_sdiff_of_subset hUS]
    have := card_le_card hUS
    push_cast [this]
    omega
  have hCA : ∀ c ∈ resid (A + B) K \ resid A K, ∀ s ∈ A, s % K ≠ c := fun c hc s hs e =>
    (mem_sdiff.1 hc).2 (by rw [← e]; exact mem_resid.2 ⟨s, hs, rfl⟩)
  have hCb : ∀ c ∈ resid (A + B) K \ resid A K, 0 ≤ c ∧ c < K := fun c hc => hSb c (mem_sdiff.1 hc).1
  have hbeta := beta_ge (A + B) A _ hm hK0 hKm hCb hCA
  rw [← hhdef] at hbeta
  have hrep2 : ∀ c ∈ resid (A + B) K \ resid A K, ∃ x ∈ resid A K, ∃ y ∈ resid B K,
      ∃ x' ∈ resid A K, ∃ y' ∈ resid B K, x' ≠ x ∧ y' ≠ y ∧ (x + y) % K = c ∧ (x' + y') % K = c := by
    intro c hc
    have hcS := (mem_sdiff.1 hc).1
    rw [← hSUV] at hcS
    obtain ⟨w, hw, rfl⟩ := mem_resid.1 hcS
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
    obtain ⟨x', hx', y', hy', hne, e⟩ := hrep x hx y hy
    refine ⟨x, hx, y, hy, x', hx', y', hy', hne, fun hyy => hne ?_, rfl, e⟩
    rw [hyy] at e
    have e2 : x' ≡ x [ZMOD K] := Int.ModEq.add_right_cancel' _ e
    unfold Int.ModEq at e2
    rwa [Int.emod_eq_of_lt (hUb x' hx').1 (hUb x' hx').2,
      Int.emod_eq_of_lt (hUb x hx).1 (hUb x hx).2] at e2
  obtain ⟨X, hX⟩ : ∃ t : ℤ, t = 2 * hh - 2 - ((pu - A.card) + (pv - (resid B m).card)) := ⟨_, rfl⟩
  have hcls : ∀ c ∈ resid (A + B) K \ resid A K,
      X ≤
        2 * ((((A + B).filter (fun t => t % K = c)).card : ℤ) - hh) := by
    intro c hc
    obtain ⟨x, hx, y, hy, x', hx', y', hy', hne, hne', e1, e2⟩ := hrep2 c hc
    have t1 := h.tc_ge hK0 hKm hx hy
    have t2 := h.tc_ge hK0 hKm hx' hy'
    rw [e1] at t1; rw [e2] at t2
    have p1 := h.pair_miss_A hK0 hKm hx hx' (Ne.symm hne)
    have p2 := h.pair_miss_Q hK0 hKm hy hy' (Ne.symm hne')
    rw [← hhdef, ← hpu] at p1
    rw [← hhdef, ← hpv] at p2
    omega
  have hsum := Finset.sum_le_sum hcls
  rw [sum_const, nsmul_eq_mul, ← Finset.mul_sum, hCc] at hsum
  obtain ⟨v', hv'⟩ : ∃ t : ℤ, t = (resid B K).card := ⟨_, rfl⟩
  rw [← hv'] at hsum
  obtain ⟨ssum, hssum⟩ : ∃ t : ℤ, t = ∑ c ∈ resid (A + B) K \ resid A K,
      ((((A + B).filter (fun t => t % K = c)).card : ℤ) - hh) := ⟨_, rfl⟩
  rw [← hssum] at hsum hbeta
  have hX0 : 0 ≤ X := by omega
  have hv3' : 3 ≤ v' := by rw [hv']; exact_mod_cast hv3
  have p3 : 0 ≤ (v' - 3) * X := mul_nonneg (by omega) hX0
  have e3 : (v' - 1) * X = (v' - 3) * X + 2 * X := by ring
  have hhh : hh = 2 := by
    have : hh ≤ 2 := by linarith only [p3, e3, hsum, hbeta, hijb, hX, hb0]
    omega
  rw [hhh] at hpu hpv hhdef hijb hX
  have hv6 : 6 ≤ v' := by rw [hv']; omega
  have p6 : 0 ≤ (v' - 6) * X := mul_nonneg (by omega) hX0
  have e6 : (v' - 1) * X = (v' - 6) * X + 5 * X := by ring
  have hXle : X ≤ 0 := by linarith only [p6, e6, hsum, hbeta, hijb, hX, hb0]
  have hb00 : betaR (A + B) m A = 0 := by omega
  have dfb : ∀ x ∈ resid A K, ∀ y ∈ resid B K, (x + y) % K ∉ resid A K →
      ((A.filter (fun z => z % K = x)).card : ℤ) + ((resid B m).filter (fun z => z % K = y)).card ≤ 3 := by
    intro x hx y hy hn
    have := h.fib_le hK0 hKm (hUb x hx) (hVb y hy)
      (fun s hs e => hn (by rw [← e]; exact mem_resid.2 ⟨s, hs, rfl⟩))
    rw [← hhdef] at this; omega
  have hDu := h.defic_A hK0 hKm
  rw [← hhdef, ← hpu] at hDu
  have hDv := h.defic_Q hK0 hKm
  rw [← hhdef, ← hpv] at hDv
  rcases (show (pu - A.card = 0 ∧ pv - (resid B m).card = 2) ∨ (pu - A.card = 1 ∧
      pv - (resid B m).card = 1) ∨ (pu - A.card = 2 ∧ pv - (resid B m).card = 0) by omega) with
      ⟨ei, ej⟩ | ⟨ei, ej⟩ | ⟨ei, ej⟩
  · -- `j = 2`: a full fibre of `Q` over `y ≠ 0` stabilizes `U`, and `S` is periodic
    have fullA : ∀ x ∈ resid A K, 2 ≤ ((A.filter (fun z => z % K = x)).card : ℤ) := fun x hx => by
      have := h.one_miss_A hK0 hKm hx; rw [← hhdef, ← hpu] at this; omega
    obtain ⟨y, hyV, hyD⟩ := exists_mem_notMem_of_card_lt_card
      (s := (resid B K).filter (fun y => (((resid B m).filter (fun z => z % K = y)).card : ℤ) < 2))
      (t := (resid B K).erase 0) (by rw [card_erase_of_mem h0V]; omega)
    obtain ⟨hy0, hy⟩ := mem_erase.1 hyV
    have hyfull : 2 ≤ (((resid B m).filter (fun z => z % K = y)).card : ℤ) := by
      by_contra hc; exact hyD (mem_filter.2 ⟨hy, by omega⟩)
    have hst : ∀ x ∈ resid A K, (x + y) % K ∈ resid A K := fun x hx => by
      by_contra hc; have := dfb x hx y hy hc; have := fullA x hx; omega
    obtain ⟨c, hc, hc'⟩ := hSap y (by have := (hVb y hy).1; omega) (hVb y hy).2
    apply hc'
    rw [← hSUV] at hc ⊢
    obtain ⟨w, hw, rfl⟩ := mem_resid.1 hc
    obtain ⟨x, hx, y'', hy'', rfl⟩ := mem_add.1 hw
    refine mem_resid.2 ⟨(x + y) % K + y'', add_mem_add (hst x hx) hy'', ?_⟩
    rw [emod_add_emod', emod_add_emod']; congr 1; ring
  · -- `i = j = 1`
    have hDu1 : ((resid A K).filter
        (fun x => ((A.filter (fun z => z % K = x)).card : ℤ) < 2)).card ≤ 1 := by omega
    have hDv1 : ((resid B K).filter
        (fun y => (((resid B m).filter (fun z => z % K = y)).card : ℤ) < 2)).card ≤ 1 := by omega
    have hdef : ∀ x ∈ resid A K, ∀ y ∈ resid B K, (x + y) % K ∉ resid A K →
        x ∈ (resid A K).filter (fun x => ((A.filter (fun z => z % K = x)).card : ℤ) < 2) ∨
        y ∈ (resid B K).filter (fun y => (((resid B m).filter (fun z => z % K = y)).card : ℤ) < 2) := by
      intro x hx y hy hn
      by_contra hc
      push Not at hc
      have := dfb x hx y hy hn
      have h1 : ¬ ((A.filter (fun z => z % K = x)).card : ℤ) < 2 := fun h' => hc.1 (mem_filter.2 ⟨hx, h'⟩)
      have h2 : ¬ (((resid B m).filter (fun z => z % K = y)).card : ℤ) < 2 :=
        fun h' => hc.2 (mem_filter.2 ⟨hy, h'⟩)
      omega
    have hsplit : ∀ c ∈ resid (A + B) K \ resid A K,
        ∃ α ∈ (resid A K).filter (fun x => ((A.filter (fun z => z % K = x)).card : ℤ) < 2),
        ∃ β' ∈ (resid B K).filter (fun y => (((resid B m).filter (fun z => z % K = y)).card : ℤ) < 2),
        ∃ y ∈ resid B K, ∃ x ∈ resid A K, (α + y) % K = c ∧ (x + β') % K = c := by
      intro c hc
      obtain ⟨x, hx, y, hy, x', hx', y', hy', hne, hne', e1, e2⟩ := hrep2 c hc
      have hcU := (mem_sdiff.1 hc).2
      have d1 := hdef x hx y hy (by rw [e1]; exact hcU)
      have d2 := hdef x' hx' y' hy' (by rw [e2]; exact hcU)
      rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2
      · exact absurd (card_le_one.1 hDu1 x d1 x' d2) (Ne.symm hne)
      · exact ⟨x, d1, y', d2, y, hy, x', hx', e1, e2⟩
      · exact ⟨x', d2, y, d1, y', hy', x, hx, e2, e1⟩
      · exact absurd (card_le_one.1 hDv1 y d1 y' d2) (Ne.symm hne')
    obtain ⟨c0, hc0⟩ : (resid (A + B) K \ resid A K).Nonempty := by rw [← card_pos]; omega
    obtain ⟨α, hα, β', hβ', -, -, -, -, -, -⟩ := hsplit c0 hc0
    have hαU := (mem_filter.1 hα).1
    have hβV := (mem_filter.1 hβ').1
    have hDuα : ∀ z ∈ (resid A K).filter (fun x => ((A.filter (fun z => z % K = x)).card : ℤ) < 2),
        z = α := fun z hz => card_le_one.1 hDu1 z hz α hα
    have hDvβ : ∀ z ∈ (resid B K).filter
        (fun y => (((resid B m).filter (fun z => z % K = y)).card : ℤ) < 2), z = β' :=
      fun z hz => card_le_one.1 hDv1 z hz β' hβ'
    have hβ0 : β' ≠ 0 := by
      intro e
      obtain ⟨-, -, β'', hβ'', -, -, x, hx, -, e2⟩ := hsplit c0 hc0
      rw [hDvβ β'' hβ'', e, add_zero, Int.emod_eq_of_lt (hUb x hx).1 (hUb x hx).2] at e2
      exact (mem_sdiff.1 hc0).2 (e2 ▸ hx)
    have hαC : ∀ c ∈ resid (A + B) K \ resid A K, ∃ y ∈ resid B K, (α + y) % K = c := by
      intro c hc
      obtain ⟨α', hα', -, -, y, hy, -, -, e1, -⟩ := hsplit c hc
      exact ⟨y, hy, by rw [← hDuα α' hα']; exact e1⟩
    have hinj : Set.InjOn (fun y => (α + y) % K) (resid B K : Set ℤ) := by
      intro y hy y' hy' e
      simp only at e
      have e2 : y ≡ y' [ZMOD K] := Int.ModEq.add_left_cancel' α e
      unfold Int.ModEq at e2
      rwa [Int.emod_eq_of_lt (hVb y hy).1 (hVb y hy).2,
        Int.emod_eq_of_lt (hVb y' hy').1 (hVb y' hy').2] at e2
    have hIm : ((resid B K).image (fun y => (α + y) % K)).card = (resid B K).card :=
      card_image_of_injOn hinj
    have hsub : insert α (resid (A + B) K \ resid A K) ⊆ (resid B K).image (fun y => (α + y) % K) := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_image.2 ⟨0, h0V, by rw [add_zero, Int.emod_eq_of_lt (hUb _ hαU).1 (hUb _ hαU).2]⟩
      · obtain ⟨y, hy, e⟩ := hαC z hz; exact mem_image.2 ⟨y, hy, e⟩
    have hαC' : α ∉ resid (A + B) K \ resid A K := fun hc => (mem_sdiff.1 hc).2 hαU
    have heq := eq_of_subset_of_card_le hsub (by rw [hIm, card_insert_of_notMem hαC']; omega)
    have hc1 : (α + β') % K ∈ insert α (resid (A + B) K \ resid A K) := by
      rw [heq]; exact mem_image.2 ⟨β', hβV, rfl⟩
    have hc2 : (α + β') % K ∈ resid (A + B) K \ resid A K := by
      rcases mem_insert.1 hc1 with e | e
      · exfalso; apply hβ0
        have e' : (α + β') % K = (α + 0) % K := by
          rw [add_zero, Int.emod_eq_of_lt (hUb _ hαU).1 (hUb _ hαU).2]; exact e
        have e2 : β' ≡ 0 [ZMOD K] := Int.ModEq.add_left_cancel' α e'
        unfold Int.ModEq at e2
        rwa [Int.emod_eq_of_lt (hVb _ hβV).1 (hVb _ hβV).2, Int.zero_emod] at e2
      · exact e
    obtain ⟨x', hx', y', hy', hne, e⟩ := hrep α hαU β' hβV
    have hy'ne : y' ≠ β' := by
      intro e'
      apply hne
      rw [e'] at e
      have e2 : x' ≡ α [ZMOD K] := Int.ModEq.add_right_cancel' _ e
      unfold Int.ModEq at e2
      rwa [Int.emod_eq_of_lt (hUb x' hx').1 (hUb x' hx').2,
        Int.emod_eq_of_lt (hUb α hαU).1 (hUb α hαU).2] at e2
    rcases hdef x' hx' y' hy' (by rw [e]; exact (mem_sdiff.1 hc2).2) with h1 | h1
    · exact hne (hDuα x' h1)
    · exact hy'ne (hDvβ y' h1)
  · -- `i = 2`: the full classes of `U` absorb `V`, and Kneser bounds `|V|`
    have fullQ : ∀ y ∈ resid B K, 2 ≤ (((resid B m).filter (fun z => z % K = y)).card : ℤ) :=
      fun y hy => by have := h.one_miss_Q hK0 hKm hy; rw [← hhdef, ← hpv] at this; omega
    have hFc := card_filter_add_card_filter_not (s := resid A K)
      (p := fun x => ((A.filter (fun z => z % K = x)).card : ℤ) < 2)
    have hFU : (resid A K).filter (fun x => ¬ ((A.filter (fun z => z % K = x)).card : ℤ) < 2) ⊆
        resid A K := filter_subset _ _
    have hFV : ∀ x ∈ (resid A K).filter (fun x => ¬ ((A.filter (fun z => z % K = x)).card : ℤ) < 2),
        ∀ y ∈ resid B K, (x + y) % K ∈ resid A K := fun x hx y hy => by
      by_contra hc
      have := dfb x (hFU hx) y hy hc
      have := (mem_filter.1 hx).2
      have := fullQ y hy
      omega
    obtain ⟨x1, hx1⟩ : ((resid A K).filter
        (fun x => ¬ ((A.filter (fun z => z % K = x)).card : ℤ) < 2)).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨L, hL0, hLK, -, -, hineq⟩ := kneser_gen hKn hK0 ⟨x1, hx1⟩ ⟨0, h0V⟩
      (fun x hx => hUb x (hFU hx)) hVb
    have hEU : resid ((resid A K).filter
        (fun x => ¬ ((A.filter (fun z => z % K = x)).card : ℤ) < 2) + resid B K) K ⊆ resid A K := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_resid.1 hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
      exact hFV x hx y hy
    have hEc := card_le_card hEU
    have hUS' := card_le_card hUS
    obtain ⟨kl, hkl⟩ : ∃ t, t = K / L := ⟨_, rfl⟩
    have hKL0 : 0 < kl := by rw [hkl]; exact Int.ediv_pos_of_pos_of_dvd hK0 hL0.le hLK
    have hKL : K = L * kl := by rw [hkl]; exact (Int.mul_ediv_cancel' hLK).symm
    have hFL := card_le_hk_mul _ L kl K hL0 hKL0 hKL (fun x hx => hUb x (hFU hx))
    have hVL := card_le_hk_mul (resid B K) L kl K hL0 hKL0 hKL hVb
    rw [← hkl] at hineq
    by_cases hc2 : 2 ≤ (resid (resid B K) L).card
    · have hc2' : (2 : ℤ) ≤ (resid (resid B K) L).card := by exact_mod_cast hc2
      have m1 := mul_le_mul_of_nonneg_left hc2' hKL0.le
      rw [mul_add] at hineq
      omega
    · rw [resid_resid B hLK] at hc2
      by_cases hL2 : 2 ≤ L
      · have := (h.two_pts hL2 (dvd_trans hLK hKm)).2; omega
      · have hL1 : L = 1 := by omega
        subst hL1
        have hkK : kl = K := by rw [hKL]; ring
        rw [hkK] at hineq
        have h1 : (1 : ℤ) ≤ (resid ((resid A K).filter
            (fun x => ¬ ((A.filter (fun z => z % K = x)).card : ℤ) < 2)) 1).card := by
          exact_mod_cast card_pos.2 ⟨x1 % 1, mem_resid.2 ⟨x1, hx1, rfl⟩⟩
        have h2 : (1 : ℤ) ≤ (resid (resid B K) 1).card := by
          exact_mod_cast card_pos.2 ⟨0 % 1, mem_resid.2 ⟨0, h0V, rfl⟩⟩
        have m2 := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ (resid ((resid A K).filter
            (fun x => ¬ ((A.filter (fun z => z % K = x)).card : ℤ) < 2)) 1).card +
            (resid (resid B K) 1).card by omega) hK0.le
        omega

set_option maxHeartbeats 1600000 in
/-- **Lemma `lem:uneqper`.** -/
theorem per_false (hKn : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp)
    (hnap : ¬ Aper m (resid (A + B) m)) : False := by
  classical
  have hm := h.mpos
  have hbud := h.budget
  have hb0 := h.beta_nonneg
  have hcQ := h.cQ
  have hcA := h.cA
  have hab := h.hab
  have ha := h.ha
  have hDl := h.D_lt
  unfold Aper at hnap
  push Not at hnap
  obtain ⟨g, hg0, hgm, hgcl⟩ := hnap
  obtain ⟨K, hK0, hKm', hKm, hKcl, hKmin⟩ := min_period hm h.Db ⟨g, hg0, hgm, hgcl⟩
  obtain ⟨-, hDc, hSap⟩ := period_quot hm h.Db hK0 hKm hKcl hKmin
  rw [resid_resid _ hKm] at hDc hSap
  obtain ⟨hh, hhdef⟩ : ∃ t, t = m / K := ⟨_, rfl⟩
  rw [← hhdef] at hDc
  have hhK : m = hh * K := by rw [hhdef]; exact (Int.ediv_mul_cancel hKm).symm
  have hh0 : 0 < hh := by rw [hhdef]; exact Int.ediv_pos_of_pos_of_dvd hm hK0.le hKm
  have hh2 : 2 ≤ hh := by
    by_contra hc
    have : hh = 1 := by omega
    rw [this, one_mul] at hhK; omega
  have hSUV : resid (resid A K + resid B K) K = resid (A + B) K := resid_add A B K
  have hUb : ∀ x ∈ resid A K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hVb : ∀ x ∈ resid B K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hSb : ∀ x ∈ resid (A + B) K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have h0U : (0 : ℤ) ∈ resid A K := mem_resid.2 ⟨0, h.h0A, by simp⟩
  have h0V : (0 : ℤ) ∈ resid B K := mem_resid.2 ⟨0, h.h0B, by simp⟩
  obtain ⟨pu, hpu⟩ : ∃ t, t = hh * ((resid A K).card : ℤ) := ⟨_, rfl⟩
  obtain ⟨pv, hpv⟩ : ∃ t, t = hh * ((resid B K).card : ℤ) := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ t, t = hh * ((resid (A + B) K).card : ℤ) := ⟨_, rfl⟩
  rw [← hpS] at hDc
  have hSle : ((resid (A + B) K).card : ℤ) ≤ K := by
    have := card_le_card (show resid (A + B) K ⊆ Ico 0 K from fun s hs => mem_Ico.2 (hSb s hs))
    simp at this; omega
  have hSne : ((resid (A + B) K).card : ℤ) < K := by
    rcases lt_or_eq_of_le hSle with h1 | h1
    · exact h1
    · exfalso
      have : pS = m := by rw [hpS, h1, hhK]
      omega
  have hK2 : 2 ≤ K := by
    by_contra hc
    have : (1 : ℤ) ≤ (resid (A + B) K).card := by
      have : (0 : ℤ) ∈ resid (A + B) K := mem_resid.2 ⟨0, add_mem_add h.h0A h.h0B, by simp⟩
      exact_mod_cast card_pos.2 ⟨0, this⟩
    omega
  obtain ⟨hu2, hv2⟩ := h.two_pts hK2 hKm
  have hia : (A.card : ℤ) ≤ pu := by
    rw [hpu]; exact card_le_hk_mul A K hh m hK0 hh0 (by rw [hhK]; ring) h.Ab
  have hjb : ((resid B m).card : ℤ) ≤ pv := by
    have := card_le_hk_mul (resid B m) K hh m hK0 hh0 (by rw [hhK]; ring) h.Qb
    rwa [h.resid_Q hKm, ← hpv] at this
  -- Kneser for the aperiodic `S`
  have hS1 : ((resid A K).card : ℤ) + (resid B K).card ≤ (resid (A + B) K).card + 1 := by
    obtain ⟨hk, hk0, hkK, -, hkper, hkb⟩ := hKn K (resid A K) (resid B K) hK0 ⟨0, h0U⟩ ⟨0, h0V⟩ hUb hVb
    have hres : (resid A K + resid B K).image (· % K) = resid (A + B) K := hSUV
    rw [hres] at hkper hkb
    by_cases hk1 : hk = 1
    · rw [hk1] at hkb; exact hkb
    · exfalso
      obtain ⟨q, hq⟩ := hkK
      have hq0 : 0 < q := by
        by_contra hc; push Not at hc
        have := mul_nonpos_of_nonneg_of_nonpos hk0.le hc
        omega
      have hKq : K / hk = q := by rw [hq, Int.mul_ediv_cancel_left _ hk0.ne']
      have hqK : q < K := by
        have : 2 * q ≤ hk * q := mul_le_mul_of_nonneg_right (by omega) hq0.le
        linarith
      obtain ⟨c, hc, hc'⟩ := hSap q hq0 hqK
      exact hc' (by rw [← hKq]; exact hkper c hc)
  -- the case `|S| ≥ u + v`
  by_cases hbig : ((resid A K).card : ℤ) + (resid B K).card ≤ (resid (A + B) K).card
  · have hmul : pu + pv ≤ pS := by
      rw [hpu, hpv, hpS, ← mul_add]; exact mul_le_mul_of_nonneg_left hbig hh0.le
    obtain ⟨c, hcS, hcU⟩ : ∃ c ∈ resid (A + B) K, c ∉ resid A K := by
      by_contra hc; push Not at hc
      have := card_le_card (show resid (A + B) K ⊆ resid A K from hc); omega
    rw [← hSUV] at hcS
    obtain ⟨w, hw, rfl⟩ := mem_resid.1 hcS
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
    have hf := h.fib_le hK0 hKm (hUb x hx) (hVb y hy)
      (fun s hs e => hcU (by rw [← e]; exact mem_resid.2 ⟨s, hs, rfl⟩))
    have h1 := h.one_miss_A hK0 hKm hx
    have h2 := h.one_miss_Q hK0 hKm hy
    rw [← hhdef, ← hpu] at h1
    rw [← hhdef, ← hpv] at h2
    rw [← hhdef] at hf
    omega
  -- `|S| = u + v − 1`
  have hS : ((resid (A + B) K).card : ℤ) + 1 = (resid A K).card + (resid B K).card := by omega
  have hpS' : pS + hh = pu + pv := by
    rw [hpS, hpu, hpv, show hh * ((resid (A + B) K).card : ℤ) + hh =
      hh * ((resid (A + B) K).card + 1) by ring, hS]; ring
  have hijb : (pu - A.card) + (pv - (resid B m).card) + betaR (A + B) m A ≤ hh := by omega
  have hcrit : ((resid (resid A K + resid B K) K).card : ℤ) + 1 =
      (resid A K).card + (resid B K).card := by rw [hSUV]; exact hS
  -- `u, v ≥ 3`
  have hv3 : 3 ≤ (resid B K).card := by
    by_contra hc
    exact h.noheight hK0 hKm (hQL K _ _ hK0 hUb hVb hu2 (by omega) h0V hcrit (Or.inl (by omega)))
  have hu3 : 3 ≤ (resid A K).card := by
    by_contra hc
    exact h.noheight hK0 hKm (resHeight_swap (hQL K _ _ hK0 hVb hUb hv2 (by omega) h0U
      (by rw [add_comm (resid B K) (resid A K)]; omega) (Or.inl (by omega))))
  have hapS : Aper K (resid (resid A K + resid B K) K) := by
    rw [hSUV]; intro g hg0 hg1; exact hSap g hg0 hg1
  rcases hKem K (resid A K) (resid B K) hK0 hUb hVb ⟨0, h0U⟩ ⟨0, h0V⟩ hcrit (Or.inl hapS) with hE |
      ⟨K2, hK22, hK2K, hK2d, x0', hx0', y0', hy0', fU, fV, hcr2, huq2⟩
  · by_cases hIV : ((resid (resid A K + resid B K) K).card : ℤ) + 1 = K ∧
        ∀ x ∈ resid A K, ∀ y ∈ resid B K, ∃ x' ∈ resid A K, ∃ y' ∈ resid B K, x' ≠ x ∧
          (x' + y') % K = (x + y) % K
    · exact h.per_IV hKn hK0 hKm hhdef hh2 hpu hpv hia hjb hSUV hSap hv3 hS hijb hIV
    · exact h.noheight hK0 hKm (elem_gen hK0 hUb hVb h0U h0V hu2 hv2 (h.gen_mod hK0 hKm) hcrit
        (by rw [hSUV]; exact hSne) hIV hE)
  -- a quasi-period `K₂` of `(U, V)`
  have hK20 : 0 < K2 := by omega
  have hK2m : K2 ∣ m := dvd_trans hK2d hKm
  have hrA : resid (resid A K) K2 = resid A K2 := resid_resid A hK2d
  have hrB : resid (resid B K) K2 = resid B K2 := resid_resid B hK2d
  have hh2' : 2 * hh ≤ m / K2 := by
    obtain ⟨t, ht⟩ := hK2d
    have ht2 : 2 ≤ t := by
      by_contra hc
      have : t ≤ 1 := by omega
      have : K2 * t ≤ K2 * 1 := mul_le_mul_of_nonneg_left this hK20.le
      omega
    rw [hhK, ht, show hh * (K2 * t) = K2 * (hh * t) by ring, Int.mul_ediv_cancel_left _ hK20.ne']
    have := mul_le_mul_of_nonneg_left ht2 hh0.le
    linarith
  refine h.engine hQL (K := K2) (α := x0' % K2) (β := y0' % K2) hK22 hK2m ?_
    (by rw [← hrA]; exact mem_resid.2 ⟨x0', hx0', rfl⟩)
    (by rw [← hrB]; exact mem_resid.2 ⟨y0', hy0', rfl⟩) ?_ ?_
  · rw [← hrA, ← hrB]; exact hcr2
  · have := huqK (A := resid A K) (B := resid B K) (n := K) (K := K2) hK2d (by
      rw [resid_self hUb, resid_self hVb]; exact huq2)
    rwa [hrA, hrB] at this
  · intro X hX hXa Y hY hYb
    have hXb := resid_bd hK20 hX
    have hYb' := resid_bd hK20 hY
    have gA := h.fA_ge hK20 hK2m hXb.1 hXb.2
      ((Ico 0 m).filter (fun r => r % K ∈ resid A K ∧ r ∉ A)) (by
      intro r h0 h1 hre hrA'
      rw [← hrA] at hX
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      refine mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, fU x hx hXa (r % K) (Int.emod_nonneg _ hK0.ne')
        (Int.emod_lt_of_pos _ hK0) (by rw [Int.emod_emod_of_dvd _ hK2d]; exact hre), hrA'⟩)
    have gQ := h.fQ_ge hK20 hK2m hYb'.1 hYb'.2
      ((Ico 0 m).filter (fun r => r % K ∈ resid B K ∧ r ∉ resid B m)) (by
      intro r h0 h1 hre hrB'
      rw [← hrB] at hY
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      refine mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, fV y hy hYb (r % K) (Int.emod_nonneg _ hK0.ne')
        (Int.emod_lt_of_pos _ hK0) (by rw [Int.emod_emod_of_dvd _ hK2d]; exact hre), hrB'⟩)
    have mA := miss_union hm hK0 hKm h.Ab
    have mQ := miss_union hm hK0 hKm h.Qb
    rw [h.resid_Q hKm] at mQ
    rw [mA, ← hhdef, ← hpu] at gA
    rw [mQ, ← hhdef, ← hpv] at gQ
    omega

end UD

end Uq

end BridgePlan.Finite
