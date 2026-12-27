import P.Bridge.Finite.TC19

/-!
# THRESHOLD, `lem:th2uend`: the case `|2K| = k`, `|K| ≥ 5` (w4.tex l.1640–1648)

`F = K ∖ {κ}`, `f = |F| ≥ 4`, `k = 2f + 1`, `F + F ⊆ K ∪ {2ᾱ}` (`≤ f + 2` residues). `F + F` is periodic
(else Kneser gives `2f − 1`); with `K'` its least period and `g' = k/K'` (odd, `≥ 3`), Kneser on the
image gives `g'(2v − 1) ≤ f + 2 ≤ g'v + 2`, so `F` lies in one class modulo `K'`. As `2κ` is uniquely
represented, `F − κ` and `κ − F` are disjoint, of size `f` each, so they cover `ℤ/k ∖ {0}`; they lie in two
classes modulo `K'`, so `K' ≤ 2`, against `K'` odd and `≥ 2` (`end_big`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

set_option maxHeartbeats 3200000 in
theorem end_big (hK : KneserRes) {K : Finset ℤ} {k κ γ : ℤ} (hk0 : 0 < k)
    (hKb : ∀ x ∈ K, 0 ≤ x ∧ x < k) (hκ : κ ∈ K) (hk : k = 2 * (K.card : ℤ) - 1)
    (h5 : 5 ≤ K.card) (huq : UniqRep k K K κ κ)
    (hcl : ∀ X ∈ K.erase κ, ∀ Y ∈ K.erase κ, (X + Y) % k ∈ insert γ K) : False := by
  classical
  set F := K.erase κ with hF
  have hFc : (F.card : ℤ) = K.card - 1 := by
    rw [hF, card_erase_of_mem hκ]; have : 1 ≤ K.card := card_pos.2 ⟨κ, hκ⟩; push_cast; omega
  have hFb : ∀ x ∈ F, 0 ≤ x ∧ x < k := fun x hx => hKb x (mem_of_mem_erase hx)
  obtain ⟨x0, hx0⟩ : F.Nonempty := card_pos.1 (by omega)
  set S := resid (F + F) k with hS
  have hSsub : S ⊆ insert γ K := by
    intro z hz; obtain ⟨t, ht, rfl⟩ := mem_resid.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    exact hcl x hx y hy
  have hSc : (S.card : ℤ) ≤ K.card + 1 := by
    have := (card_le_card hSsub).trans (card_insert_le _ _); push_cast at this ⊢; omega
  have hSb : ∀ z ∈ S, 0 ≤ z ∧ z < k := fun z hz => resid_bd hk0 hz
  -- `S` is periodic
  have hper : ∃ g, 0 < g ∧ g < k ∧ ∀ z ∈ S, (z + g) % k ∈ S := by
    by_contra hno; push Not at hno
    obtain ⟨hk1, hk10, hkn, -, hkcl, hkK⟩ := hK k F F hk0 ⟨x0, hx0⟩ ⟨x0, hx0⟩ hFb hFb
    have hk11 : hk1 = 1 := by
      by_contra hne
      obtain ⟨K1, hK1⟩ := hkn
      have hK1pos : 0 < K1 := by
        rcases lt_trichotomy K1 0 with h' | h' | h'
        · nlinarith
        · rw [h', mul_zero] at hK1; omega
        · exact h'
      have hnK : k / hk1 = K1 := by rw [hK1]; exact Int.mul_ediv_cancel_left _ (by omega)
      rw [hnK] at hkcl
      have : K1 < k := by have : 2 ≤ hk1 := by omega
                          rw [hK1]; nlinarith
      obtain ⟨s, hs, hs'⟩ := hno K1 hK1pos this
      exact hs' (hkcl s hs)
    rw [hk11] at hkK
    have : ((F + F).image (· % k)).card = S.card := rfl
    push_cast at hkK; omega
  obtain ⟨K', hK'0, hK'k, hK'd, hclK, hmin⟩ := min_period hk0 hSb hper
  obtain ⟨hpre, hcard, haper⟩ := period_quot hk0 hSb hK'0 hK'd hclK hmin
  have hgpos : 0 < k / K' := Int.ediv_pos_of_pos_of_dvd hk0 hK'0.le hK'd
  have hkK' : k = (k / K') * K' := (Int.ediv_mul_cancel hK'd).symm
  have hodd : k % 2 = 1 := by omega
  have hg3 : 3 ≤ k / K' := by
    have hg2 : 2 ≤ k / K' := by
      by_contra hc; have : k / K' = 1 := by omega
      rw [this, one_mul] at hkK'; omega
    by_contra hc; have : k / K' = 2 := by omega
    rw [this] at hkK'; omega
  rw [show resid S K' = resid (resid F K' + resid F K') K' by
    rw [hS, resid_resid _ hK'd, resid_add]] at hcard haper
  -- Kneser on the image
  have hF'0 : (resid F K').Nonempty := ⟨x0 % K', mem_resid.2 ⟨x0, hx0, rfl⟩⟩
  obtain ⟨hk2, hk20, hkn2, -, hkcl2, hkK2⟩ := hK K' (resid F K') (resid F K') hK'0 hF'0 hF'0
    (fun x hx => resid_bd hK'0 hx) (fun x hx => resid_bd hK'0 hx)
  have e2 : (resid F K' + resid F K').image (· % K') = resid (resid F K' + resid F K') K' := rfl
  rw [e2] at hkcl2 hkK2
  have hk21 : hk2 = 1 := by
    by_contra hne
    obtain ⟨K2, hK2⟩ := hkn2
    have hK2pos : 0 < K2 := by
      rcases lt_trichotomy K2 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hK2; omega
      · exact h'
    have hnK : K' / hk2 = K2 := by rw [hK2]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl2
    have : K2 < K' := by have : 2 ≤ hk2 := by omega
                         rw [hK2]; nlinarith
    obtain ⟨c, hc, hc'⟩ := haper K2 hK2pos this
    exact hc' (hkcl2 c hc)
  rw [hk21] at hkK2
  have hFv : (F.card : ℤ) ≤ (k / K') * (resid F K').card :=
    card_le_hk_mul F K' (k / K') k hK'0 hgpos (by rw [mul_comm]; exact hkK') hFb
  have hv1 : (resid F K').card = 1 := by
    have hv0 : 1 ≤ (resid F K').card := card_pos.2 hF'0
    by_contra hne
    have hv2 : 2 ≤ ((resid F K').card : ℤ) := by omega
    have : (k / K') * (2 * ((resid F K').card : ℤ) - 1) ≤ S.card := by
      rw [hcard]; exact mul_le_mul_of_nonneg_left (by push_cast at hkK2; omega) hgpos.le
    nlinarith
  obtain ⟨c, hc⟩ := card_eq_one.1 hv1
  have hFc' : ∀ x ∈ F, x % K' = c := fun x hx => by
    have : x % K' ∈ resid F K' := mem_resid.2 ⟨x, hx, rfl⟩
    rw [hc] at this; exact mem_singleton.1 this
  -- `F − κ` and `κ − F` cover `ℤ/k ∖ {0}`
  have hinj : ∀ (f : ℤ → ℤ), (∀ x y, f x ≡ f y [ZMOD k] → x ≡ y [ZMOD k]) →
      Set.InjOn (fun x => f x % k) (F : Set ℤ) := by
    intro f hf x hx y hy e
    have hxb := hFb x hx; have hyb := hFb y hy
    have := hf x y e
    have : x % k = y % k := this
    rwa [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt hyb.1 hyb.2] at this
  set R1 := F.image (fun x => (x - κ) % k)
  set R2 := F.image (fun x => (κ - x) % k)
  have hR1c : R1.card = F.card := card_image_of_injOn (hinj (fun x => x - κ) (fun x y e => by
    have := e.add_right κ; simpa using this))
  have hR2c : R2.card = F.card := card_image_of_injOn (hinj (fun x => κ - x) (fun x y e => by
    have := e.sub_left κ; simpa using this))
  have hdisj : Disjoint R1 R2 := by
    rw [disjoint_left]; intro z hz1 hz2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz1
    obtain ⟨y, hy, e⟩ := mem_image.1 hz2
    have e' : κ - y ≡ x - κ [ZMOD k] := e
    have : (x + y) % k = (κ + κ) % k := by
      have : x + y ≡ κ + κ [ZMOD k] := by
        have := e'.add_right (y + κ); ring_nf at this ⊢; exact this.symm
      exact this
    exact (ne_of_mem_erase hx) (huq x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) this).1
  have hR0 : ∀ z ∈ R1 ∪ R2, z ≠ 0 := by
    intro z hz e
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨x, hx, ex⟩ := mem_image.1 hz
      have hxb := hFb x hx
      have h0 : (x - κ) % k = 0 := by rw [← e]; exact ex
      have : κ % k = x % k := Int.modEq_iff_dvd.2 (Int.dvd_of_emod_eq_zero h0)
      rw [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt (hKb κ hκ).1 (hKb κ hκ).2] at this
      exact ne_of_mem_erase hx this.symm
    · obtain ⟨x, hx, ex⟩ := mem_image.1 hz
      have hxb := hFb x hx
      have h0 : (κ - x) % k = 0 := by rw [← e]; exact ex
      have : x % k = κ % k := Int.modEq_iff_dvd.2 (Int.dvd_of_emod_eq_zero h0)
      rw [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt (hKb κ hκ).1 (hKb κ hκ).2] at this
      exact ne_of_mem_erase hx this
  have hcov : ∀ r, 1 ≤ r → r < k → r ∈ R1 ∪ R2 := by
    have hsub : R1 ∪ R2 ⊆ (Ico 0 k).erase 0 := by
      intro z hz
      refine mem_erase.2 ⟨hR0 z hz, mem_Ico.2 ?_⟩
      rcases mem_union.1 hz with hz | hz <;> obtain ⟨x, -, rfl⟩ := mem_image.1 hz <;>
        exact ⟨Int.emod_nonneg _ hk0.ne', Int.emod_lt_of_pos _ hk0⟩
    have heq : R1 ∪ R2 = (Ico 0 k).erase 0 := by
      apply eq_of_subset_of_card_le hsub
      rw [card_erase_of_mem (mem_Ico.2 ⟨le_rfl, hk0⟩), Int.card_Ico, card_union_of_disjoint hdisj,
        hR1c, hR2c]
      omega
    intro r h1 h2; rw [heq]; exact mem_erase.2 ⟨by omega, mem_Ico.2 ⟨by omega, h2⟩⟩
  -- two classes modulo `K'`
  have hcb : 0 ≤ c ∧ c < K' := resid_bd hK'0 (by rw [hc]; exact mem_singleton_self c)
  have hcls : ∀ r, 1 ≤ r → r < k → r % K' = (c - κ) % K' ∨ r % K' = (κ - c) % K' := by
    intro r h1 h2
    rcases mem_union.1 (hcov r h1 h2) with hr | hr
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
      left
      rw [Int.emod_emod_of_dvd _ hK'd, Int.sub_emod, hFc' x hx, Int.sub_emod c κ,
        Int.emod_eq_of_lt hcb.1 hcb.2]
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
      right
      rw [Int.emod_emod_of_dvd _ hK'd, Int.sub_emod, hFc' x hx, Int.sub_emod κ c,
        Int.emod_eq_of_lt hcb.1 hcb.2]
  have hK'2 : 2 ≤ K' := by
    by_contra hc'; have hK'1 : K' = 1 := by omega
    have hfull : ∀ r, 0 ≤ r → r < k → r ∈ S := fun r h0 h1 =>
      hpre r h0 h1 (by rw [hK'1, Int.emod_one]; obtain ⟨z, hz⟩ : S.Nonempty :=
        ⟨_, mem_resid.2 ⟨x0 + x0, add_mem_add hx0 hx0, rfl⟩⟩; exact mem_resid.2 ⟨z, hz, by simp⟩)
    have := card_le_card (show Ico 0 k ⊆ S from fun r hr => hfull r (mem_Ico.1 hr).1 (mem_Ico.1 hr).2)
    rw [Int.card_Ico] at this; omega
  rcases (show K' = 2 ∨ 3 ≤ K' by omega) with e | e
  · rw [e] at hkK'; omega
  · have h1 := hcls 1 le_rfl (by omega)
    have h2 := hcls 2 (by norm_num) (by omega)
    have h3 := hcls K' (by omega) hK'k
    rw [Int.emod_eq_of_lt (by norm_num) (by omega)] at h1
    rw [Int.emod_eq_of_lt (by norm_num) (by omega)] at h2
    rw [Int.emod_self] at h3
    omega

end BridgePlan.Finite
