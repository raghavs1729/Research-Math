import P.Bridge.Finite.TC12

/-!
# THRESHOLD, `lem:th2u`, case (c) with `S` periodic (w4.tex l.1587–1596)

With `K` the least period of `S = A' + B'` and `h = m/K`: Kneser on the images gives at most `h − 1`
holes of `A'`, `B'` in total; the classes of `α`, `β` meet `P` (else `P` is periodic), so all images are
`K₀ = P mod K`, `|S| = (2k − 1)h` and `P` has `(h + 1)/2` holes. A representation `X + Y` of the class of
`γ ∈ S ∖ 2P` has `|P_X| + |P_Y| ≤ h` (`cover`), so `X = Y = κ` carries all holes; (∗) applies.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- A fibre of full size is the whole class. -/
theorem full_of_card {X : Finset ℤ} {m K c : ℤ} (hm : 0 < m) (hK : 0 < K) (hKd : K ∣ m)
    (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < m) (hc0 : 0 ≤ c) (hc1 : c < K)
    (hfull : ((X.filter (fun x => x % K = c)).card : ℤ) = m / K) :
    ∀ r, 0 ≤ r → r < m → r % K = c → r ∈ X := by
  intro r h0 h1 hr
  have hcl := card_class (l := m) hK (Int.ediv_pos_of_pos_of_dvd hm hK.le hKd)
    (Int.mul_ediv_cancel' hKd).symm hc0 hc1
  have hsub : X.filter (fun x => x % K = c) ⊆ (Ico 0 m).filter (fun r => r % K = c) :=
    fun x hx => mem_filter.2 ⟨mem_Ico.2 (hXb x (mem_filter.1 hx).1), (mem_filter.1 hx).2⟩
  have heq := eq_of_subset_of_card_le hsub (by omega)
  have : r ∈ (Ico 0 m).filter (fun r => r % K = c) := mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hr⟩
  rw [← heq] at this
  exact (mem_filter.1 this).1

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

set_option maxHeartbeats 3200000 in
/-- **Case (c), `S` periodic.** -/
theorem caseCper (hK : KneserRes) (hQL : QuotLemmaHyp)
    (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 2) (hap : Aper m (resid (A + A) m))
    {α β : ℤ} (hαb : 0 ≤ α ∧ α < m) (hβb : 0 ≤ β ∧ β < m) (hαP : α ∉ resid A m)
    (hβP : β ∉ resid A m)
    (hS : ((resid (insert α (resid A m) + insert β (resid A m)) m).card : ℤ) = 2 * a - 1)
    (hSper : ¬ Aper m (resid (insert α (resid A m) + insert β (resid A m)) m)) : False := by
  have hm0 := h.mpos; have hPc := h.Pcard; have ha := h.ha
  have hβ0 := h.beta0 hD
  have hm2 := h.hm2
  have hA'b : ∀ x ∈ (insert α (resid A m)), 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx; exact hαb; exact h.Pb x hx
  have hB'b : ∀ x ∈ (insert β (resid A m)), 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx; exact hβb; exact h.Pb x hx
  have hA'c : ((insert α (resid A m)).card : ℤ) = a := by rw [card_insert_of_notMem hαP]; push_cast; omega
  have hB'c : ((insert β (resid A m)).card : ℤ) = a := by rw [card_insert_of_notMem hβP]; push_cast; omega
  -- the least period of `(resid (insert α (resid A m) + insert β (resid A m)) m)`
  have hSb : ∀ z ∈ (resid (insert α (resid A m) + insert β (resid A m)) m), 0 ≤ z ∧ z < m := fun z hz => resid_bd hm0 hz
  unfold Aper at hSper; push Not at hSper
  obtain ⟨K, hK0, hKm, hKd, hcl, hmin⟩ := min_period hm0 hSb hSper
  obtain ⟨hpre, hcard, haperK⟩ := period_quot hm0 hSb hK0 hKd hcl hmin
  have hSK : resid (resid (insert α (resid A m) + insert β (resid A m)) m) K = resid (resid (insert α (resid A m)) K + resid (insert β (resid A m)) K) K := by
    rw [resid_resid _ hKd, resid_add]
  have hK2 : 2 ≤ K := by
    by_contra hc
    have hK1 : K = 1 := by omega
    have hsub : Ico 0 m ⊆ (resid (insert α (resid A m) + insert β (resid A m)) m) := fun r hr => by
      obtain ⟨h0', h1'⟩ := mem_Ico.1 hr
      have hz : (0 : ℤ) ∈ resid (resid (insert α (resid A m) + insert β (resid A m)) m) K := by
        obtain ⟨z, hz⟩ : (resid (insert α (resid A m) + insert β (resid A m)) m).Nonempty := card_pos.1 (by omega)
        exact mem_resid.2 ⟨z, hz, by rw [hK1]; simp⟩
      exact hpre r h0' h1' (by rw [hK1, Int.emod_one]; rw [hK1] at hz; exact hz)
    have := card_le_card hsub; rw [Int.card_Ico] at this; omega
  have hhpos : 0 < m / K := Int.ediv_pos_of_pos_of_dvd hm0 hK0.le hKd
  have hnK : m = (m / K) * K := (Int.ediv_mul_cancel hKd).symm
  have hh2 : 2 ≤ m / K := by
    by_contra hc; push Not at hc
    have : (m / K) * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by omega) hK0.le
    omega
  -- Kneser on the images
  have hA'0 : (resid (insert α (resid A m)) K).Nonempty := ⟨α % K, mem_resid.2 ⟨α, mem_insert_self _ _, rfl⟩⟩
  have hB'0 : (resid (insert β (resid A m)) K).Nonempty := ⟨β % K, mem_resid.2 ⟨β, mem_insert_self _ _, rfl⟩⟩
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK K (resid (insert α (resid A m)) K) (resid (insert β (resid A m)) K) hK0 hA'0 hB'0
    (fun x hx => resid_bd hK0 hx) (fun x hx => resid_bd hK0 hx)
  have e : (resid (insert α (resid A m)) K + resid (insert β (resid A m)) K).image (· % K) = resid (resid (insert α (resid A m) + insert β (resid A m)) m) K := hSK.symm
  rw [e] at hkcl hkK
  have hk1 : hk = 1 := by
    by_contra hk1
    obtain ⟨K', hK'⟩ := hkn
    have hK'pos : 0 < K' := by
      rcases lt_trichotomy K' 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hK'; omega
      · exact h'
    have hnK' : K / hk = K' := by rw [hK']; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK'] at hkcl
    have : K' < K := by have : 2 ≤ hk := by omega
                        rw [hK']; nlinarith
    obtain ⟨c, hc, hc'⟩ := haperK K' hK'pos this
    exact hc' (hkcl c hc)
  rw [hk1] at hkK
  have hAU : ((insert α (resid A m)).card : ℤ) ≤ (m / K) * (resid (insert α (resid A m)) K).card :=
    card_le_hk_mul (insert α (resid A m)) K (m / K) m hK0 hhpos (by rw [mul_comm]; exact hnK) hA'b
  have hBU : ((insert β (resid A m)).card : ℤ) ≤ (m / K) * (resid (insert β (resid A m)) K).card :=
    card_le_hk_mul (insert β (resid A m)) K (m / K) m hK0 hhpos (by rw [mul_comm]; exact hnK) hB'b
  have hholes : ((m / K) * (resid (insert α (resid A m)) K).card - (insert α (resid A m)).card) + ((m / K) * (resid (insert β (resid A m)) K).card - (insert β (resid A m)).card) ≤ (m / K) - 1 := by
    have : (m / K) * ((resid (insert α (resid A m)) K).card + (resid (insert β (resid A m)) K).card - 1 : ℤ) ≤ (m / K) * (resid (resid (insert α (resid A m) + insert β (resid A m)) m) K).card :=
      mul_le_mul_of_nonneg_left (by push_cast at hkK ⊢; omega) hhpos.le
    nlinarith
  -- the classes of `α`, `β` meet `(resid A m)`
  have hmeet : ∀ (z : ℤ) (Z : Finset ℤ), Z = insert z (resid A m) → z ∉ (resid A m) → 0 ≤ z ∧ z < m →
      ((m / K) * (resid Z K).card - Z.card) ≤ (m / K) - 1 → z % K ∈ resid A K := by
    intro z Z hZ hzP hzb hZh
    by_contra hzK
    have hZb : ∀ x ∈ Z, 0 ≤ x ∧ x < m := fun x hx => by
      rw [hZ] at hx; rcases mem_insert.1 hx with rfl | hx; exact hzb; exact h.Pb x hx
    have hnone : ∀ y ∈ (resid A m), y % K ≠ z % K := by
      intro y hy e; apply hzK; rw [← e, ← resid_resid A hKd]; exact mem_resid.2 ⟨y, hy, rfl⟩
    have hzZ : z % K ∈ resid Z K := mem_resid.2 ⟨z, by rw [hZ]; exact mem_insert_self _ _, rfl⟩
    have hone : ((Z.filter (fun x => x % K = z % K)).card : ℤ) = 1 := by
      have : Z.filter (fun x => x % K = z % K) = {z} := by
        ext y; simp only [mem_filter, mem_singleton, hZ, mem_insert]
        constructor
        · rintro ⟨rfl | hy, e⟩
          · rfl
          · exact absurd e (hnone y hy)
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      rw [this, card_singleton]; rfl
    have hfullY : ∀ Y ∈ resid Z K, Y ≠ z % K → ((Z.filter (fun x => x % K = Y)).card : ℤ) = (m / K) := by
      intro Y hY hYz
      have d2 := def_le2 (Xs := Z) hK0 hKd hm0 hZb hY hzZ hYz
      have := class_le hK0 hKd hm0 hZb (resid_bd hK0 hY).1 (resid_bd hK0 hY).2 (Xs := Z)
      omega
    exact h.stable_of hK0 hKm hKd (c := z % K) (fun y hy hyc y' h0 h1 hy' => by
        have hYm : y % K ∈ resid Z K := mem_resid.2 ⟨y, by rw [hZ]; exact mem_insert_of_mem hy, rfl⟩
        have := full_of_card hm0 hK0 hKd hZb (resid_bd hK0 hYm).1 (resid_bd hK0 hYm).2
          (hfullY _ hYm hyc) y' h0 h1 hy'
        rw [hZ] at this
        rcases mem_insert.1 this with e | h'
        · exact absurd (by rw [← e, hy']) hyc
        · exact h')
      (fun y hy hyc => absurd hyc (hnone y hy)) hap
  have hA'h : (m / K) * (resid (insert α (resid A m)) K).card - (insert α (resid A m)).card ≤ (m / K) - 1 := by
    have := hBU; omega
  have hB'h : (m / K) * (resid (insert β (resid A m)) K).card - (insert β (resid A m)).card ≤ (m / K) - 1 := by
    have := hAU; omega
  have hαK := hmeet α (insert α (resid A m)) rfl hαP hαb hA'h
  have hβK := hmeet β (insert β (resid A m)) rfl hβP hβb hB'h
  have hKA : resid (insert α (resid A m)) K = resid A K := by
    rw [resid, image_insert, ← resid, resid_resid A hKd, insert_eq_of_mem hαK]
  have hKB : resid (insert β (resid A m)) K = resid A K := by
    rw [resid, image_insert, ← resid, resid_resid A hKd, insert_eq_of_mem hβK]
  rw [hKA, hKB] at hholes hSK
  rw [hKA, hKB] at hkK
  have hPK : ((resid A m).card : ℤ) ≤ (m / K) * (resid A K).card := by
    have := card_le_hk_mul (resid A m) K (m / K) m hK0 hhpos (by rw [mul_comm]; exact hnK) h.Pb
    rwa [resid_resid A hKd] at this
  -- `|(resid (insert α (resid A m) + insert β (resid A m)) m)| = (2k − 1) h` and `2 i_P = h + 1`
  have hres : (resid (resid (insert α (resid A m) + insert β (resid A m)) m) K).card = 2 * (resid A K).card - 1 ∨ False := by
    by_cases h2k : 2 * ((resid A K).card : ℤ) ≤ (resid (resid (insert α (resid A m) + insert β (resid A m)) m) K).card
    · right
      have : (m / K) * (2 * ((resid A K).card : ℤ)) ≤ (m / K) * (resid (resid (insert α (resid A m) + insert β (resid A m)) m) K).card := mul_le_mul_of_nonneg_left h2k hhpos.le
      have hiP0 : ((m / K) * (resid A K).card - (resid A m).card) = 0 := by nlinarith
      have hdiv : (m / K) * ((resid (resid (insert α (resid A m) + insert β (resid A m)) m) K).card - 2 * ((resid A K).card : ℤ)) = 1 := by nlinarith
      have := Int.eq_one_of_mul_eq_one_right hhpos.le hdiv
      omega
    · left; push_cast at hkK h2k; omega
  have hres' : ((resid (resid (insert α (resid A m) + insert β (resid A m)) m) K).card : ℤ) = 2 * (resid A K).card - 1 := by
    rcases hres with h' | h'
    · have hK01 : 1 ≤ (resid A K).card := card_pos.2 ⟨0, mem_resid.2 ⟨0, h.h0, by simp⟩⟩
      omega
    · exact h'.elim
  have h2iP : 2 * ((m / K) * (resid A K).card - (resid A m).card) = (m / K) + 1 := by
    have := hcard; rw [hres'] at this
    nlinarith
  -- the class of `γ`
  have hDS : resid (A + A) m ⊆ (resid (insert α (resid A m) + insert β (resid A m)) m) := by
    rw [← h.sumD]
    exact image_subset_image (add_subset_add (subset_insert _ _) (subset_insert _ _))
  obtain ⟨γ, hγS, hγD⟩ : ∃ γ ∈ (resid (insert α (resid A m) + insert β (resid A m)) m), γ ∉ resid (A + A) m := by
    by_contra hno; push Not at hno
    have := card_le_card (show (resid (insert α (resid A m) + insert β (resid A m)) m) ⊆ resid (A + A) m from hno); omega
  have hγb := hSb γ hγS
  have hγK : γ % K ∈ resid (resid (insert α (resid A m) + insert β (resid A m)) m) K := mem_resid.2 ⟨γ, hγS, rfl⟩
  set holes : ℤ → ℤ := fun X => (m / K) - (((resid A m).filter (fun x => x % K = X)).card : ℤ) with hholesdef
  have hrep : ∀ X ∈ (resid A K), ∀ Y ∈ (resid A K), (X + Y) % K = γ % K → X = Y ∧ holes X = ((m / K) * (resid A K).card - (resid A m).card) := by
    intro X hX Y hY e
    have hle : (((resid A m).filter (fun x => x % K = X)).card : ℤ) + ((resid A m).filter (fun y => y % K = Y)).card ≤ (m / K) := by
      by_contra hc; push Not at hc
      exact hγD (by rw [← h.sumD]; exact cover hm0 hK0 hKd h.Pb hc hγb.1 hγb.2 e.symm)
    have hXP : X ∈ resid (resid A m) K := by rw [resid_resid A hKd]; exact hX
    have hYP : Y ∈ resid (resid A m) K := by rw [resid_resid A hKd]; exact hY
    by_cases hXY : X = Y
    · refine ⟨hXY, ?_⟩
      subst hXY
      have := def_le (Xs := (resid A m)) hK0 hKd hm0 h.Pb hXP
      rw [resid_resid A hKd] at this
      simp only [holes]; omega
    · exfalso
      have := def_le2 (Xs := (resid A m)) hK0 hKd hm0 h.Pb hXP hYP hXY
      rw [resid_resid A hKd] at this
      omega
  rw [hSK] at hγK
  obtain ⟨t, ht, et⟩ := mem_resid.1 hγK
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := mem_add.1 ht
  obtain ⟨hκκ, hκh⟩ := hrep κ hκ κ' hκ' et
  subst hκκ
  have hκP : κ ∈ resid (resid A m) K := by rw [resid_resid A hKd]; exact hκ
  have hothers : ∀ Z ∈ (resid A K), Z ≠ κ → holes Z = 0 := by
    intro Z hZ hZκ
    have hZP : Z ∈ resid (resid A m) K := by rw [resid_resid A hKd]; exact hZ
    have d2 := def_le2 (Xs := (resid A m)) hK0 hKd hm0 h.Pb hZP hκP hZκ
    rw [resid_resid A hKd] at d2
    have := class_le hK0 hKd hm0 h.Pb (resid_bd hK0 hZ).1 (resid_bd hK0 hZ).2 (Xs := (resid A m))
    simp only [holes] at hκh ⊢; omega
  exact h.star hQL hβ0 hK2 hKm hKd hκ
    (fun x hx hxκ x' h0 h1 hx' => by
      have hxK : x % K ∈ (resid A K) := by rw [← resid_resid A hKd]; exact mem_resid.2 ⟨x, hx, rfl⟩
      have := hothers _ hxK hxκ
      exact full_of_card hm0 hK0 hKd h.Pb (resid_bd hK0 hxK).1 (resid_bd hK0 hxK).2
        (by simp only [holes] at this; omega) x' h0 h1 hx')
    (by rw [hSK] at hres'; push_cast; omega)
    (by
      intro X hX Y hY e
      have := hrep X hX Y hY (by rw [e, et])
      obtain ⟨hXY, hXh⟩ := this
      subst hXY
      refine ⟨?_, ?_⟩ <;> (by_contra hne; have := hothers X hX hne; omega))

end TC

end BridgePlan.Finite
