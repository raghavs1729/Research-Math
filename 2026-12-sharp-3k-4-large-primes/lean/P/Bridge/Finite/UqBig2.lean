import P.Bridge.Finite.UqBig1

/-!
# UNEQUAL: Lemma `lem:uneqbig`, case (c) with `S' = P' + Q'` periodic

`K` the least period of `S'`, `h = m/K`. Kneser for the images gives `h − 1` holes of `(P', Q')`; the classes
of `α, β` meet `P, Q`; `P, Q` have `h + 1` holes; the class of `γ ∈ S' ∖ D` has a unique representation
`x₀ + y₀` with at least `h` holes over `x₀, y₀` (pigeonhole), at most one hole elsewhere. Then the
quotient-lemma step (`h ≥ 3`) or the second Kemperman step (`h = 2`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

theorem pair_miss_gen {S : Finset ℤ} {m K x x' : ℤ} (hm : 0 < m) (hK : 0 < K) (hKm : K ∣ m)
    (hS : ∀ z ∈ S, 0 ≤ z ∧ z < m) (hx : x ∈ resid S K) (hx' : x' ∈ resid S K) (hne : x ≠ x') :
    (m / K - (S.filter (fun z => z % K = x)).card) + (m / K - (S.filter (fun z => z % K = x')).card) ≤
      (m / K) * (resid S K).card - S.card := by
  have b1 := resid_bd hK hx; have b2 := resid_bd hK hx'
  rw [← card_miss hm hK hKm b1.1 b1.2 hS, ← card_miss hm hK hKm b2.1 b2.2 hS, ← miss_union hm hK hKm hS]
  have hd : Disjoint ((Ico 0 m).filter (fun r => r % K = x ∧ r ∉ S))
      ((Ico 0 m).filter (fun r => r % K = x' ∧ r ∉ S)) := by
    rw [disjoint_left]; intro r h1 h2
    exact hne ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)
  have hs : (Ico 0 m).filter (fun r => r % K = x ∧ r ∉ S) ∪ (Ico 0 m).filter (fun r => r % K = x' ∧ r ∉ S) ⊆
      (Ico 0 m).filter (fun r => r % K ∈ resid S K ∧ r ∉ S) := by
    intro r hr
    rcases mem_union.1 hr with hr | hr <;> obtain ⟨h1, h2, h3⟩ := mem_filter.1 hr <;>
      exact mem_filter.2 ⟨h1, by rw [h2]; assumption, h3⟩
  have := card_le_card hs
  rw [card_union_of_disjoint hd] at this
  exact_mod_cast this

namespace UD

variable {m l a b : ℤ} {A B : Finset ℤ} (h : UD m l a b A B)
include h

set_option maxHeartbeats 1600000 in
/-- **Lemma `lem:uneqbig` (c), periodic `S'`.** -/
theorem cper_false (hKn : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp)
    (hap : Aper m (resid (A + B) m)) (hb0 : betaR (A + B) m A = 0)
    (hD : ((resid (A + B) m).card : ℤ) = a + b - 1) (hmb : a + b + 2 ≤ m) {α β' : ℤ}
    (hαb : 0 ≤ α ∧ α < m) (hαA : α ∉ A) (hβb : 0 ≤ β' ∧ β' < m) (hβQ : β' ∉ resid B m)
    (hS' : ((resid (insert α A + insert β' (resid B m)) m).card : ℤ) = a + b)
    (hnap : ¬ Aper m (resid (insert α A + insert β' (resid B m)) m)) : False := by
  classical
  have hm := h.mpos
  have hcA := h.cA
  have hcQ := h.cQ
  have hab := h.hab
  have ha := h.ha
  have hP'b : ∀ x ∈ insert α A, 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact hαb
    · exact h.Ab x hx
  have hQ'b : ∀ x ∈ insert β' (resid B m), 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact hβb
    · exact h.Qb x hx
  have hcP' : ((insert α A).card : ℤ) = a + 1 := by rw [card_insert_of_notMem hαA]; push_cast; omega
  have hcQ' : ((insert β' (resid B m)).card : ℤ) = b := by
    rw [card_insert_of_notMem hβQ]; push_cast; omega
  have hS'b : ∀ z ∈ resid (insert α A + insert β' (resid B m)) m, 0 ≤ z ∧ z < m :=
    fun z hz => resid_bd hm hz
  unfold Aper at hnap
  push Not at hnap
  obtain ⟨g, hg0, hgm, hgcl⟩ := hnap
  obtain ⟨K, hK0, hKm', hKm, hKcl, hKmin⟩ := min_period hm hS'b ⟨g, hg0, hgm, hgcl⟩
  obtain ⟨-, hS'c, hSap⟩ := period_quot hm hS'b hK0 hKm hKcl hKmin
  rw [resid_resid _ hKm] at hS'c hSap
  obtain ⟨hh, hhdef⟩ : ∃ t, t = m / K := ⟨_, rfl⟩
  rw [← hhdef] at hS'c
  have hhK : m = hh * K := by rw [hhdef]; exact (Int.ediv_mul_cancel hKm).symm
  have hh0 : 0 < hh := by rw [hhdef]; exact Int.ediv_pos_of_pos_of_dvd hm hK0.le hKm
  have hh2 : 2 ≤ hh := by
    by_contra hc
    have : hh = 1 := by omega
    rw [this, one_mul] at hhK; omega
  have hSUV : resid (resid (insert α A) K + resid (insert β' (resid B m)) K) K =
      resid (insert α A + insert β' (resid B m)) K := resid_add _ _ K
  have hU'b : ∀ x ∈ resid (insert α A) K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hV'b : ∀ x ∈ resid (insert β' (resid B m)) K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  obtain ⟨pu, hpu⟩ : ∃ t, t = hh * ((resid (insert α A) K).card : ℤ) := ⟨_, rfl⟩
  obtain ⟨pv, hpv⟩ : ∃ t, t = hh * ((resid (insert β' (resid B m)) K).card : ℤ) := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ t, t = hh * ((resid (insert α A + insert β' (resid B m)) K).card : ℤ) :=
    ⟨_, rfl⟩
  rw [← hpS] at hS'c
  have hia : ((insert α A).card : ℤ) ≤ pu := by
    rw [hpu]; exact card_le_hk_mul _ K hh m hK0 hh0 (by rw [hhK]; ring) hP'b
  have hjb : ((insert β' (resid B m)).card : ℤ) ≤ pv := by
    rw [hpv]; exact card_le_hk_mul _ K hh m hK0 hh0 (by rw [hhK]; ring) hQ'b
  have hK2 : 2 ≤ K := by
    by_contra hc
    have hK1 : K = 1 := by omega
    have hc1 : (1 : ℤ) ≤ (resid (insert α A + insert β' (resid B m)) K).card := by
      exact_mod_cast card_pos.2 ⟨(α + β') % K, mem_resid.2 ⟨α + β', add_mem_add (mem_insert_self _ _)
        (mem_insert_self _ _), rfl⟩⟩
    have : hh * 1 ≤ pS := by rw [hpS]; exact mul_le_mul_of_nonneg_left hc1 hh0.le
    rw [hK1] at hhK; omega
  -- Kneser at level `K`
  have hS1 : ((resid (insert α A) K).card : ℤ) + (resid (insert β' (resid B m)) K).card ≤
      (resid (insert α A + insert β' (resid B m)) K).card + 1 := by
    obtain ⟨hk, hk0, hkK, -, hkper, hkb⟩ := hKn K (resid (insert α A) K) (resid (insert β' (resid B m)) K)
      hK0 ⟨α % K, mem_resid.2 ⟨α, mem_insert_self _ _, rfl⟩⟩
      ⟨β' % K, mem_resid.2 ⟨β', mem_insert_self _ _, rfl⟩⟩ hU'b hV'b
    have hres : (resid (insert α A) K + resid (insert β' (resid B m)) K).image (· % K) =
        resid (insert α A + insert β' (resid B m)) K := hSUV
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
  have hm1 : pS + hh ≥ pu + pv := by
    have := mul_le_mul_of_nonneg_left hS1 hh0.le
    rw [hpS, hpu, hpv]; linarith
  have hlt : pS < pu + pv := by omega
  have hSuv : ((resid (insert α A + insert β' (resid B m)) K).card : ℤ) + 1 =
      (resid (insert α A) K).card + (resid (insert β' (resid B m)) K).card := by
    have : ((resid (insert α A + insert β' (resid B m)) K).card : ℤ) <
        (resid (insert α A) K).card + (resid (insert β' (resid B m)) K).card := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left hc hh0.le
      rw [mul_add] at this
      omega
    omega
  have hpe : pS + hh = pu + pv := by
    rw [hpS, hpu, hpv, show hh * ((resid (insert α A + insert β' (resid B m)) K).card : ℤ) + hh =
      hh * ((resid (insert α A + insert β' (resid B m)) K).card + 1) by ring, hSuv]; ring
  -- the classes of `α`, `β` meet `A`, `Q`
  have mA : α % K ∈ resid A K := by
    by_contra hα'
    have hαcl : (insert α A).filter (fun z => z % K = α % K) = {α} := by
      ext z; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hz, hz'⟩
        · rfl
        · exact absurd (by rw [← hz']; exact mem_resid.2 ⟨z, hz, rfl⟩) hα'
      · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
    have hst : ∀ x ∈ resid A m, (x + K) % m ∈ resid A m := by
      intro x hx
      rw [h.residA] at hx ⊢
      have hxk : x % K ≠ α % K := fun e => hα' (by rw [← e]; exact mem_resid.2 ⟨x, hx, rfl⟩)
      have hmiss := pair_miss_gen hm hK0 hKm hP'b (x := x % K) (x' := α % K) (mem_resid.2 ⟨x, mem_insert_of_mem hx, rfl⟩)
        (mem_resid.2 ⟨α, mem_insert_self _ _, rfl⟩) hxk
      rw [hαcl, card_singleton, ← hhdef, ← hpu] at hmiss
      have hfull := card_miss hm hK0 hKm (Int.emod_nonneg x hK0.ne') (Int.emod_lt_of_pos x hK0) hP'b
      rw [← hhdef] at hfull
      have h0 : ((Ico 0 m).filter (fun r => r % K = x % K ∧ r ∉ insert α A)).card = 0 := by omega
      have hr0 : 0 ≤ (x + K) % m := Int.emod_nonneg _ hm.ne'
      have hr1 : (x + K) % m < m := Int.emod_lt_of_pos _ hm
      have hrk : (x + K) % m % K = x % K := by rw [Int.emod_emod_of_dvd _ hKm, Int.add_emod_right]
      have hin : (x + K) % m ∈ insert α A := by
        by_contra hc
        rw [card_eq_zero] at h0
        exact (eq_empty_iff_forall_notMem.1 h0) _ (mem_filter.2 ⟨mem_Ico.2 ⟨hr0, hr1⟩, hrk, hc⟩)
      rcases mem_insert.1 hin with e | e
      · exact absurd (by rw [← e, hrk]) hxk
      · exact e
    obtain ⟨c, hc, hc'⟩ := hap K hK0 hKm'
    exact hc' (per_of_stable hm hst c hc)
  have mQ : β' % K ∈ resid (resid B m) K := by
    by_contra hβ'
    have hβcl : (insert β' (resid B m)).filter (fun z => z % K = β' % K) = {β'} := by
      ext z; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hz, hz'⟩
        · rfl
        · exact absurd (by rw [← hz']; exact mem_resid.2 ⟨z, hz, rfl⟩) hβ'
      · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
    have hst : ∀ x ∈ resid (resid B m) m, (x + K) % m ∈ resid (resid B m) m := by
      intro x hx
      rw [resid_self h.Qb] at hx ⊢
      have hxk : x % K ≠ β' % K := fun e => hβ' (by rw [← e]; exact mem_resid.2 ⟨x, hx, rfl⟩)
      have hmiss := pair_miss_gen hm hK0 hKm hQ'b (x := x % K) (x' := β' % K) (mem_resid.2 ⟨x, mem_insert_of_mem hx, rfl⟩)
        (mem_resid.2 ⟨β', mem_insert_self _ _, rfl⟩) hxk
      rw [hβcl, card_singleton, ← hhdef, ← hpv] at hmiss
      have hfull := card_miss hm hK0 hKm (Int.emod_nonneg x hK0.ne') (Int.emod_lt_of_pos x hK0) hQ'b
      rw [← hhdef] at hfull
      have h0 : ((Ico 0 m).filter (fun r => r % K = x % K ∧ r ∉ insert β' (resid B m))).card = 0 := by
        omega
      have hr0 : 0 ≤ (x + K) % m := Int.emod_nonneg _ hm.ne'
      have hr1 : (x + K) % m < m := Int.emod_lt_of_pos _ hm
      have hrk : (x + K) % m % K = x % K := by rw [Int.emod_emod_of_dvd _ hKm, Int.add_emod_right]
      have hin : (x + K) % m ∈ insert β' (resid B m) := by
        by_contra hc
        rw [card_eq_zero] at h0
        exact (eq_empty_iff_forall_notMem.1 h0) _ (mem_filter.2 ⟨mem_Ico.2 ⟨hr0, hr1⟩, hrk, hc⟩)
      rcases mem_insert.1 hin with e | e
      · exact absurd (by rw [← e, hrk]) hxk
      · exact e
    obtain ⟨c, hc, hc'⟩ := hap K hK0 hKm'
    have hapQ : resid (resid B m + A) m = resid (A + B) m := by rw [add_comm, h.resid_AQ]
    exact hc' (by rw [← hapQ]; exact per_of_stable hm hst c (by rw [hapQ]; exact hc))
  have iA : resid (insert α A) K = resid A K := by
    rw [show insert α A = {α} ∪ A from rfl, resid_union]
    apply union_eq_right.2
    intro w hw; rw [show resid {α} K = {α % K} by simp [resid]] at hw
    rw [mem_singleton.1 hw]; exact mA
  have iQ : resid (insert β' (resid B m)) K = resid B K := by
    rw [show insert β' (resid B m) = {β'} ∪ resid B m from rfl, resid_union, ← h.resid_Q hKm]
    apply union_eq_right.2
    intro w hw; rw [show resid {β'} K = {β' % K} by simp [resid]] at hw
    rw [mem_singleton.1 hw]; exact mQ
  rw [iA] at hpu hU'b hSUV hSuv
  rw [iQ] at hpv hV'b hSUV hSuv
  -- the holes of `A`, `Q`
  have hmA := miss_union hm hK0 hKm h.Ab
  have hmQ := miss_union hm hK0 hKm h.Qb
  rw [h.resid_Q hKm] at hmQ
  rw [← hhdef, ← hpu] at hmA
  rw [← hhdef, ← hpv] at hmQ
  have hiA : pu - A.card = pu - (insert α A).card + 1 := by omega
  -- `γ`
  obtain ⟨γ, hγ, hγD⟩ : ∃ γ ∈ resid (insert α A + insert β' (resid B m)) m, γ ∉ resid (A + B) m := by
    by_contra hc; push Not at hc
    have := card_le_card (show resid (insert α A + insert β' (resid B m)) m ⊆ resid (A + B) m from hc)
    omega
  have hγb := hS'b γ hγ
  have hcS : γ % K ∈ resid (resid A K + resid B K) K := by
    rw [hSUV, ← resid_resid _ hKm]; exact mem_resid.2 ⟨γ, hγ, rfl⟩
  obtain ⟨w0, hw0, hw0e⟩ := mem_resid.1 hcS
  obtain ⟨x0, hx0, y0, hy0, rfl⟩ := mem_add.1 hw0
  -- pigeonhole: representations of `γ mod K` carry `h` holes
  have pig : ∀ x ∈ resid A K, ∀ y ∈ resid B K, (x + y) % K = γ % K →
      ((A.filter (fun z => z % K = x)).card : ℤ) + ((resid B m).filter (fun z => z % K = y)).card ≤ hh := by
    intro x hx y hy e
    by_contra hc
    push Not at hc
    have hyb := resid_bd hK0 hy
    set G := (A.filter (fun z => z % K = x)).image (fun t => (γ - t) % m) with hG
    have hGc : G.card = (A.filter (fun z => z % K = x)).card := by
      apply card_image_of_injOn
      intro t ht t' ht' e'
      simp only [coe_filter, Set.mem_setOf_eq] at ht ht'
      have e2 : γ - t ≡ γ - t' [ZMOD m] := e'
      have hd := Int.ModEq.dvd e2
      rw [show γ - t' - (γ - t) = t - t' by ring] at hd
      have e3 : t' ≡ t [ZMOD m] := Int.modEq_of_dvd hd
      unfold Int.ModEq at e3
      rw [Int.emod_eq_of_lt (h.Ab t ht.1).1 (h.Ab t ht.1).2,
        Int.emod_eq_of_lt (h.Ab t' ht'.1).1 (h.Ab t' ht'.1).2] at e3
      exact e3.symm
    have hcls : G ∪ (resid B m).filter (fun z => z % K = y) ⊆ (Ico 0 m).filter (fun r => r % K = y) := by
      intro r hr
      rcases mem_union.1 hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
        obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
        refine mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩, ?_⟩
        rw [Int.emod_emod_of_dvd _ hKm, Int.sub_emod, ← e, ht2, Int.sub_emod ((x + y) % K),
          Int.emod_emod_of_dvd _ (dvd_refl K), ← Int.sub_emod, show x + y - x = y by ring,
          Int.emod_eq_of_lt hyb.1 hyb.2]
      · obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
        exact mem_filter.2 ⟨mem_Ico.2 (h.Qb r hr1), hr2⟩
    have hcl := card_class (l := m) hK0 hh0 (by rw [hhK]; ring) hyb.1 hyb.2
    have h1 := card_le_card hcls
    have h2 := card_union_add_card_inter G ((resid B m).filter (fun z => z % K = y))
    obtain ⟨r, hr⟩ : (G ∩ (resid B m).filter (fun z => z % K = y)).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨hrG, hrQ⟩ := mem_inter.1 hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hrG
    obtain ⟨q, hq, hqe⟩ := mem_resid.1 (mem_filter.1 hrQ).1
    apply hγD
    refine mem_resid.2 ⟨t + q, add_mem_add (mem_filter.1 ht).1 hq, ?_⟩
    have e2 : q ≡ γ - t [ZMOD m] := by unfold Int.ModEq; rw [hqe]
    have e3 : t + q ≡ γ [ZMOD m] := by
      have := e2.add_left t; rwa [show t + (γ - t) = γ by ring] at this
    unfold Int.ModEq at e3; rw [e3, Int.emod_eq_of_lt hγb.1 hγb.2]
  have hx0b := resid_bd hK0 hx0
  have hy0b := resid_bd hK0 hy0
  have p0 := pig x0 hx0 y0 hy0 hw0e
  -- uniqueness of the representation
  have huq : UniqRep K (resid A K) (resid B K) x0 y0 := by
    intro x hx y hy e
    have hxb := resid_bd hK0 hx; have hyb := resid_bd hK0 hy
    by_cases hxx : x = x0
    · subst hxx
      refine ⟨rfl, ?_⟩
      have e2 : y ≡ y0 [ZMOD K] := Int.ModEq.add_left_cancel' x e
      unfold Int.ModEq at e2
      rwa [Int.emod_eq_of_lt hyb.1 hyb.2, Int.emod_eq_of_lt hy0b.1 hy0b.2] at e2
    · exfalso
      have hyy : y ≠ y0 := by
        intro hyy; subst hyy; apply hxx
        have e2 : x ≡ x0 [ZMOD K] := Int.ModEq.add_right_cancel' _ e
        unfold Int.ModEq at e2
        rwa [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt hx0b.1 hx0b.2] at e2
      have p1 := pig x hx y hy (by rw [e, hw0e])
      have q1 := h.pair_miss_A hK0 hKm hx0 hx (Ne.symm hxx)
      have q2 := h.pair_miss_Q hK0 hKm hy0 hy (Ne.symm hyy)
      rw [← hhdef, ← hpu] at q1
      rw [← hhdef, ← hpv] at q2
      omega
  have hcrit : ((resid (resid A K + resid B K) K).card : ℤ) + 1 = (resid A K).card + (resid B K).card := by
    rw [hSUV]; exact hSuv
  have hα0 : x0 ∈ resid A K := hx0
  -- other fibres
  have gx : ∀ x ∈ resid A K, x ≠ x0 → ∀ y ∈ resid B K, y ≠ y0 →
      2 * hh - 1 ≤ ((A.filter (fun z => z % K = x)).card : ℤ) +
        ((resid B m).filter (fun z => z % K = y)).card := by
    intro x hx hxa y hy hyb
    have q1 := h.pair_miss_A hK0 hKm hx0 hx (Ne.symm hxa)
    have q2 := h.pair_miss_Q hK0 hKm hy0 hy (Ne.symm hyb)
    rw [← hhdef, ← hpu] at q1
    rw [← hhdef, ← hpv] at q2
    omega
  rcases (show 3 ≤ hh ∨ hh = 2 by omega) with h3 | h2'
  · refine h.engine hQL hK2 hKm hcrit hx0 hy0 huq (fun x hx hxa y hy hyb => ?_)
    have := gx x hx hxa y hy hyb
    rw [← hhdef]; omega
  -- `h = 2`: the second Kemperman step
  have hm2 : m = 2 * K := by rw [h2'] at hhK; linarith
  have hnf : ((resid (resid A K + resid B K) K).card : ℤ) < K := by
    rw [hSUV]; rw [h2'] at hpS; omega
  refine h.second hKem hQL hK2 hKm hcrit hnf hx0 hy0 huq ?_
  intro k2 lU lV hk22 hk2k hk2d halign fU fV X hX hXa Y hY hYb
  have hk20 : 0 < k2 := by omega
  have hk2m : k2 ∣ m := dvd_trans hk2d hKm
  have hh4 : 4 ≤ m / k2 := by
    obtain ⟨t, ht⟩ := hk2d
    have ht2 : 2 ≤ t := by
      by_contra hc
      have : t ≤ 1 := by omega
      have : k2 * t ≤ k2 * 1 := mul_le_mul_of_nonneg_left this hk20.le
      omega
    rw [hm2, ht, show 2 * (k2 * t) = k2 * (2 * t) by ring, Int.mul_ediv_cancel_left _ hk20.ne']
    omega
  have hX0 := resid_bd hk20 hX
  have hY0 := resid_bd hk20 hY
  -- the holes over `x₀`, `y₀` are one each
  have c0A := card_miss hm hK0 hKm hx0b.1 hx0b.2 h.Ab
  have c0Q := card_miss hm hK0 hKm hy0b.1 hy0b.2 h.Qb
  rw [← hhdef, h2'] at c0A c0Q
  have n0A : 1 ≤ ((A.filter (fun z => z % K = x0)).card : ℤ) := by
    obtain ⟨t, ht, hte⟩ := mem_resid.1 hx0
    exact_mod_cast card_pos.2 ⟨t, mem_filter.2 ⟨ht, hte⟩⟩
  have n0Q : 1 ≤ (((resid B m).filter (fun z => z % K = y0)).card : ℤ) := by
    rw [← h.resid_Q hKm] at hy0
    obtain ⟨t, ht, hte⟩ := mem_resid.1 hy0
    exact_mod_cast card_pos.2 ⟨t, mem_filter.2 ⟨ht, hte⟩⟩
  set MA := (Ico 0 m).filter (fun r => r % K ∈ resid A K ∧ r ∉ A) with hMA
  set MQ := (Ico 0 m).filter (fun r => r % K ∈ resid B K ∧ r ∉ resid B m) with hMQ
  have gA := h.fA_ge hk20 hk2m hX0.1 hX0.2 (MA.filter (fun r => r % K ≠ x0 ∨ x0 % k2 = X)) (by
    intro r h0 h1 hre hrA
    have hrU : r % K ∈ resid A K := fU X hX hXa (r % K) (Int.emod_nonneg _ hK0.ne')
      (Int.emod_lt_of_pos _ hK0) (by rw [Int.emod_emod_of_dvd _ hk2d]; exact hre)
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hrU, hrA⟩, ?_⟩
    by_cases hc : r % K = x0
    · right; rw [← hc, Int.emod_emod_of_dvd _ hk2d]; exact hre
    · left; exact hc)
  have gQ := h.fQ_ge hk20 hk2m hY0.1 hY0.2 (MQ.filter (fun r => r % K ≠ y0 ∨ y0 % k2 = Y)) (by
    intro r h0 h1 hre hrB
    have hrV : r % K ∈ resid B K := fV Y hY hYb (r % K) (Int.emod_nonneg _ hK0.ne')
      (Int.emod_lt_of_pos _ hK0) (by rw [Int.emod_emod_of_dvd _ hk2d]; exact hre)
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hrV, hrB⟩, ?_⟩
    by_cases hc : r % K = y0
    · right; rw [← hc, Int.emod_emod_of_dvd _ hk2d]; exact hre
    · left; exact hc)
  have splitA := card_filter_add_card_filter_not (s := MA) (p := fun r => r % K ≠ x0 ∨ x0 % k2 = X)
  have splitQ := card_filter_add_card_filter_not (s := MQ) (p := fun r => r % K ≠ y0 ∨ y0 % k2 = Y)
  have hnotA : x0 % k2 ≠ X → ((Ico 0 m).filter (fun r => r % K = x0 ∧ r ∉ A)) ⊆
      MA.filter (fun r => ¬ (r % K ≠ x0 ∨ x0 % k2 = X)) := by
    intro hne r hr
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hr
    refine mem_filter.2 ⟨mem_filter.2 ⟨h1, by rw [h2]; exact hx0, h3⟩, ?_⟩
    push Not; exact ⟨h2, hne⟩
  have hnotQ : y0 % k2 ≠ Y → ((Ico 0 m).filter (fun r => r % K = y0 ∧ r ∉ resid B m)) ⊆
      MQ.filter (fun r => ¬ (r % K ≠ y0 ∨ y0 % k2 = Y)) := by
    intro hne r hr
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hr
    refine mem_filter.2 ⟨mem_filter.2 ⟨h1, by rw [h2]; exact hy0, h3⟩, ?_⟩
    push Not; exact ⟨h2, hne⟩
  rw [h2'] at hpu hpv
  rcases halign with e | e
  · have := card_le_card (hnotA (by rw [e]; exact Ne.symm hXa))
    omega
  · have := card_le_card (hnotQ (by rw [e]; exact Ne.symm hYb))
    omega

end UD

end Uq

end BridgePlan.Finite
