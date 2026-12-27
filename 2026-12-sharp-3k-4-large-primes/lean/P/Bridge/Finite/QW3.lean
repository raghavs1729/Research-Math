import P.Bridge.Finite.QW2

/-!
(Copy of `LPQ3` in namespace `W2`: Prop Q with the size condition `κ ≤ u, v` relaxed to `κ ≤ u, v` or `κ + 1 ≤ v` or `κ + 1 ≤ u`, for w9 `lem:w9-eqsize`.)

# Prop Q: the aperiodic sum with a quasi-period (w4b l.685–698)

Kemperman's quasi-period `k`: off the classes `α = x₀`, `β = y₀` both reductions are unions of
classes; `α + β` is uniquely represented in the quotient; two full fibres add into a class meeting `Λ`
(else `β ≥ n/k − 1 ≥ 1`). Nested images: the quotient lemma (2). Non-nested: `u = v = κ = λ − 1`, the
images are `K ∪ {α}`, `K ∪ {β}`, and the two-singletons lemma applies.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite.W2

set_option linter.unusedSectionVars false

namespace QD

variable {n κ : ℤ} {A B : Finset ℤ} (h : QD n A B κ)
include h

set_option maxHeartbeats 1600000 in
theorem quasi (hK : KneserRes) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp)
    (hap : Aper n (resid (A + B) n)) {k x0 y0 : ℤ} (hk2 : 2 ≤ k) (hkn' : k < n) (hkn : k ∣ n)
    (hx0 : x0 ∈ resid A n) (hy0 : y0 ∈ resid B n)
    (hP : ∀ x ∈ resid A n, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < n → x' % k = x % k → x' ∈ resid A n)
    (hQ : ∀ y ∈ resid B n, y % k ≠ y0 % k → ∀ y', 0 ≤ y' → y' < n → y' % k = y % k → y' ∈ resid B n)
    (hcrit : ((resid (resid (resid A n) k + resid (resid B n) k) k).card : ℤ) + 1 =
      (resid (resid A n) k).card + (resid (resid B n) k).card)
    (huniq : ∀ x ∈ resid A n, ∀ y ∈ resid B n, (x + y) % k = (x0 + y0) % k →
      x % k = x0 % k ∧ y % k = y0 % k) :
    ∃ k' : ℕ, (k' : ℤ) ∣ n ∧ HasHeightMod A B k' := by
  have hn := h.npos
  have hk : 0 < k := by omega
  obtain ⟨hβ0, hlam, hD⟩ := h.aper_sizes hK hap
  set P := resid A n
  set Q := resid B n
  set U := resid P k
  set V := resid Q k
  have hUA : U = resid A k := resid_resid A hkn
  have hVB : V = resid B k := resid_resid B hkn
  have hmodk : ∀ t, t % n % k = t % k := fun t => Int.emod_emod_of_dvd t hkn
  have hUb : ∀ x ∈ U, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
  have hVb : ∀ x ∈ V, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
  set α := x0 % k
  set β := y0 % k
  have hαU : α ∈ U := mem_resid.2 ⟨x0, hx0, rfl⟩
  have hβV : β ∈ V := mem_resid.2 ⟨y0, hy0, rfl⟩
  have h0U : (0 : ℤ) ∈ U := mem_resid.2 ⟨0, h.h0P, by simp⟩
  have h0V : (0 : ℤ) ∈ V := mem_resid.2 ⟨0, h.h0Q, by simp⟩
  -- uniqueness in the quotient
  have huq : UniqRep k U V α β := by
    intro X hX Y hY e
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
    have : (x + y) % k = (x0 + y0) % k := by
      rw [Int.add_emod, e, ← Int.add_emod]
    exact huniq x hx y hy this
  have huq' : UniqRep k V U β α := by
    intro Y hY X hX e
    obtain ⟨h1, h2⟩ := huq X hX Y hY (by rw [add_comm X, add_comm α]; exact e)
    exact ⟨h2, h1⟩
  -- full fibres add into a class meeting `Λ`
  have hfull : ∀ X ∈ U, X ≠ α → ∀ Y ∈ V, Y ≠ β → (X + Y) % k ∈ U ∪ V := by
    intro X hX hXa Y hY hYb
    by_contra hc
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
    have hfX : ∀ r, 0 ≤ r → r < n → r % k = x % k → r ∈ resid A n :=
      hP x hx hXa
    have hfY : ∀ r, 0 ≤ r → r < n → r % k = y % k → r ∈ resid B n :=
      hQ y hy hYb
    have hnk : n = (n / k) * k := (Int.ediv_mul_cancel hkn).symm
    have hh2 : 2 ≤ n / k := by
      by_contra hc'; push Not at hc'
      have : (n / k) * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by omega) hk.le
      omega
    have f1 := fibre_lower A hk (by omega) hnk (resid_bd hk (mem_resid.2 ⟨x, hx, rfl⟩) :
      0 ≤ x % k ∧ x % k < k) hfX
    have f2 := fibre_lower B hk (by omega) hnk (resid_bd hk (mem_resid.2 ⟨y, hy, rfl⟩) :
      0 ≤ y % k ∧ y % k < k) hfY
    have hne1 : (A.filter (fun x' => x' % k = x % k)).Nonempty := card_pos.1 (by omega)
    have hne2 : (B.filter (fun y' => y' % k = y % k)).Nonempty := card_pos.1 (by omega)
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
    set c := (x % k + y % k) % k
    have hsub : A.filter (fun x' => x' % k = x % k) + B.filter (fun y' => y' % k = y % k) ⊆
        (A + B).filter (fun t => t % k = c) := by
      intro z hz
      obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 hz
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx'
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy'
      exact mem_filter.2 ⟨add_mem_add hx1 hy1, by rw [Int.add_emod, hx2, hy2]⟩
    have hT := card_le_card hsub
    have hb := beta_ge (A + B) (P ∪ Q) {c} hn hk hkn
      (fun c' hc' => by
        rw [mem_singleton.1 hc']; exact ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩)
      (fun c' hc' s hs e => by
        rw [mem_singleton.1 hc'] at e
        apply hc
        rcases mem_union.1 hs with hs | hs
        · exact mem_union.2 (Or.inl (by rw [← e]; exact mem_resid.2 ⟨s, hs, rfl⟩))
        · exact mem_union.2 (Or.inr (by rw [← e]; exact mem_resid.2 ⟨s, hs, rfl⟩)))
    rw [sum_singleton] at hb
    omega
  by_cases hVU : V ⊆ U
  · -- nested, `V ⊆ U`
    have hU2 : 2 ≤ U.card := by
      by_contra hc; push Not at hc
      exact gen_sub h.hgen hk2 hkn (fun x hx => by
        have hall : ∀ z ∈ U, z = 0 := fun z hz => card_le_one.1 (by omega) z hz 0 h0U
        rcases mem_union.1 hx with hx | hx
        · exact hall _ (mem_resid.2 ⟨x, hx, rfl⟩)
        · exact hall _ (hVU (mem_resid.2 ⟨x, hx, rfl⟩)))
    have hR := hQL k U V hk hUb hVb hU2 (card_pos.2 ⟨0, h0V⟩) h0V hcrit
      (Or.inr (Or.inr ⟨α, hαU, β, hβV, huq, fun x hx hxa y hy hyb => by
        have := hfull x hx hxa y hy hyb
        rcases mem_union.1 this with h' | h'
        · exact h'
        · exact hVU h'⟩))
    rw [hUA, hVB] at hR
    exact res_goal hk hkn hR
  by_cases hUV : U ⊆ V
  · -- nested, `U ⊆ V`
    have hV2 : 2 ≤ V.card := by
      by_contra hc; push Not at hc
      exact gen_sub h.hgen hk2 hkn (fun x hx => by
        have hall : ∀ z ∈ V, z = 0 := fun z hz => card_le_one.1 (by omega) z hz 0 h0V
        rcases mem_union.1 hx with hx | hx
        · exact hall _ (hUV (mem_resid.2 ⟨x, hx, rfl⟩))
        · exact hall _ (mem_resid.2 ⟨x, hx, rfl⟩))
    have hR := hQL k V U hk hVb hUb hV2 (card_pos.2 ⟨0, h0U⟩) h0U
      (by rw [add_comm V U]; omega)
      (Or.inr (Or.inr ⟨β, hβV, α, hαU, huq', fun y hy hyb x hx hxa => by
        have := hfull x hx hxa y hy hyb
        rw [add_comm]
        rcases mem_union.1 this with h' | h'
        · exact hUV h'
        · exact h'⟩))
    have hR' := resHeight_swapC hR
    rw [hUA, hVB] at hR'
    exact res_goal hk hkn hR'
  -- not nested: the two-singletons lemma
  obtain ⟨X0, hX0U, hX0V⟩ := not_subset.1 hUV
  obtain ⟨Y0, hY0V, hY0U⟩ := not_subset.1 hVU
  have hκ' := h.hκ
  have hcardPQ : ∀ (S S' : Finset ℤ) (z : ℤ), z ∈ S → z ∉ S' → S'.card + 1 ≤ (S ∪ S').card := by
    intro S S' z hz hz'
    have := card_le_card (show insert z S' ⊆ S ∪ S' from insert_subset (mem_union_left _ hz)
      subset_union_right)
    rwa [card_insert_of_notMem hz'] at this
  obtain ⟨p1, hp1, ep1⟩ := mem_resid.1 hX0U
  have hp1Q : p1 ∉ Q := fun h' => hX0V (by rw [← ep1]; exact mem_resid.2 ⟨p1, h', rfl⟩)
  obtain ⟨q1, hq1, eq1⟩ := mem_resid.1 hY0V
  have hq1P : q1 ∉ P := fun h' => hY0U (by rw [← eq1]; exact mem_resid.2 ⟨q1, h', rfl⟩)
  have c1 := hcardPQ P Q p1 hp1 hp1Q
  have c2 := hcardPQ Q P q1 hq1 hq1P
  rw [union_comm] at c2
  obtain ⟨hu, hv⟩ : κ ≤ (P.card : ℤ) ∧ κ ≤ (Q.card : ℤ) := by
    rcases hκ' with h' | h' | h'
    · exact h'
    · exfalso
      have e1 : ((P ∪ Q).card : ℤ) = κ + 1 := hlam
      have e2 : κ + 1 ≤ (Q.card : ℤ) := h'
      omega
    · exfalso
      have e1 : ((P ∪ Q).card : ℤ) = κ + 1 := hlam
      have e2 : κ + 1 ≤ (P.card : ℤ) := h'
      omega
  have hPQ := card_union_add_card_inter P Q
  -- `|P \ Q| = 1`, `|Q \ P| = 1`
  have hsdP : (P \ Q).card = 1 := by
    have := card_sdiff_add_card_inter P Q
    have := card_le_card (inter_subset_right : P ∩ Q ⊆ Q)
    omega
  have hsdQ : (Q \ P).card = 1 := by
    have := card_sdiff_add_card_inter Q P
    rw [inter_comm] at this
    omega
  have hnk : n = (n / k) * k := (Int.ediv_mul_cancel hkn).symm
  have hk2n : 2 * k ≤ n := by
    by_contra hc'; push Not at hc'
    have : n / k < 2 := by
      by_contra hc''; push Not at hc''
      have : 2 * k ≤ (n / k) * k := mul_le_mul_of_nonneg_right hc'' hk.le
      omega
    have : n / k ≥ 2 := by
      by_contra hc3; push Not at hc3
      have : (n / k) * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by omega) hk.le
      omega
    omega
  have only1 : ∀ (S S' : Finset ℤ) (z0 : ℤ), (S \ S').card = 1 →
      (∀ x ∈ S, x % k ≠ z0 % k → ∀ x', 0 ≤ x' → x' < n → x' % k = x % k → x' ∈ S) →
      ∀ X ∈ resid S k, X ∉ resid S' k → X = z0 % k := by
    intro S S' z0 hsd hfS X hX hXn
    by_contra hXa
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
    have hxk := resid_bd hk (mem_resid.2 ⟨x, hx, rfl⟩ : x % k ∈ resid S k)
    have hin : ∀ r, 0 ≤ r → r < n → r % k = x % k → r ∈ S \ S' := by
      intro r h0 h1 hr
      refine mem_sdiff.2 ⟨hfS x hx hXa r h0 h1 hr, fun h' => hXn ?_⟩
      rw [← hr]; exact mem_resid.2 ⟨r, h', rfl⟩
    have a1 := hin (x % k) hxk.1 (by omega) (Int.emod_emod_of_dvd x (dvd_refl k))
    have a2 := hin (x % k + k) (by omega) (by omega) (by
      rw [Int.add_emod_right, Int.emod_emod_of_dvd x (dvd_refl k)])
    have := card_le_card (show ({x % k, x % k + k} : Finset ℤ) ⊆ S \ S' by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact a1
      · exact a2)
    rw [card_pair (by omega)] at this; omega
  have hUonly := only1 P Q x0 hsdP hP
  have hVonly := only1 Q P y0 hsdQ hQ
  have hαV : α ∉ V := by
    have : X0 = α := hUonly X0 hX0U hX0V
    rw [← this]; exact hX0V
  have hβU : β ∉ U := by
    have : Y0 = β := hVonly Y0 hY0V hY0U
    rw [← this]; exact hY0U
  set Ks := U.erase α
  have hUK : U = insert α Ks := (insert_erase hαU).symm
  have hVK : V = insert β Ks := by
    ext y; simp only [mem_insert, mem_erase, Ks]
    constructor
    · intro hy
      by_cases hyU : y ∈ U
      · exact Or.inr ⟨fun e => hαV (e ▸ hy), hyU⟩
      · exact Or.inl (hVonly y hy hyU)
    · rintro (rfl | ⟨hya, hyU⟩)
      · exact hβV
      · by_contra hyV; exact hya (hUonly y hyU hyV)
  have h0K : (0 : ℤ) ∈ Ks := mem_erase.2 ⟨fun e => hαV (e ▸ h0V), h0U⟩
  have hαK : α ∉ Ks := notMem_erase α U
  have hβK : β ∉ Ks := fun h' => hβU (mem_of_mem_erase h')
  have hαβ : α ≠ β := fun e => hβU (e ▸ hαU)
  have hcU : U.card = Ks.card + 1 := by rw [hUK, card_insert_of_notMem hαK]
  have hcV : V.card = Ks.card + 1 := by rw [hVK, card_insert_of_notMem hβK]
  have hR := hTS k α β Ks hk (fun x hx => hUb x (mem_of_mem_erase hx)) (hUb α hαU).1 (hUb α hαU).2
    (hVb β hβV).1 (hVb β hβV).2 h0K hαK hβK hαβ (by rw [← hUK, ← hVK]; exact huq)
    (by rw [← hUK, ← hVK]; push_cast [hcU, hcV] at hcrit ⊢; omega)
    (fun x hx y hy => by
      have hxU := mem_of_mem_erase hx
      have hxa := ne_of_mem_erase hx
      have hyV : y ∈ V := by rw [hVK]; exact mem_insert_of_mem hy
      have hyb : y ≠ β := fun e => hβK (e ▸ hy)
      have := hfull x hxU hxa y hyV hyb
      have e : U ∪ V = insert α (insert β Ks) := by
        rw [hUK, hVK]; ext z; simp only [mem_insert, mem_union]; tauto
      rw [← e]; exact this)
  rw [← hUK, ← hVK, hUA, hVB] at hR
  exact res_goal hk hkn hR

end QD

end BridgePlan.Finite.W2
