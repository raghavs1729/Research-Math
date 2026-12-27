import P.Bridge.Finite.LPQ4

/-!
# Prop E0: the quotient test (w4b l.742–758)

`fibreT`, `betaOne`: the fibre bound outside any `QD` data. `qtest`: let `K ∣ n`, `h = n/K`, and let the
classes of `P = A mod n` other than `α`, and of `Q` other than `β'`, miss at most `ηA`, `ηB` points; let
the images `U, V` modulo `K` be critical with `α + β'` uniquely represented. If
`h − 1 − (ηA + ηB) > β` and `h − (ηA + ηB) > k ≥ |P ∖ Q|, |Q ∖ P|`, then `(U, V)` has a height: two
non-exceptional classes add into `U ∪ V`; nested images go to the quotient lemma, non-nested ones have
`U ∖ V = {α}`, `V ∖ U = {β'}` and go to the two-singletons lemma.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Two fibres add to at least `|P_X| + |Q_Y| − 1` points of `T` in their class. -/
theorem fibreT {A B : Finset ℤ} {n K X Y : ℤ} (hKd : K ∣ n) (hX : X ∈ resid A K)
    (hY : Y ∈ resid B K) :
    (((resid A n).filter (fun x => x % K = X)).card : ℤ) +
      ((resid B n).filter (fun y => y % K = Y)).card - 1 ≤
      (((A + B).filter (fun t => t % K = (X + Y) % K)).card : ℤ) := by
  have hmodK : ∀ t, t % n % K = t % K := fun t => Int.emod_emod_of_dvd t hKd
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
  have hne1 : (A.filter (fun x' => x' % K = x % K)).Nonempty := ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  have hne2 : (B.filter (fun y' => y' % K = y % K)).Nonempty := ⟨y, mem_filter.2 ⟨hy, rfl⟩⟩
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
  have hsub : A.filter (fun x' => x' % K = x % K) + B.filter (fun y' => y' % K = y % K) ⊆
      (A + B).filter (fun t => t % K = (x % K + y % K) % K) := by
    intro z hz
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 hz
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx'
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy'
    exact mem_filter.2 ⟨add_mem_add hx1 hy1, by rw [Int.add_emod, hx2, hy2]⟩
  have hPA : (resid A n).filter (fun z => z % K = x % K) ⊆
      (A.filter (fun x' => x' % K = x % K)).image (· % n) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨a', ha', rfl⟩ := mem_resid.1 hz1
    exact mem_image.2 ⟨a', mem_filter.2 ⟨ha', by rwa [hmodK] at hz2⟩, rfl⟩
  have hQB : (resid B n).filter (fun z => z % K = y % K) ⊆
      (B.filter (fun y' => y' % K = y % K)).image (· % n) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨b', hb', rfl⟩ := mem_resid.1 hz1
    exact mem_image.2 ⟨b', mem_filter.2 ⟨hb', by rwa [hmodK] at hz2⟩, rfl⟩
  have e1 := (card_le_card hPA).trans card_image_le
  have e2 := (card_le_card hQB).trans card_image_le
  have e3 := card_le_card hsub
  omega

/-- A class avoiding `Λ` contributes `|T_c| − n/K` to `β`. -/
theorem betaOne {A B : Finset ℤ} {n K c : ℤ} (hn : 0 < n) (hK : 0 < K) (hKd : K ∣ n) (hc0 : 0 ≤ c)
    (hc1 : c < K) (hcU : c ∉ resid A K) (hcV : c ∉ resid B K) :
    (((A + B).filter (fun t => t % K = c)).card : ℤ) - n / K ≤
      betaR (A + B) n (resid A n ∪ resid B n) := by
  have hb := beta_ge (A + B) (resid A n ∪ resid B n) {c} hn hK hKd
    (fun c' hc' => by rw [mem_singleton.1 hc']; exact ⟨hc0, hc1⟩)
    (fun c' hc' s hs e => by
      rw [mem_singleton.1 hc'] at e
      rcases mem_union.1 hs with hs | hs
      · apply hcU; rw [← e, ← resid_resid A hKd]; exact mem_resid.2 ⟨s, hs, rfl⟩
      · apply hcV; rw [← e, ← resid_resid B hKd]; exact mem_resid.2 ⟨s, hs, rfl⟩)
  rwa [sum_singleton] at hb

/-- A residue set modulo `K` of size at most one, containing `0`, is `⊆ {0}`. -/
theorem le_one_zero {U : Finset ℤ} (h0 : (0 : ℤ) ∈ U) (h1 : U.card ≤ 1) : ∀ x ∈ U, x = 0 := by
  intro x hx
  by_contra hne
  have := card_le_card (show ({0, x} : Finset ℤ) ⊆ U by
    intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
  rw [card_pair (Ne.symm hne)] at this; omega

set_option maxHeartbeats 1600000 in
/-- **The quotient test.** -/
theorem qtest (hQL : QuotLemmaHyp) (hTS : TwoSingHyp) {A B : Finset ℤ}
    {n K α β' ηA ηB k : ℤ} (hn : 0 < n) (hK2 : 2 ≤ K) (hKd : K ∣ n)
    (h0P : (0 : ℤ) ∈ resid A n) (h0Q : (0 : ℤ) ∈ resid B n)
    (hgen : (insert n (resid A n ∪ resid B n)).gcd id = 1)
    (hα : α ∈ resid A K) (hβ : β' ∈ resid B K)
    (hdefA : ∀ X ∈ resid A K, X ≠ α → n / K - ((resid A n).filter (fun x => x % K = X)).card ≤ ηA)
    (hdefB : ∀ Y ∈ resid B K, Y ≠ β' → n / K - ((resid B n).filter (fun y => y % K = Y)).card ≤ ηB)
    (hcrit : ((resid (A + B) K).card : ℤ) + 1 = (resid A K).card + (resid B K).card)
    (huq : UniqRep K (resid A K) (resid B K) α β')
    (h1 : betaR (A + B) n (resid A n ∪ resid B n) < n / K - 1 - (ηA + ηB))
    (h2 : k < n / K - (ηA + ηB)) (hηA : 0 ≤ ηA) (hηB : 0 ≤ ηB)
    (hkA : ((resid A n ∪ resid B n).card : ℤ) ≤ (resid B n).card + k)
    (hkB : ((resid A n ∪ resid B n).card : ℤ) ≤ (resid A n).card + k) :
    ResHeight K (resid A K) (resid B K) := by
  have hK0 : 0 < K := by omega
  set U := resid A K with hU
  set V := resid B K with hV
  have hUb : ∀ x ∈ U, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hVb : ∀ x ∈ V, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have h0U : (0 : ℤ) ∈ U := by rw [hU, ← resid_resid A hKd]; exact mem_resid.2 ⟨0, h0P, by simp⟩
  have h0V : (0 : ℤ) ∈ V := by rw [hV, ← resid_resid B hKd]; exact mem_resid.2 ⟨0, h0Q, by simp⟩
  have hWe : resid (U + V) K = resid (A + B) K := resid_add A B K
  -- two non-exceptional classes add into `U ∪ V`
  have hclose : ∀ X ∈ U, X ≠ α → ∀ Y ∈ V, Y ≠ β' → (X + Y) % K ∈ U ∪ V := by
    intro X hX hXα Y hY hYβ
    by_contra hc
    have b1 := betaOne (A := A) (B := B) hn hK0 hKd (Int.emod_nonneg (X + Y) hK0.ne')
      (Int.emod_lt_of_pos _ hK0) (fun h' => hc (mem_union.2 (Or.inl h')))
      (fun h' => hc (mem_union.2 (Or.inr h')))
    have f1 := fibreT (n := n) hKd hX hY
    have := hdefA X hX hXα; have := hdefB Y hY hYβ
    omega
  -- generation: the larger image has at least two classes
  have hgen2 : ∀ W : Finset ℤ, U ⊆ W → V ⊆ W → W.card ≤ 1 → (0 : ℤ) ∈ W → False := by
    intro W hUW hVW hW1 h0W
    have hz := le_one_zero h0W hW1
    exact gen_sub hgen hK2 hKd (fun x hx => by
      rcases mem_union.1 hx with hx | hx
      · have : x % K ∈ U := by rw [hU, ← resid_resid A hKd]; exact mem_resid.2 ⟨x, hx, rfl⟩
        exact hz _ (hUW this)
      · have : x % K ∈ V := by rw [hV, ← resid_resid B hKd]; exact mem_resid.2 ⟨x, hx, rfl⟩
        exact hz _ (hVW this))
  by_cases hVU : V ⊆ U
  · refine hQL K U V hK0 hUb hVb ?_ (card_pos.2 ⟨0, h0V⟩) h0V (by rw [hWe]; exact hcrit)
      (Or.inr (Or.inr ⟨α, hα, β', hβ, huq, fun x hx hxα y hy hyβ => ?_⟩))
    · by_contra hc; push Not at hc
      exact hgen2 U subset_rfl hVU (by omega) h0U
    · have := hclose x hx hxα y hy hyβ
      rcases mem_union.1 this with h' | h'
      · exact h'
      · exact hVU h'
  by_cases hUV : U ⊆ V
  · refine resHeight_swapC (hQL K V U hK0 hVb hUb ?_ (card_pos.2 ⟨0, h0U⟩) h0U
      (by rw [show V + U = U + V from add_comm V U, hWe]; omega)
      (Or.inr (Or.inr ⟨β', hβ, α, hα, fun y' hy' x' hx' e => ?_, fun y hy hyβ x hx hxα => ?_⟩)))
    · by_contra hc; push Not at hc
      exact hgen2 V hUV subset_rfl (by omega) h0V
    · have := huq x' hx' y' hy' (by rw [add_comm x', add_comm α]; exact e)
      exact ⟨this.2, this.1⟩
    · have := hclose x hx hxα y hy hyβ
      rw [add_comm y x]
      rcases mem_union.1 this with h' | h'
      · exact hUV h'
      · exact h'
  -- non-nested: `U ∖ V = {α}`, `V ∖ U = {β'}`
  have hPQ : ((resid A n).card : ℤ) - (resid B n).card ≤ k := by
    have := card_union_add_card_inter (resid A n) (resid B n)
    have := card_le_card (show resid A n ∩ resid B n ⊆ resid B n from inter_subset_right)
    push_cast at *; omega
  have hUVα : ∀ X ∈ U, X ∉ V → X = α := by
    intro X hX hXV
    by_contra hXα
    have hdisj : Disjoint (resid B n) ((resid A n).filter (fun x => x % K = X)) := by
      rw [disjoint_left]; intro x hxQ hxP
      apply hXV; rw [← (mem_filter.1 hxP).2, hV, ← resid_resid B hKd]; exact mem_resid.2 ⟨x, hxQ, rfl⟩
    have := card_le_card (show resid B n ∪ (resid A n).filter (fun x => x % K = X) ⊆
      resid A n ∪ resid B n from union_subset subset_union_right
        ((filter_subset _ _).trans subset_union_left))
    rw [card_union_of_disjoint hdisj] at this
    have := hdefA X hX hXα
    push_cast at *; omega
  have hVUβ : ∀ Y ∈ V, Y ∉ U → Y = β' := by
    intro Y hY hYU
    by_contra hYβ
    have hdisj : Disjoint (resid A n) ((resid B n).filter (fun x => x % K = Y)) := by
      rw [disjoint_left]; intro x hxP hxQ
      apply hYU; rw [← (mem_filter.1 hxQ).2, hU, ← resid_resid A hKd]; exact mem_resid.2 ⟨x, hxP, rfl⟩
    have := card_le_card (show resid A n ∪ (resid B n).filter (fun x => x % K = Y) ⊆
      resid A n ∪ resid B n from union_subset subset_union_left
        ((filter_subset _ _).trans subset_union_right))
    rw [card_union_of_disjoint hdisj] at this
    have := hdefB Y hY hYβ
    push_cast at *; omega
  obtain ⟨X0, hX0U, hX0V⟩ := not_subset.1 hUV
  obtain ⟨Y0, hY0V, hY0U⟩ := not_subset.1 hVU
  have hαV : α ∉ V := by rw [← hUVα X0 hX0U hX0V]; exact hX0V
  have hβU : β' ∉ U := by rw [← hVUβ Y0 hY0V hY0U]; exact hY0U
  set C := U ∩ V
  have hUe : U = insert α C := by
    ext z; simp only [mem_insert, C, mem_inter]
    constructor
    · intro hz; by_cases hzV : z ∈ V
      · exact Or.inr ⟨hz, hzV⟩
      · exact Or.inl (hUVα z hz hzV)
    · rintro (rfl | ⟨hz, -⟩)
      · exact hα
      · exact hz
  have hVe : V = insert β' C := by
    ext z; simp only [mem_insert, C, mem_inter]
    constructor
    · intro hz; by_cases hzU : z ∈ U
      · exact Or.inr ⟨hzU, hz⟩
      · exact Or.inl (hVUβ z hz hzU)
    · rintro (rfl | ⟨-, hz⟩)
      · exact hβ
      · exact hz
  have hαC : α ∉ C := fun h' => hαV (mem_inter.1 h').2
  have hβC : β' ∉ C := fun h' => hβU (mem_inter.1 h').1
  have hCU : U.card = C.card + 1 := by rw [hUe, card_insert_of_notMem hαC]
  have hCV : V.card = C.card + 1 := by rw [hVe, card_insert_of_notMem hβC]
  have hR := hTS K α β' C hK0 (fun x hx => hUb x (mem_inter.1 hx).1) (hUb α hα).1 (hUb α hα).2
    (hVb β' hβ).1 (hVb β' hβ).2 (mem_inter.2 ⟨h0U, h0V⟩) hαC hβC
    (fun e => hαV (e ▸ hβ)) (by rw [← hUe, ← hVe]; exact huq)
    (by rw [← hUe, ← hVe, hWe]; push_cast at hcrit ⊢; omega)
    (fun x hx y hy => by
      have hxα : x ≠ α := fun e => hαC (e ▸ hx)
      have hyβ : y ≠ β' := fun e => hβC (e ▸ hy)
      have := hclose x (mem_inter.1 hx).1 hxα y (mem_inter.1 hy).2 hyβ
      rw [mem_union] at this
      rcases this with h' | h'
      · rw [hUe] at h'; rcases mem_insert.1 h' with h'' | h''
        · rw [h'']; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem h'')
      · rw [hVe] at h'; rcases mem_insert.1 h' with h'' | h''
        · rw [h'']; exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem h''))
  rw [hUe, hVe]; exact hR

end BridgePlan.Finite
