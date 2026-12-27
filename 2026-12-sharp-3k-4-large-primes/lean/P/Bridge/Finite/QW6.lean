import P.Bridge.Finite.QW3
import P.Bridge.Finite.QW5

/-!
(Copy of `LPQ6` in namespace `W2`: Prop Q with the size condition `κ ≤ u, v` relaxed to `κ ≤ u, v` or `κ + 1 ≤ v` or `κ + 1 ≤ u`, for w9 `lem:w9-eqsize`.)

# Prop Q: conclusion (`propQ_proof`)

Periodic sum: an image of size at most two (quotient lemma, first part, or a singleton height);
non-nested images of sizes at least three are impossible (`QPer.nonnested`); nested images
(`QPer.nested`, both orientations by `QPer.swap`). Aperiodic sum: elementary pairs (`QD.elem`) and
quasi-periods (`QD.quasi`) of Kemperman's theorem.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite.W2

set_option linter.unusedSectionVars false

namespace QPer

variable {n κ K : ℤ} {A B : Finset ℤ} (h : QPer n A B κ K)
include h

set_option maxHeartbeats 1600000 in
/-- Non-nested images of sizes at least three are impossible. -/
theorem nonnested (hK : KneserRes) (hUV : ¬ resid A K ⊆ resid B K) (hVU : ¬ resid B K ⊆ resid A K)
    (hu3 : 3 ≤ (resid A K).card) (hv3 : 3 ≤ (resid B K).card) : False := by
  have hn := h.qd.npos; have hK0 := h.Kpos; have hKd := h.hKd; have hh2 := h.h2
  obtain ⟨hW, hbud⟩ := h.sizes hK
  rw [mul_add] at hbud
  have hPb : ∀ x ∈ resid A n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hn hx
  have hQb : ∀ x ∈ resid B n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hn hx
  have hdefA : ∀ X ∈ resid A K, n / K - ((resid A n).filter (fun x => x % K = X)).card ≤
      (n / K) * (resid A K).card - (resid A n).card := by
    intro X hX
    have := def_le (Xs := resid A n) hK0 hKd hn hPb (c := X) (by rw [h.residAK]; exact hX)
    rwa [h.residAK] at this
  have hdefB : ∀ Y ∈ resid B K, n / K - ((resid B n).filter (fun x => x % K = Y)).card ≤
      (n / K) * (resid B K).card - (resid B n).card := by
    intro Y hY
    have := def_le (Xs := resid B n) hK0 hKd hn hQb (c := Y) (by rw [h.residBK]; exact hY)
    rwa [h.residBK] at this
  have hclA : ∀ X, 0 ≤ X → X < K → (((resid A n).filter (fun x => x % K = X)).card : ℤ) ≤ n / K :=
    fun X h0 h1 => class_le hK0 hKd hn hPb h0 h1
  have hclB : ∀ X, 0 ≤ X → X < K → (((resid B n).filter (fun x => x % K = X)).card : ℤ) ≤ n / K :=
    fun X h0 h1 => class_le hK0 hKd hn hQb h0 h1
  have h0U : (0 : ℤ) ∈ resid A K := by rw [← h.residAK]; exact mem_resid.2 ⟨0, h.qd.h0P, by simp⟩
  have h0V : (0 : ℤ) ∈ resid B K := by rw [← h.residBK]; exact mem_resid.2 ⟨0, h.qd.h0Q, by simp⟩
  have hi0 : 0 ≤ (n / K) * (resid A K).card - (resid A n).card := by
    have := hdefA 0 h0U; have := hclA 0 le_rfl hK0; omega
  have hj0 : 0 ≤ (n / K) * (resid B K).card - (resid B n).card := by
    have := hdefB 0 h0V; have := hclB 0 le_rfl hK0; omega
  have hβ0 := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  obtain ⟨X0, hX0U, hX0V⟩ := not_subset.1 hUV
  obtain ⟨Y0, hY0V, hY0U⟩ := not_subset.1 hVU
  -- `λ ≥ v + |P_X0|` and `λ ≥ u + |Q_Y0|`
  have hlam1 : ((resid B n).card : ℤ) + ((resid A n).filter (fun x => x % K = X0)).card ≤
      (resid A n ∪ resid B n).card := by
    have hdisj : Disjoint (resid B n) ((resid A n).filter (fun x => x % K = X0)) := by
      rw [disjoint_left]; intro x hxQ hxP
      apply hX0V; rw [← (mem_filter.1 hxP).2, ← h.residBK]; exact mem_resid.2 ⟨x, hxQ, rfl⟩
    have := card_le_card (show resid B n ∪ (resid A n).filter (fun x => x % K = X0) ⊆
      resid A n ∪ resid B n from union_subset subset_union_right
        ((filter_subset _ _).trans subset_union_left))
    rw [card_union_of_disjoint hdisj] at this
    exact_mod_cast this
  have hlam2 : ((resid A n).card : ℤ) + ((resid B n).filter (fun x => x % K = Y0)).card ≤
      (resid A n ∪ resid B n).card := by
    have hdisj : Disjoint (resid A n) ((resid B n).filter (fun x => x % K = Y0)) := by
      rw [disjoint_left]; intro x hxP hxQ
      apply hY0U; rw [← (mem_filter.1 hxQ).2, ← h.residAK]; exact mem_resid.2 ⟨x, hxP, rfl⟩
    have := card_le_card (show resid A n ∪ (resid B n).filter (fun x => x % K = Y0) ⊆
      resid A n ∪ resid B n from union_subset subset_union_left
        ((filter_subset _ _).trans subset_union_right))
    rw [card_union_of_disjoint hdisj] at this
    exact_mod_cast this
  have d1 := hdefA X0 hX0U; have d2 := hdefB Y0 hY0V
  obtain ⟨hκu, hκv⟩ : κ ≤ ((resid A n).card : ℤ) ∧ κ ≤ ((resid B n).card : ℤ) := by
    rcases h.qd.hκ with h' | h' | h'
    · exact h'
    · exfalso; omega
    · exfalso; omega
  have hi : (n / K) * (resid A K).card - (resid A n).card = 0 := by omega
  have hj : (n / K) * (resid B K).card - (resid B n).card = 0 := by omega
  have hβ : betaR (A + B) n (resid A n ∪ resid B n) = 0 := by omega
  -- both reductions are unions of full classes
  have hfullP := full_classes (X := resid A n) hK0 h.hpos (by rw [mul_comm]; exact h.nK) hPb
    (by rw [h.residAK]; omega)
  have hfullQ := full_classes (X := resid B n) hK0 h.hpos (by rw [mul_comm]; exact h.nK) hQb
    (by rw [h.residBK]; omega)
  rw [h.residAK] at hfullP; rw [h.residBK] at hfullQ
  -- `λ = h · |U ∪ V|`
  have hΛ : ((resid A n ∪ resid B n).card : ℤ) = (n / K) * (resid A K ∪ resid B K).card := by
    have hsum : (resid A n ∪ resid B n).card = ∑ c ∈ resid A K ∪ resid B K,
        ((resid A n ∪ resid B n).filter (fun x => x % K = c)).card :=
      card_eq_sum_card_fiberwise (fun x hx => by
        rcases mem_union.1 hx with hx | hx
        · exact mem_union.2 (Or.inl (by rw [← h.residAK]; exact mem_resid.2 ⟨x, hx, rfl⟩))
        · exact mem_union.2 (Or.inr (by rw [← h.residBK]; exact mem_resid.2 ⟨x, hx, rfl⟩)))
    have hc : ∀ c ∈ resid A K ∪ resid B K,
        ((((resid A n ∪ resid B n).filter (fun x => x % K = c)).card : ℕ) : ℤ) = n / K := by
      intro c hc
      have hcb : 0 ≤ c ∧ c < K := by
        rcases mem_union.1 hc with hc | hc <;> exact resid_bd hK0 hc
      rw [← card_class (l := n) hK0 h.hpos (by rw [mul_comm]; exact h.nK) hcb.1 hcb.2]
      congr 2; ext r; simp only [mem_filter, mem_Ico, mem_union]
      constructor
      · rintro ⟨hr, hrc⟩
        exact ⟨by rcases hr with hr | hr; exact hPb r hr; exact hQb r hr, hrc⟩
      · rintro ⟨⟨h0, h1⟩, hrc⟩
        refine ⟨?_, hrc⟩
        rcases mem_union.1 hc with hc | hc
        · exact Or.inl (hfullP r h0 h1 (by rw [hrc]; exact hc))
        · exact Or.inr (hfullQ r h0 h1 (by rw [hrc]; exact hc))
    have : ((resid A n ∪ resid B n).card : ℤ) = ∑ c ∈ resid A K ∪ resid B K,
        ((((resid A n ∪ resid B n).filter (fun x => x % K = c)).card : ℕ) : ℤ) := by
      exact_mod_cast hsum
    rw [this, sum_congr rfl hc, sum_const, nsmul_eq_mul]; ring
  have huv : (resid A K).card = (resid B K).card := by
    have : (n / K) * ((resid A K).card : ℤ) = (n / K) * (resid B K).card := by omega
    exact_mod_cast mul_left_cancel₀ (show n / K ≠ 0 by omega) this
  have hUVc : ((resid A K ∪ resid B K).card : ℤ) ≤ (resid B K).card + 1 := by
    have : (n / K) * ((resid A K ∪ resid B K).card : ℤ) ≤ (n / K) * ((resid B K).card + 1) := by
      nlinarith
    exact le_of_mul_le_mul_left this h.hpos
  -- a class of `W` outside `U ∪ V`
  obtain ⟨c, hcW, hcUV⟩ : ∃ c ∈ resid (A + B) K, c ∉ resid A K ∪ resid B K := by
    by_contra hno; push Not at hno
    have := card_le_card (show resid (A + B) K ⊆ resid A K ∪ resid B K from fun z hz => hno z hz)
    push_cast at hW; omega
  obtain ⟨X, hX, Y, hY, rfl⟩ := h.mem_W hcW
  have b1 := h.beta_one (Int.emod_nonneg _ hK0.ne') (Int.emod_lt_of_pos _ hK0)
    (fun h' => hcUV (mem_union.2 (Or.inl h'))) (fun h' => hcUV (mem_union.2 (Or.inr h')))
  have f1 := h.fibre_T hX hY
  have := hdefA X hX; have := hdefB Y hY
  omega

set_option maxHeartbeats 1600000 in
/-- **The periodic case.** -/
theorem goal (hK : KneserRes) (hQL : QuotLemmaHyp) :
    ∃ k' : ℕ, (k' : ℤ) ∣ n ∧ HasHeightMod A B k' := by
  have hn := h.qd.npos; have hK0 := h.Kpos; have hKd := h.hKd
  obtain ⟨hW, -⟩ := h.sizes hK
  have hcrit : ((resid (resid A K + resid B K) K).card : ℤ) + 1 =
      (resid A K).card + (resid B K).card := by rw [← h.W_eq]; omega
  have hcrit' : ((resid (resid B K + resid A K) K).card : ℤ) + 1 =
      (resid B K).card + (resid A K).card := by rw [add_comm (resid B K)]; omega
  have h0U : (0 : ℤ) ∈ resid A K := by rw [← h.residAK]; exact mem_resid.2 ⟨0, h.qd.h0P, by simp⟩
  have h0V : (0 : ℤ) ∈ resid B K := by rw [← h.residBK]; exact mem_resid.2 ⟨0, h.qd.h0Q, by simp⟩
  have hUb : ∀ x ∈ resid A K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hVb : ∀ x ∈ resid B K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have two : ∀ S : Finset ℤ, 2 ≤ S.card → ∃ y ∈ S, ∃ y' ∈ S, y ≠ y' := fun S hS =>
    one_lt_card.1 (by omega)
  by_cases hu1 : (resid A K).card ≤ 1
  · have hU0 : ∀ x ∈ resid A K, x = 0 := fun x hx => card_le_one.1 hu1 x hx 0 h0U
    by_cases hv1 : (resid B K).card ≤ 1
    · exfalso
      have hV0 : ∀ x ∈ resid B K, x = 0 := fun x hx => card_le_one.1 hv1 x hx 0 h0V
      exact gen_sub h.qd.hgen h.hK2 hKd (fun x hx => by
        rcases mem_union.1 hx with hx | hx
        · exact hU0 _ (by rw [← h.residAK]; exact mem_resid.2 ⟨x, hx, rfl⟩)
        · exact hV0 _ (by rw [← h.residBK]; exact mem_resid.2 ⟨x, hx, rfl⟩))
    · exact res_goal hK0 hKd (single_res hU0 hVb (two _ (by omega)))
  by_cases hv1 : (resid B K).card ≤ 1
  · have hV0 : ∀ x ∈ resid B K, x = 0 := fun x hx => card_le_one.1 hv1 x hx 0 h0V
    exact res_goal hK0 hKd (resHeight_swapC (single_res hV0 hUb (two _ (by omega))))
  by_cases hv2 : (resid B K).card ≤ 2
  · exact res_goal hK0 hKd (hQL K (resid A K) (resid B K) hK0 hUb hVb (by omega) (by omega) h0V
      hcrit (Or.inl hv2))
  by_cases hu2 : (resid A K).card ≤ 2
  · exact res_goal hK0 hKd (resHeight_swapC (hQL K (resid B K) (resid A K) hK0 hVb hUb (by omega)
      (by omega) h0U hcrit' (Or.inl hu2)))
  by_cases hVU : resid B K ⊆ resid A K
  · exact h.nested hK hQL hVU (by omega) (by omega)
  by_cases hUV : resid A K ⊆ resid B K
  · obtain ⟨k', hk', hH⟩ := h.swap.nested hK hQL hUV (by omega) (by omega)
    exact ⟨k', hk', hasHeightMod_swapQ hH⟩
  exact (h.nonnested hK hUV hVU (by omega) (by omega)).elim

end QPer

/-- **Prop Q, relaxed** (for `lem:w9-eqsize`): `κ + 1 ≤ |Q|` may replace `κ ≤ |P|, |Q|`. -/
theorem propQw_proof (hK : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp)
    (n : ℤ) (A B : Finset ℤ) (κ : ℤ) (hn : 3 ≤ n) (h0P : 0 ∈ resid A n) (h0Q : 0 ∈ resid B n)
    (hu : 2 ≤ (resid A n).card) (hv : 2 ≤ (resid B n).card)
    (hgen : (insert n (resid A n ∪ resid B n)).gcd id = 1)
    (hκ : κ + 1 ≤ ((resid B n).card : ℤ))
    (ha : κ + 1 ≤ ((resid A n ∪ resid B n).card : ℤ))
    (hb : ((resid (A + B) n).card : ℤ) + betaR (A + B) n (resid A n ∪ resid B n) ≤
      (resid A n).card + (resid B n).card - 1 - ((resid A n ∪ resid B n).card - κ - 1))
    (hc : ((resid (A + B) n).card : ℤ) ≤ n - 2) :
    ∃ k : ℕ, (k : ℤ) ∣ n ∧ HasHeightMod A B k := by
  have hq : QD n A B κ := ⟨hn, h0P, h0Q, hu, hv, hgen, Or.inr (Or.inl hκ), ha, hb, hc⟩
  by_cases hap : Aper n (resid (A + B) n)
  · obtain ⟨-, -, hD⟩ := hq.aper_sizes hK hap
    have hnp := hq.npos
    rcases hKem n (resid A n) (resid B n) hnp hq.Pb hq.Qb ⟨0, h0P⟩ ⟨0, h0Q⟩
        (by rw [hq.sumD]; omega) (Or.inl (by rw [hq.sumD]; exact hap)) with
      hE | ⟨k, hk2, hkn', hkn, x0, hx0, y0, hy0, hP, hQ, hcrit, huniq⟩
    · exact hq.elem hK hap hE
    · exact hq.quasi hK hQL hTS hap hk2 hkn' hkn hx0 hy0 hP hQ hcrit huniq
  · obtain ⟨K, hP⟩ := hq.per hap
    exact hP.goal hK hQL

end BridgePlan.Finite.W2
