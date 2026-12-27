import P.Bridge.Finite.LCS1
import P.Bridge.Finite.LKneser

/-!
# Prop Q (w4b `prop:w4b-Q`): tools

* `TwoSingHyp`: the two-singletons lemma (w4b `lem:w4b-2s`, from SPLIT), residue form; a named input
  like `QuotLemmaHyp`.
* `betaR_nonneg'`, `beta_ge`: `β ≥ Σ_{c ∈ C} (|T_c| − n/k)` for classes `c` modulo `k` meeting no point of
  `Λ` (the fibre bound).
* `min_period`: the least period `K` of a proper periodic residue set divides `n`; the set is a union of
  `K`-classes and its image modulo `K` is aperiodic.
* `single_res`: a height when one image is a singleton.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- **The two-singletons lemma** (w4b `lem:w4b-2s`, residue form). -/
def TwoSingHyp : Prop :=
  ∀ (n α β : ℤ) (K : Finset ℤ), 0 < n → (∀ x ∈ K, 0 ≤ x ∧ x < n) → 0 ≤ α → α < n → 0 ≤ β → β < n →
    (0 : ℤ) ∈ K → α ∉ K → β ∉ K → α ≠ β →
    UniqRep n (insert α K) (insert β K) α β →
    ((resid (insert α K + insert β K) n).card : ℤ) = 2 * K.card + 1 →
    (∀ x ∈ K, ∀ y ∈ K, (x + y) % n ∈ insert α (insert β K)) →
    ResHeight n (insert α K) (insert β K)

theorem betaR_nonneg' (T : Finset ℤ) (n : ℤ) (Λ : Finset ℤ) : 0 ≤ betaR T n Λ := by
  unfold betaR
  have : resid T n \ Λ ⊆ (T.filter (fun t => t % n ∉ Λ)).image (· % n) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_sdiff.1 hs
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs1
    exact mem_image.2 ⟨t, mem_filter.2 ⟨ht, hs2⟩, rfl⟩
  have := (card_le_card this).trans card_image_le
  omega

/-- The fibre bound, summed over classes avoiding `Λ`. -/
theorem beta_ge (T Λ C : Finset ℤ) {n k : ℤ} (hn : 0 < n) (hk : 0 < k) (hkn : k ∣ n)
    (hC : ∀ c ∈ C, 0 ≤ c ∧ c < k) (hCΛ : ∀ c ∈ C, ∀ s ∈ Λ, s % k ≠ c) :
    ∑ c ∈ C, (((T.filter (fun t => t % k = c)).card : ℤ) - n / k) ≤ betaR T n Λ := by
  set F := T.filter (fun t => t % n ∉ Λ)
  set G := C.biUnion (fun c => T.filter (fun t => t % k = c))
  have hmodk : ∀ t, t % n % k = t % k := fun t => Int.emod_emod_of_dvd t hkn
  have hGF : G ⊆ F := by
    intro t ht
    obtain ⟨c, hc, htc⟩ := mem_biUnion.1 ht
    obtain ⟨ht1, ht2⟩ := mem_filter.1 htc
    exact mem_filter.2 ⟨ht1, fun hΛ => hCΛ c hc _ hΛ (by rw [hmodk, ht2])⟩
  have hdisj : (C : Set ℤ).PairwiseDisjoint (fun c => T.filter (fun t => t % k = c)) := by
    intro c _ c' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro t ht ht'
    exact hne ((mem_filter.1 ht).2.symm.trans (mem_filter.1 ht').2)
  have hGc : G.card = ∑ c ∈ C, (T.filter (fun t => t % k = c)).card := card_biUnion hdisj
  have hresF : resid F n = resid T n \ Λ := by
    ext s; simp only [mem_resid, mem_sdiff, mem_filter, F]
    constructor
    · rintro ⟨t, ⟨ht, htΛ⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, htΛ⟩
    · rintro ⟨⟨t, ht, rfl⟩, htΛ⟩; exact ⟨t, ⟨ht, htΛ⟩, rfl⟩
  have hβ : betaR T n Λ = (F.card : ℤ) - (resid F n).card := by
    unfold betaR; rw [hresF]
  have hsplit : F.card = G.card + (F \ G).card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hGF]
  have hres : (resid F n).card ≤ (resid G n).card + (F \ G).card := by
    have : resid F n ⊆ resid G n ∪ resid (F \ G) n := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
      by_cases htG : t ∈ G
      · exact mem_union.2 (Or.inl (mem_resid.2 ⟨t, htG, rfl⟩))
      · exact mem_union.2 (Or.inr (mem_resid.2 ⟨t, mem_sdiff.2 ⟨ht, htG⟩, rfl⟩))
    exact (card_le_card this).trans ((card_union_le _ _).trans (by
      have : (resid (F \ G) n).card ≤ (F \ G).card := card_image_le
      omega))
  have hresG : ((resid G n).card : ℤ) ≤ C.card * (n / k) := by
    have hsub : resid G n ⊆ C.biUnion (fun c => (Ico 0 n).filter (fun r => r % k = c)) := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
      obtain ⟨c, hc, htc⟩ := mem_biUnion.1 ht
      exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega),
        Int.emod_lt_of_pos _ hn⟩, by rw [hmodk]; exact (mem_filter.1 htc).2⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have hpos : 0 < n / k := Int.ediv_pos_of_pos_of_dvd hn hk.le hkn
    have hcls : ∀ c ∈ C, ((((Ico 0 n).filter (fun r => r % k = c)).card : ℕ) : ℤ) = n / k :=
      fun c hc => card_class (l := n) hk hpos (Int.mul_ediv_cancel' hkn).symm (hC c hc).1 (hC c hc).2
    have h1' : ((resid G n).card : ℤ) ≤ ∑ c ∈ C, ((((Ico 0 n).filter (fun r => r % k = c)).card : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [sum_congr rfl hcls, sum_const, nsmul_eq_mul] at h1'
    exact h1'
  have hGc' : (G.card : ℤ) = ∑ c ∈ C, ((T.filter (fun t => t % k = c)).card : ℤ) := by
    rw [hGc]; push_cast; rfl
  rw [hβ, sum_sub_distrib, sum_const, nsmul_eq_mul, ← hGc']
  omega

/-- A residue height modulo a divisor gives the conclusion of Prop Q. -/
theorem res_goal {A B : Finset ℤ} {n k : ℤ} (hk : 0 < k) (hkn : k ∣ n)
    (hR : ResHeight k (resid A k) (resid B k)) : ∃ k' : ℕ, (k' : ℤ) ∣ n ∧ HasHeightMod A B k' := by
  have hkn' : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk.le
  exact ⟨k.toNat, by rw [hkn']; exact hkn,
    hasHeightMod_of_res (k := k.toNat) (by omega) (by rw [hkn']; exact hR)⟩

/-- Generation: not all residues lie in a proper subgroup. -/
theorem gen_sub {P Q : Finset ℤ} {n g : ℤ} (hgen : (insert n (P ∪ Q)).gcd id = 1) (hg : 2 ≤ g)
    (hgn : g ∣ n) (hall : ∀ x ∈ P ∪ Q, x % g = 0) : False := by
  have : g ∣ (insert n (P ∪ Q)).gcd id := Finset.dvd_gcd (fun z hz => by
    rcases mem_insert.1 hz with rfl | hz
    · exact hgn
    · exact Int.dvd_of_emod_eq_zero (hall z hz))
  rw [hgen] at this
  have := Int.le_of_dvd one_pos this; omega

/-- A height when one side is a single point. -/
theorem single_res {U V : Finset ℤ} {k x1 : ℤ} (hU : ∀ x ∈ U, x = x1)
    (hVb : ∀ y ∈ V, 0 ≤ y ∧ y < k) (hV : ∃ y ∈ V, ∃ y' ∈ V, y ≠ y') : ResHeight k U V := by
  refine ⟨fun _ => 0, fun y => (y : ℚ), fun x hx x' hx' y hy y' hy' e => ?_, Or.inr ?_⟩
  · rw [hU x hx, hU x' hx'] at e
    have e' : y % k = y' % k := by
      have := Int.ModEq.add_left_cancel' x1 (show x1 + y ≡ x1 + y' [ZMOD k] from e); exact this
    rw [Int.emod_eq_of_lt (hVb y hy).1 (hVb y hy).2,
      Int.emod_eq_of_lt (hVb y' hy').1 (hVb y' hy').2] at e'
    simp only [zero_add]; exact_mod_cast e'
  · obtain ⟨y, hy, y', hy', hne⟩ := hV
    exact ⟨y, hy, y', hy', fun e => hne (by simp only at e; exact_mod_cast e)⟩

/-- The least period of a proper periodic residue set. -/
theorem min_period {D : Finset ℤ} {n : ℤ} (hn : 0 < n) (hDb : ∀ z ∈ D, 0 ≤ z ∧ z < n)
    (hper : ∃ g, 0 < g ∧ g < n ∧ ∀ z ∈ D, (z + g) % n ∈ D) :
    ∃ K, 0 < K ∧ K < n ∧ K ∣ n ∧ (∀ z ∈ D, (z + K) % n ∈ D) ∧
      ∀ g, 0 < g → g < K → ¬ ∀ z ∈ D, (z + g) % n ∈ D := by
  classical
  set Pers := (Ico 1 n).filter (fun g => ∀ z ∈ D, (z + g) % n ∈ D)
  obtain ⟨g, hg0, hgn, hg⟩ := hper
  have hne : Pers.Nonempty := ⟨g, mem_filter.2 ⟨mem_Ico.2 ⟨by omega, hgn⟩, hg⟩⟩
  set K := Pers.min' hne
  obtain ⟨hK1, hKcl⟩ := mem_filter.1 (Pers.min'_mem hne)
  obtain ⟨hK0, hKn⟩ := mem_Ico.1 hK1
  have hmin : ∀ g', 0 < g' → g' < K → ¬ ∀ z ∈ D, (z + g') % n ∈ D := by
    intro g' h0 h1 hcl
    have := Pers.min'_le g' (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hcl⟩)
    omega
  have hgcd := closed_gcd hn hDb hKcl 1
  have hg1 : 0 < (Int.gcd K n : ℤ) := by
    have : Int.gcd K n ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
    omega
  have hgK : (Int.gcd K n : ℤ) ≤ K := Int.le_of_dvd (by omega) (Int.gcd_dvd_left K n)
  have hgeq : (Int.gcd K n : ℤ) = K := by
    by_contra hc
    exact hmin _ hg1 (by omega) (fun z hz => by simpa using hgcd z hz)
  refine ⟨K, by omega, hKn, ?_, hKcl, hmin⟩
  rw [← hgeq]; exact Int.gcd_dvd_right K n

/-- A set closed under its least period `K ∣ n`: a union of `K`-classes, `|D| = (n/K)·|D mod K|`, and
`D mod K` is aperiodic. -/
theorem period_quot {D : Finset ℤ} {n K : ℤ} (hn : 0 < n) (hDb : ∀ z ∈ D, 0 ≤ z ∧ z < n)
    (hK : 0 < K) (hKn : K ∣ n) (hcl : ∀ z ∈ D, (z + K) % n ∈ D)
    (hmin : ∀ g, 0 < g → g < K → ¬ ∀ z ∈ D, (z + g) % n ∈ D) :
    (∀ r, 0 ≤ r → r < n → r % K ∈ resid D K → r ∈ D) ∧
    (D.card : ℤ) = (n / K) * (resid D K).card ∧
    ∀ g, 0 < g → g < K → ∃ c ∈ resid D K, (c + g) % K ∉ resid D K := by
  have hpre := closed_preimage hK hn hKn hDb hcl
  have hmodK : ∀ t, t % n % K = t % K := fun t => Int.emod_emod_of_dvd t hKn
  refine ⟨hpre, ?_, ?_⟩
  · have hsum : D.card = ∑ c ∈ resid D K, (D.filter (fun z => z % K = c)).card :=
      card_eq_sum_card_fiberwise (fun z hz => mem_resid.2 ⟨z, hz, rfl⟩)
    have hpos : 0 < n / K := Int.ediv_pos_of_pos_of_dvd hn hK.le hKn
    have hc : ∀ c ∈ resid D K, (((D.filter (fun z => z % K = c)).card : ℕ) : ℤ) = n / K := by
      intro c hc
      have hcb := resid_bd hK hc
      rw [← card_class (l := n) hK hpos (Int.mul_ediv_cancel' hKn).symm hcb.1 hcb.2]
      congr 2; ext r; simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨hr, hrc⟩; exact ⟨hDb r hr, hrc⟩
      · rintro ⟨⟨h0, h1⟩, hrc⟩; exact ⟨hpre r h0 h1 (by rw [hrc]; exact hc), hrc⟩
    have : (D.card : ℤ) = ∑ c ∈ resid D K, (((D.filter (fun z => z % K = c)).card : ℕ) : ℤ) := by
      exact_mod_cast hsum
    rw [this, sum_congr rfl hc, sum_const, nsmul_eq_mul]; ring
  · intro g hg0 hgK
    by_contra hno
    push Not at hno
    apply hmin g hg0 hgK
    intro z hz
    have hzb := hDb z hz
    apply hpre _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hn)
    rw [hmodK]
    have := hno (z % K) (mem_resid.2 ⟨z, hz, rfl⟩)
    have e : (z % K + g) % K = (z + g) % K := by
      rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl K), ← Int.add_emod]
    rwa [e] at this

end BridgePlan.Finite
