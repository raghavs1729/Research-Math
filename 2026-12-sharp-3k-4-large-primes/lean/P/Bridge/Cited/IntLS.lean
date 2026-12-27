import P.Bridge.Cited.KemPer
import P.Bridge.Cited.IntBG2
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Lev–Smeliansky's lemma

V. F. Lev, P. Y. Smeliansky, *On addition of two distinct sets of integers*, Acta Arith. 70 (1995),
85–91, Lemma 1 (p. 85, proof Section 3, pp. 87–90, from Kneser's theorem): `A ⊆ [0, q]`, `0, q ∈ A`,
`gcd A = 1`, `B ⊆ [0, q]`, `0 ∈ B`, `δ = [q ∈ B]`: then `|A + B| ≥ min{q, |A| + |B| − 2 − δ} + |B|`.
Proof as in the source: reduction modulo `q` (`|A + B| ≥ |Ā + B̄| + |B|`), Kneser in `ℤ/q`, and a
count of `A + B` over the classes modulo the index `k` of the stabilizer.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.LS

open BridgePlan.Finite BridgePlan.Cited

theorem resid_erase {X : Finset ℤ} {q : ℤ} (hq : 0 < q) (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ q)
    (h0 : (0 : ℤ) ∈ X) : resid X q = X.erase q := by
  ext s
  simp only [mem_resid, mem_erase]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := hX x hx
    by_cases e : x = q
    · subst e; simp only [Int.emod_self]; exact ⟨hq.ne, h0⟩
    · rw [Int.emod_eq_of_lt this.1 (by omega)]; exact ⟨e, hx⟩
  · rintro ⟨hs, hx⟩
    have := hX s hx
    exact ⟨s, hx, Int.emod_eq_of_lt this.1 (by omega)⟩

/-- Removing points that collide modulo `q`. -/
theorem gap_resid {X Y : Finset ℤ} (q : ℤ) (h : Y ⊆ X) :
    (Y.card : ℤ) - (resid Y q).card ≤ X.card - (resid X q).card := by
  have e : X = Y ∪ (X \ Y) := (union_sdiff_of_subset h).symm
  have h1 : resid X q ⊆ resid Y q ∪ resid (X \ Y) q := by
    intro s hs; obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
    by_cases hy : x ∈ Y
    · exact mem_union_left _ (mem_resid.2 ⟨x, hy, rfl⟩)
    · exact mem_union_right _ (mem_resid.2 ⟨x, mem_sdiff.2 ⟨hx, hy⟩, rfl⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : (resid (X \ Y) q).card ≤ (X \ Y).card := card_image_le
  have h4 := card_sdiff_add_card_eq_card h
  omega

set_option maxHeartbeats 1600000 in
/-- **Lev–Smeliansky, Lemma 1.** -/
theorem ls1 {A B : Finset ℤ} {q : ℤ} (hq : 0 < q) (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ q)
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ q) (h0A : (0 : ℤ) ∈ A) (hqA : q ∈ A) (h0B : (0 : ℤ) ∈ B)
    (hg : A.gcd id = 1) (δ : ℤ) (hδ : δ = if q ∈ B then 1 else 0) :
    min q (A.card + B.card - 2 - δ) + B.card ≤ ((A + B).card : ℤ) := by
  by_contra hcon
  push Not at hcon
  have h1 : ((A + B).card : ℤ) ≤ A.card + 2 * B.card - 3 - δ := by
    have := min_le_right q ((A.card : ℤ) + B.card - 2 - δ); omega
  have h2 : ((A + B).card : ℤ) ≤ q + B.card - 1 := by
    have := min_le_left q ((A.card : ℤ) + B.card - 2 - δ); omega
  set Ab := resid A q with hAb
  set Bb := resid B q with hBb
  set S := resid (A + B) q with hSdef
  have cAb : (Ab.card : ℤ) = A.card - 1 := by
    rw [hAb, resid_erase hq hA h0A, card_erase_of_mem hqA]
    have := Finset.card_pos.2 (⟨0, h0A⟩ : A.Nonempty); push_cast [this]; ring
  have cBb : (Bb.card : ℤ) = B.card - δ := by
    rw [hBb, resid_erase hq hB h0B, hδ]
    split_ifs with h
    · rw [card_erase_of_mem h]; have := Finset.card_pos.2 (⟨0, h0B⟩ : B.Nonempty); push_cast [this]; ring
    · rw [erase_eq_of_notMem h]; ring
  have hAbb : ∀ x ∈ Ab, 0 ≤ x ∧ x < q := fun x hx => resid_bd hq hx
  have hBbb : ∀ x ∈ Bb, 0 ≤ x ∧ x < q := fun x hx => resid_bd hq hx
  have h0Ab : (0 : ℤ) ∈ Ab := mem_resid.2 ⟨0, h0A, by simp⟩
  have h0Bb : (0 : ℤ) ∈ Bb := mem_resid.2 ⟨0, h0B, by simp⟩
  -- (5): `|A + B| ≥ |S| + |B|`
  set Y := B ∪ B.image (· + q)
  have hYsub : Y ⊆ A + B := union_subset (fun b hb => mem_add.2 ⟨0, h0A, b, hb, by ring⟩)
    (fun z hz => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hz; exact mem_add.2 ⟨q, hqA, b, hb, by ring⟩)
  have cY : (Y.card : ℤ) = 2 * B.card - δ := by
    have e1 := card_union_add_card_inter B (B.image (· + q))
    rw [card_image_of_injective _ (add_left_injective q)] at e1
    have e2 : B ∩ B.image (· + q) = if q ∈ B then {q} else ∅ := by
      ext z; simp only [mem_inter, mem_image]
      split_ifs with h
      · simp only [mem_singleton]
        constructor
        · rintro ⟨hz, b, hb, rfl⟩; have := hB _ hz; have := hB b hb; omega
        · rintro rfl; exact ⟨h, 0, h0B, by ring⟩
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hz, b, hb, rfl⟩
        have := hB _ hz; have := hB b hb
        have : b = 0 := by omega
        subst this; simp at hz; exact h hz
    have e3 : ((B ∩ B.image (· + q)).card : ℤ) = δ := by
      rw [e2, hδ]; split_ifs <;> simp
    have e4 : ((B ∪ B.image (· + q)).card : ℤ) + (B ∩ B.image (· + q)).card = B.card + B.card := by
      exact_mod_cast e1
    change ((B ∪ B.image (· + q)).card : ℤ) = 2 * B.card - δ
    linarith
  have rY : resid Y q = Bb := by
    ext s; simp only [hBb, mem_resid, Y, mem_union, mem_image]
    constructor
    · rintro ⟨y, hy | ⟨b, hb, rfl⟩, rfl⟩
      · exact ⟨y, hy, rfl⟩
      · exact ⟨b, hb, by simp⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, Or.inl hb, rfl⟩
  have h5 := gap_resid q hYsub
  rw [rY, cY, cBb, ← hSdef] at h5
  -- Kneser in `ℤ/q`
  obtain ⟨k, hk, hkq, hper, -, hkn⟩ := kneser_holes hq ⟨0, h0Ab⟩ ⟨0, h0Bb⟩ hAbb hBbb
  rw [resid_add] at hper hkn
  rw [← hSdef] at hper hkn
  have hSb : ∀ s ∈ S, 0 ≤ s ∧ s < q := fun s hs => resid_bd hq hs
  have hSe := eq_clsU_of_per hk hkq hq hSb hper
  have hSc : (S.card : ℤ) = q / k * (resid S k).card := by
    conv_lhs => rw [hSe]
    exact card_clsU hk hkq hq
  obtain ⟨h, hqh⟩ := hkq
  have hhpos : 0 < h := by
    rcases lt_trichotomy h 0 with e | e | e
    · nlinarith
    · rw [e, mul_zero] at hqh; omega
    · exact e
  have hqk : q / k = h := by rw [hqh]; exact Int.mul_ediv_cancel_left _ hk.ne'
  rw [hqk] at hSc hkn
  by_cases hk1 : k = 1
  · -- the sum is everything
    subst hk1
    have : (resid S 1).card = 1 := by
      rw [card_eq_one]; refine ⟨0, ?_⟩
      ext z; simp only [mem_resid, mem_singleton, Int.emod_one]
      exact ⟨fun ⟨_, _, e⟩ => e.symm, fun e => ⟨0, by rw [hSdef]; exact mem_resid.2 ⟨0,
        mem_add.2 ⟨0, h0A, 0, h0B, by ring⟩, by simp⟩, by rw [e]⟩⟩
    rw [this] at hSc
    have : q = h := by rw [hqh]; ring
    omega
  have hk2 : 2 ≤ k := by omega
  have hkd : k ∣ q := ⟨h, hqh⟩
  set At := resid A k; set Bt := resid B k; set St := resid (A + B) k
  have eAt : resid Ab k = At := resid_resid' A hkd
  have eBt : resid Bb k = Bt := resid_resid' B hkd
  have eSt : resid S k = St := resid_resid' (A + B) hkd
  rw [eAt, eBt] at hkn
  rw [eSt] at hSc
  have hAt2 : 2 ≤ At.card := by
    by_contra hc
    have h0 : (0 : ℤ) ∈ At := mem_resid.2 ⟨0, h0A, by simp⟩
    have hall : ∀ a ∈ A, a % k = 0 := fun a ha =>
      card_le_one.1 (show At.card ≤ 1 by omega) _ (mem_resid.2 ⟨a, ha, rfl⟩) _ h0
    have : k ∣ A.gcd id := Finset.dvd_gcd fun a ha => Int.dvd_of_emod_eq_zero (hall a ha)
    rw [hg] at this
    have := Int.le_of_dvd one_pos this; omega
  have hStge : (At.card : ℤ) + Bt.card - 1 ≤ St.card := by
    have : h * (At.card + Bt.card) ≤ h * (St.card + 1) := by linarith
    have := le_of_mul_le_mul_left this hhpos; linarith
  have hBtS : Bt ⊆ St := fun c hc => by
    obtain ⟨b, hb, rfl⟩ := mem_resid.1 hc
    exact mem_resid.2 ⟨0 + b, add_mem_add h0A hb, by simp⟩
  set x : ℤ := Ab.card + Bb.card - S.card with hx
  have hx2 : 2 ≤ x := by omega
  -- the classes of `A + B` modulo `k`
  set F : ℤ → Finset ℤ := fun γ => (A + B).filter (fun c => c % k = γ)
  have htot : (A + B).card = ∑ γ ∈ St, (F γ).card := card_eq_sum_card_image (· % k) (A + B)
  -- classes of `B`
  set E1 := (A + B).filter (fun c => c % k ∈ Bt)
  have hE1 : E1.card = ∑ γ ∈ Bt, (F γ).card := by
    rw [card_eq_sum_card_fiberwise (s := E1) (f := (· % k)) (t := Bt) (fun c hc => (mem_filter.1 hc).2)]
    refine sum_congr rfl fun γ hγ => ?_
    congr 1; ext c; simp only [E1, F, mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hγ⟩, h2⟩
  have hE1ge : (B.card : ℤ) + h * Bt.card ≤ E1.card := by
    have hYE : Y ⊆ E1 := fun y hy => mem_filter.2 ⟨hYsub hy, by
      rcases mem_union.1 hy with hy | hy
      · exact mem_resid.2 ⟨y, hy, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
        exact mem_resid.2 ⟨b, hb, by rw [Int.add_emod, Int.emod_eq_zero_of_dvd hkd]; simp⟩⟩
    have g := gap_resid q hYE
    rw [rY, cY, cBb] at g
    have hcl : clsU q k B ⊆ resid E1 q := by
      intro ρ hρ
      simp only [clsU, mem_filter, mem_Ico] at hρ
      have hρS : ρ ∈ S := by
        rw [hSe]; simp only [clsU, mem_filter, mem_Ico]
        exact ⟨hρ.1, by rw [eSt]; exact hBtS hρ.2⟩
      obtain ⟨c, hc, e⟩ := mem_resid.1 hρS
      refine mem_resid.2 ⟨c, mem_filter.2 ⟨hc, ?_⟩, e⟩
      have : c % k = ρ % k := by rw [← e, Int.emod_emod_of_dvd c hkd]
      rw [this]; exact hρ.2
    have := card_le_card hcl
    have hc : ((clsU q k B).card : ℤ) = h * Bt.card := by rw [card_clsU hk hkd hq, hqk]
    have : ((clsU q k B).card : ℤ) ≤ (resid E1 q).card := by exact_mod_cast this
    linarith
  -- other classes
  have hholes : ∀ (X : Finset ℤ), (∀ x ∈ X, 0 ≤ x ∧ x < q) → ∀ α ∈ resid X k,
      h - ((X.filter (fun x => x % k = α)).card : ℤ) ≤ h * (resid X k).card - X.card := by
    intro X hX α hα
    have hsum : (X.card : ℤ) = ∑ β ∈ resid X k, ((X.filter (fun x => x % k = β)).card : ℤ) := by
      exact_mod_cast card_eq_sum_card_image (· % k) X
    have hnn : ∀ β ∈ resid X k, 0 ≤ h - ((X.filter (fun x => x % k = β)).card : ℤ) := by
      intro β hβ
      have := card_fib_le hk hkd hq hX (resid_bd hk hβ).1 (resid_bd hk hβ).2
      rw [hqk] at this; linarith
    have := single_le_sum hnn hα
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hsum] at this
    linarith
  have hother : ∀ γ ∈ St \ Bt, h - 1 + x ≤ ((F γ).card : ℤ) := by
    intro γ hγ
    obtain ⟨c, hc, rfl⟩ := mem_resid.1 (mem_sdiff.1 hγ).1
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hc
    set Aα := A.filter (fun y => y % k = a % k)
    set Bβ := B.filter (fun y => y % k = b % k)
    have hsub : Aα + Bβ ⊆ F ((a + b) % k) := by
      intro z hz
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := mem_add.1 hz
      obtain ⟨hy1, e1⟩ := mem_filter.1 hy1; obtain ⟨hy2, e2⟩ := mem_filter.1 hy2
      exact mem_filter.2 ⟨add_mem_add hy1 hy2, by rw [Int.add_emod, e1, e2, ← Int.add_emod]⟩
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := Aα) (t := Bβ)
      ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩ ⟨b, mem_filter.2 ⟨hb, rfl⟩⟩
    have hAα : ((Ab.filter (fun y => y % k = a % k)).card : ℤ) ≤ Aα.card := by
      have : Ab.filter (fun y => y % k = a % k) ⊆ resid Aα q := by
        intro ρ hρ; obtain ⟨hρ, e⟩ := mem_filter.1 hρ
        obtain ⟨y, hy, rfl⟩ := mem_resid.1 hρ
        exact mem_resid.2 ⟨y, mem_filter.2 ⟨hy, by rw [← e, Int.emod_emod_of_dvd y hkd]⟩, rfl⟩
      exact_mod_cast (card_le_card this).trans card_image_le
    have hBβ : ((Bb.filter (fun y => y % k = b % k)).card : ℤ) ≤ Bβ.card := by
      have : Bb.filter (fun y => y % k = b % k) ⊆ resid Bβ q := by
        intro ρ hρ; obtain ⟨hρ, e⟩ := mem_filter.1 hρ
        obtain ⟨y, hy, rfl⟩ := mem_resid.1 hρ
        exact mem_resid.2 ⟨y, mem_filter.2 ⟨hy, by rw [← e, Int.emod_emod_of_dvd y hkd]⟩, rfl⟩
      exact_mod_cast (card_le_card this).trans card_image_le
    have ha' : a % k ∈ resid Ab k := by rw [eAt]; exact mem_resid.2 ⟨a, ha, rfl⟩
    have hb' : b % k ∈ resid Bb k := by rw [eBt]; exact mem_resid.2 ⟨b, hb, rfl⟩
    have k1 := hholes Ab hAbb _ ha'
    have k2 := hholes Bb hBbb _ hb'
    rw [eAt] at k1; rw [eBt] at k2
    have := card_le_card hsub
    have hcd' : (Aα.card : ℤ) + Bβ.card - 1 ≤ (Aα + Bβ).card := by
      have : 1 ≤ Aα.card := card_pos.2 ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩
      omega
    push_cast at this
    linarith
  have hsplit := sum_sdiff hBtS (f := fun γ => ((F γ).card : ℤ))
  have hlow : ((St \ Bt).card : ℤ) * (h - 1 + x) ≤ ∑ γ ∈ St \ Bt, ((F γ).card : ℤ) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hother
  have hm : (1 : ℤ) ≤ (St \ Bt).card := by
    rw [card_sdiff_of_subset hBtS]; push_cast [card_le_card hBtS]; omega
  have htot' : ((A + B).card : ℤ) = ∑ γ ∈ St, ((F γ).card : ℤ) := by exact_mod_cast htot
  have hE1' : (E1.card : ℤ) = ∑ γ ∈ Bt, ((F γ).card : ℤ) := by exact_mod_cast hE1
  have hcs : ((St \ Bt).card : ℤ) = St.card - Bt.card := by
    rw [card_sdiff_of_subset hBtS]; push_cast [card_le_card hBtS]; ring
  have key : ((St \ Bt).card : ℤ) * (x - 1) ≤ x - 2 := by nlinarith
  nlinarith

end BridgePlan.Cited.LS
