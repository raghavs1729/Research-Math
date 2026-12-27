import P.Bridge.Cited.IntThmA

/-!
# `BG.RHyp` proved

`A ≠ B ⊆ [0, ℓ]`, `0, ℓ ∈ A ∩ B`, `|A| = |B| = k`, `gcd A = gcd B = 1`, `ℓ ≥ 2k − 2`: then
`|A + B| ≠ 3k − 3`. Direct proof (not the one of the cited source, which is not available), from
Kneser's theorem, in the style of Lev–Smeliansky's Lemma 1:

1. modulo `ℓ`, every residue of `Ā ∪ B̄` has two representatives in `A + B` (`0` has three), so
   `|A + B| ≥ |S| + |Ā ∪ B̄| + 1` with `S = Ā + B̄`, and `|Ā ∪ B̄| ≥ k` as `A ≠ B`; so
   `|S| ≤ 2k − 4 = |Ā| + |B̄| − 2` and `S` is periodic (Kneser), with index `k'`, `1 < k' < ℓ`;
2. counting `A + B` over the classes modulo `k'` (`half`): the classes of `B` carry at least
   `h|B̃| + |(Ā ∪ B̄) ∩ B̃-classes| + 1` elements, every other class at least `2h − 1 − (holes)`; this
   forces `|S̃| = |B̃| + 1` and puts `Ā ∖ B̄` outside the classes of `B̃`; symmetrically for `A`;
3. then `|Ã| = |B̃| = 2`, `A` in classes `{0, γ₀}`, `B` in `{0, γ₁}`, `γ₀ ≠ γ₁`, and the three classes
   `γ₀, γ₁, 0` already carry `3k − 2` elements.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.BG

open BridgePlan.Finite BridgePlan.Cited LS

/-- Doubled residues, over the classes selected by `p`. -/
theorem countP {A B : Finset ℤ} {q : ℤ} (hq : 0 < q) (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ q)
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ q) (h0A : (0 : ℤ) ∈ A) (hqA : q ∈ A) (h0B : (0 : ℤ) ∈ B)
    (hqB : q ∈ B) (p : ℤ → Prop) [DecidablePred p] (hp : ∀ x, p (x % q) ↔ p x) :
    ((resid ((A + B).filter p) q).card : ℤ) + ((resid A q ∪ resid B q).filter p).card +
      (if p 0 then 1 else 0) ≤ ((A + B).filter p).card := by
  set W := A ∪ B
  have hW : ∀ w ∈ W, 0 ≤ w ∧ w ≤ q := fun w hw => by
    rcases mem_union.1 hw with h | h; exact hA w h; exact hB w h
  have h0W : (0 : ℤ) ∈ W := mem_union_left _ h0A
  have hqW : q ∈ W := mem_union_left _ hqA
  have hU : resid A q ∪ resid B q = W.erase q := by
    rw [← resid_erase hq hW h0W]; exact (image_union _ _).symm
  have hpq : p q ↔ p 0 := by rw [← hp q, Int.emod_self]
  have hsh : ∀ x, p (x + q) ↔ p x := fun x => by rw [← hp (x + q), Int.add_emod_right, hp]
  set WP := W.filter p
  set Y := WP ∪ WP.image (· + q)
  have hY : Y ⊆ (A + B).filter p := by
    apply union_subset
    · intro w hw; obtain ⟨hw, hpw⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨?_, hpw⟩
      rcases mem_union.1 hw with h | h
      · exact mem_add.2 ⟨w, h, 0, h0B, by ring⟩
      · exact mem_add.2 ⟨0, h0A, w, h, by ring⟩
    · intro z hz; obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      obtain ⟨hw, hpw⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨?_, (hsh w).2 hpw⟩
      rcases mem_union.1 hw with h | h
      · exact mem_add.2 ⟨w, h, q, hqB, rfl⟩
      · exact mem_add.2 ⟨q, hqA, w, h, by ring⟩
  have g := gap_resid q hY
  have hUf : (resid A q ∪ resid B q).filter p = WP.erase q := by
    rw [hU]; ext x; simp only [mem_filter, mem_erase, WP]; tauto
  have rY : resid Y q = resid WP q := by
    ext s; simp only [Y, mem_resid, mem_union, mem_image]
    constructor
    · rintro ⟨y, hy | ⟨w, hw, rfl⟩, rfl⟩
      · exact ⟨y, hy, rfl⟩
      · exact ⟨w, hw, by simp⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, Or.inl hw, rfl⟩
  have cI : (WP ∩ WP.image (· + q)).card = if p 0 then 1 else 0 := by
    have : WP ∩ WP.image (· + q) = if p 0 then {q} else ∅ := by
      ext z; simp only [mem_inter, mem_image, WP, mem_filter]
      split_ifs with h
      · simp only [mem_singleton]
        constructor
        · rintro ⟨⟨hz, -⟩, w, ⟨hw, -⟩, rfl⟩; have := hW _ hz; have := hW w hw; omega
        · rintro rfl; exact ⟨⟨hqW, hpq.2 h⟩, 0, ⟨h0W, h⟩, by ring⟩
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨⟨hz, -⟩, w, ⟨hw, hpw⟩, rfl⟩
        have := hW _ hz; have := hW w hw
        have : w = 0 := by omega
        subst this; exact h hpw
    rw [this]; split_ifs <;> simp
  have cY : (Y.card : ℤ) = 2 * WP.card - (if p 0 then 1 else 0) := by
    have e1 := card_union_add_card_inter WP (WP.image (· + q))
    rw [card_image_of_injective _ (add_left_injective q), cI] at e1
    change ((WP ∪ WP.image (· + q)).card : ℤ) = _
    split_ifs at e1 ⊢ <;> push_cast <;> omega
  have cWP : (resid WP q).card + (if p 0 then 1 else 0) = WP.card ∧
      (WP.erase q).card + (if p 0 then 1 else 0) = WP.card := by
    split_ifs with h
    · have h0 : (0 : ℤ) ∈ WP := mem_filter.2 ⟨h0W, h⟩
      have hqP : q ∈ WP := mem_filter.2 ⟨hqW, hpq.2 h⟩
      rw [resid_erase (X := WP) hq (fun w hw => hW w (mem_filter.1 hw).1) h0]
      have := card_erase_add_one hqP; omega
    · have hqP : q ∉ WP := fun hm => h (hpq.1 (mem_filter.1 hm).2)
      have : resid WP q = WP := by
        ext s; simp only [mem_resid]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have := hW w (mem_filter.1 hw).1
          have hwq : w ≠ q := fun e => hqP (e ▸ hw)
          rwa [Int.emod_eq_of_lt this.1 (by omega)]
        · intro hs; have := hW s (mem_filter.1 hs).1
          have hwq : s ≠ q := fun e => hqP (e ▸ hs)
          exact ⟨s, hs, Int.emod_eq_of_lt this.1 (by omega)⟩
      rw [this, erase_eq_of_notMem hqP]; simp
  rw [rY, cY] at g
  rw [hUf]
  obtain ⟨c1, c2⟩ := cWP
  split_ifs at g c1 c2 ⊢ <;> push_cast at * <;> omega


theorem resid_cls {X : Finset ℤ} {k : ℤ} (hk : 0 < k) : resid (resid X k) k = resid X k := by
  ext s; simp only [mem_resid]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x % k, ⟨x, hx, rfl⟩, by simp⟩

/-- Holes of `X` over its classes modulo `k`. -/
theorem holes {X : Finset ℤ} {q k h : ℤ} (hq : 0 < q) (hk : 0 < k) (hkd : k ∣ q) (hqk : q / k = h)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < q) {α : ℤ} (hα : α ∈ resid X k) :
    h - ((X.filter (fun x => x % k = α)).card : ℤ) ≤ h * (resid X k).card - X.card := by
  have hsum : (X.card : ℤ) = ∑ β ∈ resid X k, ((X.filter (fun x => x % k = β)).card : ℤ) := by
    exact_mod_cast card_eq_sum_card_image (· % k) X
  have hnn : ∀ β ∈ resid X k, 0 ≤ h - ((X.filter (fun x => x % k = β)).card : ℤ) := by
    intro β hβ
    have := card_fib_le hk hkd hq hX (resid_bd hk hβ).1 (resid_bd hk hβ).2
    rw [hqk] at this; linarith
  have := single_le_sum hnn hα
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hsum] at this
  linarith

set_option maxHeartbeats 1600000 in
/-- The count over the classes of `B` (step 2). -/
theorem half {A B : Finset ℤ} {q K k h : ℤ} (hq : 0 < q) (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ q)
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ q) (h0A : (0 : ℤ) ∈ A) (hqA : q ∈ A) (h0B : (0 : ℤ) ∈ B)
    (hqB : q ∈ B) (hcA : (A.card : ℤ) = K) (hcB : (B.card : ℤ) = K)
    (hk : 0 < k) (hqh : q = k * h) (hh : 0 < h)
    (hcov : ∀ ρ, 0 ≤ ρ → ρ < q → ρ % k ∈ resid (A + B) k → ρ ∈ resid (A + B) q)
    (hS : ((resid (A + B) q).card : ℤ) = h * (resid (A + B) k).card)
    (hkn : h * (resid A k).card + h * (resid B k).card ≤ (resid (A + B) q).card + h)
    (hs : ((A + B).card : ℤ) = 3 * K - 3) (hU : K ≤ ((resid A q ∪ resid B q).card : ℤ))
    (hAt2 : 2 ≤ (resid A k).card) :
    (resid (A + B) k).card = (resid B k).card + 1 ∧ ∀ a ∈ A, a ∉ B → a % k ∉ resid B k := by
  have hkd : k ∣ q := ⟨h, hqh⟩
  have hqk : q / k = h := by rw [hqh]; exact Int.mul_ediv_cancel_left _ hk.ne'
  have cAb : ((resid A q).card : ℤ) = K - 1 := by
    rw [resid_erase hq hA h0A, card_erase_of_mem hqA]
    have := Finset.card_pos.2 (⟨0, h0A⟩ : A.Nonempty); push_cast [this]; omega
  have cBb : ((resid B q).card : ℤ) = K - 1 := by
    rw [resid_erase hq hB h0B, card_erase_of_mem hqB]
    have := Finset.card_pos.2 (⟨0, h0B⟩ : B.Nonempty); push_cast [this]; omega
  set Ab := resid A q; set Bb := resid B q; set S := resid (A + B) q
  set At := resid A k; set Bt := resid B k; set St := resid (A + B) k
  have hAbb : ∀ x ∈ Ab, 0 ≤ x ∧ x < q := fun x hx => resid_bd hq hx
  have hBbb : ∀ x ∈ Bb, 0 ≤ x ∧ x < q := fun x hx => resid_bd hq hx
  have eAt : resid Ab k = At := resid_resid' A hkd
  have eBt : resid Bb k = Bt := resid_resid' B hkd
  -- global count
  have gl0 := countP hq hA hB h0A hqA h0B hqB (fun _ => True) (fun _ => Iff.rfl)
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial), if_true] at gl0
  have gl : (S.card : ℤ) + (Ab ∪ Bb).card + 1 ≤ (A + B).card := by push_cast at gl0; exact gl0
  have hP : h * (St.card : ℤ) ≤ 2 * K - 4 := by rw [← hS]; omega
  have hStge : (At.card : ℤ) + Bt.card - 1 ≤ St.card := by
    have : h * (At.card + Bt.card) ≤ h * (St.card + 1) := by linarith
    have := le_of_mul_le_mul_left this hh; linarith
  have hBtS : Bt ⊆ St := fun c hc => by
    obtain ⟨b, hb, rfl⟩ := mem_resid.1 hc
    exact mem_resid.2 ⟨0 + b, add_mem_add h0A hb, by simp⟩
  -- the classes of `B`
  set p : ℤ → Prop := fun x => x % k ∈ Bt
  have hp : ∀ x, p (x % q) ↔ p x := fun x => by simp only [p, Int.emod_emod_of_dvd x hkd]
  have cB := countP hq hA hB h0A hqA h0B hqB p hp
  have hp0 : p 0 := by simp only [p, Int.zero_emod]; exact mem_resid.2 ⟨0, h0B, by simp⟩
  rw [if_pos hp0] at cB
  have hcl : (Ico 0 q).filter p ⊆ resid ((A + B).filter p) q := by
    intro ρ hρ
    obtain ⟨hρ, hpρ⟩ := mem_filter.1 hρ
    rw [mem_Ico] at hρ
    obtain ⟨c, hc, e⟩ := mem_resid.1 (hcov ρ hρ.1 hρ.2 (hBtS hpρ))
    exact mem_resid.2 ⟨c, mem_filter.2 ⟨hc, (hp c).1 (by rw [e]; exact hpρ)⟩, e⟩
  have ccl : (((Ico 0 q).filter p).card : ℤ) = h * Bt.card := by
    have e : (Ico 0 q).filter p = clsU q k Bt := by
      simp only [clsU, p]; rw [resid_cls hk]
    rw [e, card_clsU hk hkd hq, hqk, resid_cls hk]
  have hUB : (Bb.card : ℤ) ≤ ((Ab ∪ Bb).filter p).card := by
    exact_mod_cast card_le_card fun b hb => mem_filter.2 ⟨mem_union_right _ hb, by
      simp only [p]; rw [← eBt]; exact mem_resid.2 ⟨b, hb, rfl⟩⟩
  have cB2 : ((resid ((A + B).filter p) q).card : ℤ) + ((Ab ∪ Bb).filter p).card + 1 ≤
      ((A + B).filter p).card := by push_cast at cB; exact cB
  have cB' : h * (Bt.card : ℤ) + ((Ab ∪ Bb).filter p).card + 1 ≤ ((A + B).filter p).card := by
    have := card_le_card hcl
    have : (((Ico 0 q).filter p).card : ℤ) ≤ (resid ((A + B).filter p) q).card := by exact_mod_cast this
    linarith
  -- the other classes
  set F : ℤ → Finset ℤ := fun γ => (A + B).filter (fun c => c % k = γ)
  have hother : ∀ γ ∈ St \ Bt, 2 * h - 1 - (h * At.card - Ab.card) - (h * Bt.card - Bb.card) ≤
      ((F γ).card : ℤ) := by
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
    have hcd := cd (A := Aα) (B := Bβ) ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩ ⟨b, mem_filter.2 ⟨hb, rfl⟩⟩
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
    have k1 := holes hq hk hkd hqk hAbb ha'
    have k2 := holes hq hk hkd hqk hBbb hb'
    rw [eAt] at k1; rw [eBt] at k2
    have := card_le_card hsub
    push_cast at this
    linarith
  -- totals
  have htot : ((A + B).card : ℤ) = ∑ γ ∈ St, ((F γ).card : ℤ) := by
    exact_mod_cast card_eq_sum_card_image (· % k) (A + B)
  have hE1 : (((A + B).filter p).card : ℤ) = ∑ γ ∈ Bt, ((F γ).card : ℤ) := by
    rw [card_eq_sum_card_fiberwise (s := (A + B).filter p) (f := (· % k)) (t := Bt)
      (fun c hc => (mem_filter.1 hc).2)]
    push_cast
    refine sum_congr rfl fun γ hγ => ?_
    congr 2; ext c; simp only [F, p, mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hγ⟩, h2⟩
  have hsplit := sum_sdiff hBtS (f := fun γ => ((F γ).card : ℤ))
  set m : ℤ := ((St \ Bt).card : ℤ)
  have hlow : m * (2 * h - 1 - (h * At.card - Ab.card) - (h * Bt.card - Bb.card)) ≤
      ∑ γ ∈ St \ Bt, ((F γ).card : ℤ) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hother
  have hcs : m = St.card - Bt.card := by
    simp only [m]; rw [card_sdiff_of_subset hBtS]; push_cast [card_le_card hBtS]; ring
  have hm1 : 1 ≤ m := by omega
  -- arithmetic: `m = 1` and no residue of `Ā ∖ B̄` in the classes of `B̃`
  have hholes : h * At.card - Ab.card + (h * Bt.card - Bb.card) ≤ h * St.card + h - 2 * K + 2 := by
    rw [← hS]; linarith
  set t := 2 * K - 3 - h * St.card
  have ht1 : 1 ≤ t := by omega
  have key : m * (h + t) ≤ m * (2 * h - 1 - (h * At.card - Ab.card) - (h * Bt.card - Bb.card)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by omega)
  have hmh : m * h = h * St.card - h * Bt.card := by rw [hcs]; ring
  have hmt : t + (m - 1) ≤ m * t := by
    have e : (m - 1) * (t - 1) = m * t - m - t + 1 := by ring
    have := mul_nonneg (show (0 : ℤ) ≤ m - 1 by omega) (show (0 : ℤ) ≤ t - 1 by omega)
    linarith
  have e2 : m * (h + t) = m * h + m * t := by ring
  have hchain : h * (Bt.card : ℤ) + ((Ab ∪ Bb).filter p).card + 1 + m * (h + t) ≤ 3 * K - 3 := by
    linarith
  have hm : m = 1 := by
    have : t + (m - 1) + (h * (St.card : ℤ)) + (Bb.card : ℤ) + 1 ≤ 3 * K - 3 := by linarith
    omega
  have hUeq : ((Ab ∪ Bb).filter p).card = Bb.card := by
    rw [hm, one_mul] at hchain
    have : (((Ab ∪ Bb).filter p).card : ℤ) ≤ Bb.card := by
      have h1 : m * h = h := by rw [hm, one_mul]
      have : h * (Bt.card : ℤ) + h = h * St.card := by linarith
      linarith
    omega
  refine ⟨by omega, fun a ha haB hak => ?_⟩
  have haq : a ≠ q := fun e => haB (e ▸ hqB)
  have hab := hA a ha
  have haAb : a ∈ Ab := mem_resid.2 ⟨a, ha, Int.emod_eq_of_lt hab.1 (by omega)⟩
  have hsubB : Bb ⊆ (Ab ∪ Bb).filter p := fun b hb => mem_filter.2 ⟨mem_union_right _ hb, by
    simp only [p]; rw [← eBt]; exact mem_resid.2 ⟨b, hb, rfl⟩⟩
  have heq := eq_of_subset_of_card_le hsubB (by omega)
  have : a ∈ Bb := by
    rw [heq]; exact mem_filter.2 ⟨mem_union_left _ haAb, hak⟩
  have e : Bb = B.erase q := resid_erase hq hB h0B
  rw [e] at this
  exact haB (mem_erase.1 this).2


set_option maxHeartbeats 1600000 in
/-- **`RHyp` proved.** -/
theorem rHyp : RHyp := by
  intro A B q hA hB h0A hqA h0B hqB hne hc hgA hgB hl hs
  set K : ℤ := (A.card : ℤ)
  have hcB : (B.card : ℤ) = K := by simp only [K]; rw [hc]
  have hK3 : 3 ≤ K := by
    by_contra hK
    have h2 : A.card ≤ 2 := by omega
    have hq0 : 0 < q := by
      by_contra hq; push Not at hq
      have hq' : q = 0 := le_antisymm hq (hA q hqA).1
      have : A.gcd id = 0 := by
        rw [Finset.gcd_eq_zero_iff]; intro a ha; have := hA a ha; simp; omega
      rw [this] at hgA; exact zero_ne_one hgA
    have hpair : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x ∧ x ≤ q) → (0 : ℤ) ∈ X → q ∈ X → X.card ≤ 2 →
        X = {0, q} := by
      intro X hX h0 hqX h2
      symm; apply eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact h0; exact hqX
      · rw [card_pair (by omega)]; exact h2
    exact hne ((hpair A hA h0A hqA h2).trans (hpair B hB h0B hqB (by omega)).symm)
  have hq : 0 < q := by omega
  -- step 1
  have cAb : ((resid A q).card : ℤ) = K - 1 := by
    rw [resid_erase hq hA h0A, card_erase_of_mem hqA]
    have := Finset.card_pos.2 (⟨0, h0A⟩ : A.Nonempty); push_cast [this]; ring
  have cBb : ((resid B q).card : ℤ) = K - 1 := by
    rw [resid_erase hq hB h0B, card_erase_of_mem hqB]
    have := Finset.card_pos.2 (⟨0, h0B⟩ : B.Nonempty); push_cast [this]; omega
  have hU : K ≤ ((resid A q ∪ resid B q).card : ℤ) := by
    by_contra hcon
    have h1 := card_le_card (subset_union_left (s₁ := resid A q) (s₂ := resid B q))
    have h2 := card_le_card (subset_union_right (s₁ := resid A q) (s₂ := resid B q))
    have e1 : resid A q = resid A q ∪ resid B q :=
      eq_of_subset_of_card_le subset_union_left (by omega)
    have e2 : resid B q = resid A q ∪ resid B q :=
      eq_of_subset_of_card_le subset_union_right (by omega)
    apply hne
    rw [← insert_erase hqA, ← insert_erase hqB, ← resid_erase hq hA h0A, ← resid_erase hq hB h0B,
      e1, ← e2]
  have gl0 := countP hq hA hB h0A hqA h0B hqB (fun _ => True) (fun _ => Iff.rfl)
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial), if_true] at gl0
  push_cast at gl0
  -- Kneser in `ℤ/q`
  have hAbb : ∀ x ∈ resid A q, 0 ≤ x ∧ x < q := fun x hx => resid_bd hq hx
  have hBbb : ∀ x ∈ resid B q, 0 ≤ x ∧ x < q := fun x hx => resid_bd hq hx
  have h0Ab : (0 : ℤ) ∈ resid A q := mem_resid.2 ⟨0, h0A, by simp⟩
  have h0Bb : (0 : ℤ) ∈ resid B q := mem_resid.2 ⟨0, h0B, by simp⟩
  obtain ⟨k, hk, hkq, hper, -, hkn⟩ := kneser_holes hq ⟨0, h0Ab⟩ ⟨0, h0Bb⟩ hAbb hBbb
  rw [resid_add] at hper hkn
  have hSb : ∀ s ∈ resid (A + B) q, 0 ≤ s ∧ s < q := fun s hs => resid_bd hq hs
  have hSe := eq_clsU_of_per hk hkq hq hSb hper
  have hSc : ((resid (A + B) q).card : ℤ) = q / k * (resid (resid (A + B) q) k).card := by
    conv_lhs => rw [hSe]
    exact card_clsU hk hkq hq
  obtain ⟨h, hqh⟩ := hkq
  have hhpos : 0 < h := by
    rcases lt_trichotomy h 0 with e | e | e
    · nlinarith
    · rw [e, mul_zero] at hqh; omega
    · exact e
  have hqk : q / k = h := by rw [hqh]; exact Int.mul_ediv_cancel_left _ hk.ne'
  have hkd : k ∣ q := ⟨h, hqh⟩
  rw [hqk, resid_resid' (A + B) hkd] at hSc
  rw [hqk, resid_resid' A hkd, resid_resid' B hkd] at hkn
  have hcov : ∀ ρ, 0 ≤ ρ → ρ < q → ρ % k ∈ resid (A + B) k → ρ ∈ resid (A + B) q := by
    intro ρ h0 h1 h2
    rw [hSe]; simp only [clsU, mem_filter, mem_Ico]
    exact ⟨⟨h0, h1⟩, by rw [resid_resid' (A + B) hkd]; exact h2⟩
  by_cases hk1 : k = 1
  · subst hk1
    have : (resid (A + B) 1).card = 1 := by
      rw [card_eq_one]; refine ⟨0, ?_⟩
      ext z; simp only [mem_resid, mem_singleton, Int.emod_one]
      exact ⟨fun ⟨_, _, e⟩ => e.symm, fun e => ⟨0, mem_add.2 ⟨0, h0A, 0, h0B, by ring⟩, e.symm⟩⟩
    rw [this] at hSc
    have : q = h := by rw [hqh]; ring
    omega
  have hk2 : 2 ≤ k := by omega
  have ht2 : ∀ X : Finset ℤ, (0 : ℤ) ∈ X → X.gcd id = 1 → 2 ≤ (resid X k).card := by
    intro X h0 hg
    by_contra hc'
    have h0' : (0 : ℤ) ∈ resid X k := mem_resid.2 ⟨0, h0, by simp⟩
    have hall : ∀ a ∈ X, a % k = 0 := fun a ha =>
      card_le_one.1 (show (resid X k).card ≤ 1 by omega) _ (mem_resid.2 ⟨a, ha, rfl⟩) _ h0'
    have : k ∣ X.gcd id := Finset.dvd_gcd fun a ha => Int.dvd_of_emod_eq_zero (hall a ha)
    rw [hg] at this
    have := Int.le_of_dvd one_pos this; omega
  have hAt2 := ht2 A h0A hgA
  have hBt2 := ht2 B h0B hgB
  obtain ⟨hm1, hout1⟩ := half hq hA hB h0A hqA h0B hqB rfl hcB hk hqh hhpos hcov hSc hkn
    (by rw [hs]) hU hAt2
  obtain ⟨hm2, hout2⟩ := half (A := B) (B := A) hq hB hA h0B hqB h0A hqA hcB rfl hk hqh hhpos
    (by rw [add_comm]; exact hcov) (by rw [add_comm]; exact hSc) (by rw [add_comm B A]; linarith)
    (by rw [add_comm, hs]) (by rw [union_comm]; exact hU) hBt2
  rw [add_comm B A] at hm2
  -- step 3
  have hStge : ((resid A k).card : ℤ) + (resid B k).card - 1 ≤ (resid (A + B) k).card := by
    have : h * ((resid A k).card + (resid B k).card : ℤ) ≤ h * ((resid (A + B) k).card + 1) := by
      rw [hSc] at hkn; linarith
    have := le_of_mul_le_mul_left this hhpos; linarith
  have hA2 : (resid A k).card = 2 := by omega
  have hB2 : (resid B k).card = 2 := by omega
  obtain ⟨a, ha, haB⟩ : ∃ a ∈ A, a ∉ B := by
    by_contra hcon; push Not at hcon
    exact hne (eq_of_subset_of_card_le hcon (by omega))
  obtain ⟨b, hb, hbA⟩ : ∃ b ∈ B, b ∉ A := by
    by_contra hcon; push Not at hcon
    exact hne (eq_of_subset_of_card_le hcon (by omega)).symm
  set g0 := a % k; set g1 := b % k
  have hg0 : g0 ∉ resid B k := hout1 a ha haB
  have hg1 : g1 ∉ resid A k := hout2 b hb hbA
  have hz0 : (0 : ℤ) ∈ resid B k := mem_resid.2 ⟨0, h0B, by simp⟩
  have hz0' : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h0A, by simp⟩
  have hg0A : g0 ∈ resid A k := mem_resid.2 ⟨a, ha, rfl⟩
  have hg1B : g1 ∈ resid B k := mem_resid.2 ⟨b, hb, rfl⟩
  have hg00 : g0 ≠ 0 := fun e => hg0 (e ▸ hz0)
  have hg10 : g1 ≠ 0 := fun e => hg1 (e ▸ hz0')
  have hg01 : g0 ≠ g1 := fun e => hg0 (e ▸ hg1B)
  have two : ∀ (X : Finset ℤ) (g : ℤ), (resid X k).card = 2 → (0 : ℤ) ∈ resid X k →
      g ∈ resid X k → g ≠ 0 → ∀ x ∈ X, x % k = 0 ∨ x % k = g := by
    intro X g h2 h0 hg hg0' x hx
    have hsub : ({0, g} : Finset ℤ) ⊆ resid X k := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl; exact h0; exact hg
    have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hg0'.symm]; omega)
    have : x % k ∈ ({0, g} : Finset ℤ) := by rw [heq]; exact mem_resid.2 ⟨x, hx, rfl⟩
    simpa using this
  have hAcl := two A g0 hA2 hz0' hg0A hg00
  have hBcl := two B g1 hB2 hz0 hg1B hg10
  -- the final count over the classes `g0`, `g1`, `0`
  set A0 := A.filter (fun x => x % k = 0); set Ag := A.filter (fun x => x % k = g0)
  set B0 := B.filter (fun x => x % k = 0); set Bg := B.filter (fun x => x % k = g1)
  have sA : A0.card + Ag.card = A.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext x; simp only [A0, Ag, mem_union, mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro hx; rcases hAcl x hx with e | e; exact Or.inl ⟨hx, e⟩; exact Or.inr ⟨hx, e⟩
    · rw [disjoint_left]; intro x h1 h2
      exact hg00 ((mem_filter.1 h2).2.symm.trans (mem_filter.1 h1).2)
  have sB : B0.card + Bg.card = B.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext x; simp only [B0, Bg, mem_union, mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro hx; rcases hBcl x hx with e | e; exact Or.inl ⟨hx, e⟩; exact Or.inr ⟨hx, e⟩
    · rw [disjoint_left]; intro x h1 h2
      exact hg10 ((mem_filter.1 h2).2.symm.trans (mem_filter.1 h1).2)
  set F : ℤ → Finset ℤ := fun γ => (A + B).filter (fun c => c % k = γ)
  have n1 : (Ag.card : ℤ) + B0.card - 1 ≤ (F g0).card := by
    have := cd (A := Ag) (B := B0) ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩ ⟨0, mem_filter.2 ⟨h0B, by simp⟩⟩
    have hsub : Ag + B0 ⊆ F g0 := by
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      obtain ⟨hx, ex⟩ := mem_filter.1 hx; obtain ⟨hy, ey⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨add_mem_add hx hy, by rw [Int.add_emod, ex, ey, add_zero, Int.emod_emod_of_dvd _ (dvd_refl k)]⟩
    have := card_le_card hsub; push_cast at this; linarith
  have n2 : (A0.card : ℤ) + Bg.card - 1 ≤ (F g1).card := by
    have := cd (A := A0) (B := Bg) ⟨0, mem_filter.2 ⟨h0A, by simp⟩⟩ ⟨b, mem_filter.2 ⟨hb, rfl⟩⟩
    have hsub : A0 + Bg ⊆ F g1 := by
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      obtain ⟨hx, ex⟩ := mem_filter.1 hx; obtain ⟨hy, ey⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨add_mem_add hx hy, by rw [Int.add_emod, ex, ey, zero_add, Int.emod_emod_of_dvd _ (dvd_refl k)]⟩
    have := card_le_card hsub; push_cast at this; linarith
  -- class `0`
  set p0 : ℤ → Prop := fun x => x % k = 0
  have hp0 : ∀ x, p0 (x % q) ↔ p0 x := fun x => by simp only [p0, Int.emod_emod_of_dvd x hkd]
  have c0 := countP hq hA hB h0A hqA h0B hqB p0 hp0
  rw [if_pos (show p0 0 by simp [p0])] at c0
  have hcl0 : cls q k 0 ⊆ resid ((A + B).filter p0) q := by
    intro ρ hρ
    simp only [cls, mem_filter, mem_Ico] at hρ
    obtain ⟨c, hc', e⟩ := mem_resid.1 (hcov ρ hρ.1.1 hρ.1.2 (by
      rw [hρ.2]; exact mem_resid.2 ⟨0, mem_add.2 ⟨0, h0A, 0, h0B, by ring⟩, by simp⟩))
    exact mem_resid.2 ⟨c, mem_filter.2 ⟨hc', (hp0 c).1 (by rw [e]; exact hρ.2)⟩, e⟩
  have ccl0 := card_cls (c := 0) hk hkd hq le_rfl hk
  rw [hqk] at ccl0
  have hA0r : (A0.card : ℤ) - 1 ≤ ((resid A q ∪ resid B q).filter p0).card := by
    have : A0.erase q ⊆ (resid A q ∪ resid B q).filter p0 := by
      intro x hx
      obtain ⟨hxq, hx⟩ := mem_erase.1 hx
      obtain ⟨hx, ex⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_union_left _ ?_, ex⟩
      rw [resid_erase hq hA h0A]; exact mem_erase.2 ⟨hxq, hx⟩
    have h1 := card_le_card this
    have h2 : (A0.erase q).card + 1 = A0.card := card_erase_add_one (mem_filter.2 ⟨hqA, show q % k = 0 from
      Int.emod_eq_zero_of_dvd hkd⟩ : q ∈ A0)
    omega
  have n0 : h + (A0.card : ℤ) ≤ (F 0).card := by
    have := card_le_card hcl0
    push_cast at c0
    change _ ≤ (((A + B).filter p0).card : ℤ)
    have : ((cls q k 0).card : ℤ) ≤ (resid ((A + B).filter p0) q).card := by exact_mod_cast this
    linarith
  have hAg : (Ag.card : ℤ) ≤ h := by
    have : Ag ⊆ (resid A q).filter (fun x => x % k = g0) := by
      intro x hx
      obtain ⟨hx, ex⟩ := mem_filter.1 hx
      have hxq : x ≠ q := by
        rintro rfl; apply hg00; rw [← ex]; exact Int.emod_eq_zero_of_dvd hkd
      refine mem_filter.2 ⟨?_, ex⟩
      rw [resid_erase hq hA h0A]; exact mem_erase.2 ⟨hxq, hx⟩
    have h1 := card_le_card this
    have h2 := card_fib_le hk hkd hq hAbb (c := g0) (Int.emod_nonneg _ hk.ne')
      (Int.emod_lt_of_pos _ hk)
    rw [hqk] at h2
    have : ((Ag.card : ℕ) : ℤ) ≤ ((resid A q).filter (fun x => x % k = g0)).card := by
      exact_mod_cast h1
    linarith
  -- three disjoint classes inside `A + B`
  have hdis : ((F g0).card : ℤ) + (F g1).card + (F 0).card ≤ (A + B).card := by
    have hsub : F g0 ∪ F g1 ∪ F 0 ⊆ A + B :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have d1 : Disjoint (F g0) (F g1) := by
      rw [disjoint_left]; intro x h1 h2
      exact hg01 ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    have d2 : Disjoint (F g0 ∪ F g1) (F 0) := by
      rw [disjoint_left]; intro x h1 h2
      rcases mem_union.1 h1 with h1 | h1
      · exact hg00 ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
      · exact hg10 ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    have := card_le_card hsub
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at this
    exact_mod_cast this
  push_cast at sA sB hs
  omega

/-- **Theorem A (i) of Bardaji–Grynkiewicz**, no cited input. -/
theorem thmA : ThmAHyp := thmA_of_R rHyp

/-- **`Finite.IntDiamHyp`**, no cited input. -/
theorem intDiamFinal : IntDiamBody := intDiam thmA

/-- **`Finite.IntegerAP`**, no cited input. -/
theorem integerAPFinal : IntegerAPBody := integerAP thmA

/-- **`Finite.Int3k4Hyp`**, no cited input. -/
theorem int3k4Final : Int3k4Body := int3k4 thmA

end BridgePlan.Cited.BG

#print axioms BridgePlan.Cited.BG.rHyp
#print axioms BridgePlan.Cited.BG.thmA
#print axioms BridgePlan.Cited.BG.intDiamFinal
#print axioms BridgePlan.Cited.BG.integerAPFinal
#print axioms BridgePlan.Cited.BG.int3k4Final
