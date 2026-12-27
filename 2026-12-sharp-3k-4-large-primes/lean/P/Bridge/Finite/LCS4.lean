import P.Bridge.Finite.LCS3

/-!
# Critical splitting: conclusion (`critSplit_proof`)

In the quasi-periodic case the quotient pair `(V, U) = (B mod k, A mod k)` is critical
(`U + V` is all of `ℤ/k`, and counting fibres `|U| + |V| = k + 1`), `β + γ ≡ w` is uniquely represented,
and `(V ∖ β) + (U ∖ γ) ⊆ V`: the quotient lemma gives a height, excluded by rigidity (or a coset
height when `|V| = 1`). With the elementary case (`CS.not_elem`), Kemperman's theorem gives
`CritSplitHyp`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace CQ

variable {l m a b p q w k x0 y0 : ℤ} {A B P1 P2 : Finset ℤ}
  (h : CQ l m a b p q w A B P1 P2 k x0 y0)
include h

theorem hh_facts : l = (l / k) * k ∧ 2 ≤ l / k := by
  have hk := h.kpos
  have hlk : l = (l / k) * k := (Int.ediv_mul_cancel h.hkd).symm
  refine ⟨hlk, ?_⟩
  by_contra hc'; push Not at hc'
  have : (l / k) * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by omega) hk.le
  have := h.hkl; omega

/-- Every class modulo `k` is in `U + V`. -/
theorem sum_all : ((resid (resid B k + resid A k) k).card : ℤ) = k := by
  have hl := h.lpos; have hk := h.kpos
  obtain ⟨hlk, hh2⟩ := h.hh_facts
  have hsub : resid (resid B k + resid A k) k ⊆ Ico 0 k := fun z hz => mem_Ico.2 (resid_bd hk hz)
  have hsup : Ico 0 k ⊆ resid (resid B k + resid A k) k := by
    intro c hc
    obtain ⟨hc0, hc1⟩ := mem_Ico.1 hc
    have hkl2 : 2 * k ≤ l := by nlinarith
    set r := if c = w then c + k else c
    have hr0 : 0 ≤ r := by simp only [r]; split_ifs <;> omega
    have hr1 : r < l := by simp only [r]; split_ifs <;> omega
    have hrw : r ≠ w := by simp only [r]; split_ifs with hcw <;> omega
    have hrc : r % k = c := by
      simp only [r]; split_ifs
      · rw [Int.add_emod_right, Int.emod_eq_of_lt hc0 hc1]
      · exact Int.emod_eq_of_lt hc0 hc1
    obtain ⟨t, ht, et⟩ := mem_resid.1 (h.cs.n3.Dall hr0 hr1 hrw)
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    refine mem_resid.2 ⟨y % k + x % k, add_mem_add (mem_resid.2 ⟨y, hy, rfl⟩)
      (mem_resid.2 ⟨x, hx, rfl⟩), ?_⟩
    rw [← Int.add_emod, add_comm, ← hrc, ← et, h.modk]
  have := eq_of_subset_of_card_le hsub (card_le_card hsup)
  rw [this, Int.card_Ico]; omega

/-- Fibre count of a set of residues all of whose classes but one are full. -/
theorem count_fibres {X S : Finset ℤ} {c0 : ℤ} (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < l)
    (hXS : ∀ x ∈ X, x % k ∈ S) (hc0 : c0 ∈ S) (hSb : ∀ c ∈ S, 0 ≤ c ∧ c < k)
    (hfull : ∀ c ∈ S, c ≠ c0 → ∀ r, 0 ≤ r → r < l → r % k = c → r ∈ X) :
    (X.card : ℤ) = (S.card - 1) * (l / k) + (X.filter (fun x => x % k = c0)).card := by
  obtain ⟨hlk, hh2⟩ := h.hh_facts
  have hk := h.kpos
  have hsum : X.card = ∑ c ∈ S, (X.filter (fun x => x % k = c)).card :=
    card_eq_sum_card_fiberwise hXS
  rw [← sum_erase_add _ _ hc0] at hsum
  have hrest : ∀ c ∈ S.erase c0, ((X.filter (fun x => x % k = c)).card : ℤ) = l / k := by
    intro c hc
    obtain ⟨hcne, hcS⟩ := mem_erase.1 hc
    rw [← card_class (l := l) hk (show 0 < l / k by omega) (by rw [mul_comm]; exact hlk)
      (hSb c hcS).1 (hSb c hcS).2]
    congr 2; ext r; simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨hr, hrc⟩; exact ⟨hXb r hr, hrc⟩
    · rintro ⟨⟨h0, h1⟩, hrc⟩; exact ⟨hfull c hcS hcne r h0 h1 hrc, hrc⟩
  have : (∑ c ∈ S.erase c0, ((X.filter (fun x => x % k = c)).card : ℤ)) = (S.card - 1) * (l / k) := by
    rw [sum_congr rfl hrest, sum_const, nsmul_eq_mul, card_erase_of_mem hc0]
    have : 1 ≤ S.card := card_pos.2 ⟨c0, hc0⟩
    push_cast [Nat.cast_sub this]; ring
  rw [← this]
  exact_mod_cast hsum

/-- The two exceptional fibres are complementary. -/
theorem fibres_comp : (((resid A l).filter (fun x => x % k = (x0 + y0) % k)).card : ℤ) +
    ((resid B l).filter (fun y => y % k = (w - (x0 + y0)) % k)).card = l / k := by
  have hl := h.lpos; have hk := h.kpos
  obtain ⟨hlk, hh2⟩ := h.hh_facts
  have hwf := h.cs.n3.wf
  set β := (w - (x0 + y0)) % k
  set γ := (x0 + y0) % k
  set Rb := (Ico 0 l).filter (fun r => r % k = β)
  have hRb : (Rb.card : ℤ) = l / k := card_class (l := l) hk (show 0 < l / k by omega)
    (by rw [mul_comm]; exact hlk) (Int.emod_nonneg _ hk.ne') (Int.emod_lt_of_pos _ hk)
  have hsp := card_filter_add_card_filter_not (s := Rb) (p := fun r => (w - r) % l ∈ resid A l)
  have e1 : Rb.filter (fun r => ¬ (w - r) % l ∈ resid A l) =
      (resid B l).filter (fun y => y % k = β) := by
    ext r; simp only [mem_filter, mem_Ico, Rb]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, hrc⟩, hrA⟩; exact ⟨(hwf.2.2 r h0 h1).2 hrA, hrc⟩
    · rintro ⟨hrB, hrc⟩
      have hrb := resid_bd hl hrB
      exact ⟨⟨hrb, hrc⟩, (hwf.2.2 r hrb.1 hrb.2).1 hrB⟩
  have hcl : ∀ r, r % k = β → (w - r) % l % k = γ := by
    intro r hr
    rw [h.modk]
    have : w - r ≡ w - (w - (x0 + y0)) [ZMOD k] := Int.ModEq.sub_left w hr
    rw [show w - (w - (x0 + y0)) = x0 + y0 by ring] at this; exact this
  have e2 : (Rb.filter (fun r => (w - r) % l ∈ resid A l)).image (fun r => (w - r) % l) =
      (resid A l).filter (fun x => x % k = γ) := by
    ext x; simp only [mem_image, mem_filter, mem_Ico, Rb]
    constructor
    · rintro ⟨r, ⟨⟨-, hrc⟩, hrA⟩, rfl⟩; exact ⟨hrA, hcl r hrc⟩
    · rintro ⟨hxA, hxc⟩
      have hxb := resid_bd hl hxA
      refine ⟨(w - x) % l, ⟨⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hl⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [h.modk]
        have : w - x ≡ w - (x0 + y0) [ZMOD k] := Int.ModEq.sub_left w (by
          show x % k = (x0 + y0) % k; exact hxc)
        exact this
      · rw [sub_sub_emod' w x l, Int.emod_eq_of_lt hxb.1 hxb.2]; exact hxA
      · rw [sub_sub_emod' w x l, Int.emod_eq_of_lt hxb.1 hxb.2]
  have hinj : Set.InjOn (fun r => (w - r) % l) (Rb.filter (fun r => (w - r) % l ∈ resid A l) : Set ℤ) := by
    intro r hr r' hr' e
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_Ico, Rb] at hr hr'
    have e' := congrArg (fun z => (w - z) % l) e
    simp only [sub_sub_emod'] at e'
    rwa [Int.emod_eq_of_lt hr.1.1.1 hr.1.1.2, Int.emod_eq_of_lt hr'.1.1.1 hr'.1.1.2] at e'
  rw [← e1, ← e2, card_image_of_injOn hinj, ← hRb]
  exact_mod_cast hsp

/-- `|U| + |V| = k + 1`. -/
theorem crit : ((resid (resid B k + resid A k) k).card : ℤ) + 1 =
    (resid B k).card + (resid A k).card := by
  have hl := h.lpos; have hk := h.kpos
  obtain ⟨hlk, hh2⟩ := h.hh_facts
  obtain ⟨-, hA, hB, hlab, -, -⟩ := h.cs.sizes
  have cA := h.count_fibres (X := resid A l) (S := resid A k) (c0 := (x0 + y0) % k)
    (fun x hx => resid_bd hl hx) (fun x hx => h.memA_resid hx) h.gamma_mem
    (fun c hc => resid_bd hk hc) (fun c hc hne => h.A_full hc hne)
  have cB := h.count_fibres (X := resid B l) (S := resid B k) (c0 := (w - (x0 + y0)) % k)
    (fun x hx => resid_bd hl hx) (fun x hx => h.memB_resid hx) h.beta_mem
    (fun c hc => resid_bd hk hc) (fun c hc hne => h.B_full hc hne)
  have hc := h.fibres_comp
  have hsa := h.sum_all
  have key : ((resid A k).card + (resid B k).card - 1 : ℤ) * (l / k) = k * (l / k) := by
    have : (l : ℤ) = k * (l / k) := by rw [mul_comm]; exact hlk
    nlinarith
  have := mul_right_cancel₀ (show l / k ≠ 0 by omega) key
  omega

/-- **The quasi-periodic case is impossible.** -/
theorem false (hQL : QuotLemmaHyp) : False := by
  have hl := h.lpos; have hk := h.kpos
  have h0A : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h.cs.n3.nb.lq.ld.h0A, by simp⟩
  have h0B : (0 : ℤ) ∈ resid B k := mem_resid.2 ⟨0, h.cs.n3.nb.lq.ld.h0B, by simp⟩
  by_cases hV : 2 ≤ (resid B k).card
  · have hR := hQL k (resid B k) (resid A k) hk (fun x hx => resid_bd hk hx)
      (fun x hx => resid_bd hk hx) hV (card_pos.2 ⟨0, h0A⟩) h0A h.crit
      (Or.inr (Or.inr ⟨_, h.beta_mem, _, h.gamma_mem, h.uniq,
        fun y hy hyb x hx hxg => h.full_sum_V hy hyb hx hxg⟩))
    exact h.cs.n3.noRes hk h.hkd (resHeight_swapC hR)
  · have hB0 : ∀ y ∈ resid B l, y % k = 0 := by
      intro y hy
      have := h.memB_resid hy
      exact card_le_one.1 (by omega) _ this _ h0B
    by_cases hA0 : ∀ x ∈ resid A l, x % k = 0
    · exact h.cs.n3.gen_cls h.hk2 h.hkd hA0 hB0
    · push Not at hA0
      obtain ⟨x, hx, hx0⟩ := hA0
      have h0A' : (0 : ℤ) ∈ resid A l := mem_resid.2 ⟨0, h.cs.n3.nb.lq.ld.h0A, by simp⟩
      exact h.cs.n3.noRes' (coset_res' h.hkd hB0 ⟨x, hx, 0, h0A', by simpa using hx0⟩)

end CQ

/-- **`CritSplitHyp`** from Kemperman's structure theorem and the quotient lemma. -/
theorem critSplit_proof (hKem : KempermanHyp) (hQL : QuotLemmaHyp) : CritSplitHyp := by
  intro l m a b p q w A B hN3 P1 P2 h1 h2 h01 h02 c1 c2 hsum hcard
  have hcs : CS l m a b p q w A B P1 P2 := ⟨hN3, h1, h2, h01, h02, c1, c2, hsum, hcard⟩
  have hl := hN3.lpos
  have hb : ∀ x ∈ resid A l, 0 ≤ x ∧ x < l := fun x hx => resid_bd (by omega) hx
  rcases hKem l P1 P2 (by omega) (fun x hx => hb x (h1 hx)) (fun x hx => hb x (h2 hx))
      ⟨0, h01⟩ ⟨0, h02⟩ (by rw [hsum]; omega) (Or.inl (by rw [hsum]; exact hcs.aper)) with
    hE | ⟨k, hk2, hkl, hkd, x0, hx0, y0, hy0, hP1, hP2, -, huniq⟩
  · exact hcs.not_elem hE
  · exact (CQ.mk hcs hk2 hkl hkd hx0 hy0 hP1 hP2 huniq).false hQL

end BridgePlan.Finite
