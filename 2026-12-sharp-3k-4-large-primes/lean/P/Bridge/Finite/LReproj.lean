import P.Bridge.Finite.LF2
import P.Bridge.Finite.LQuot
import P.Bridge.Finite.E3Half
import P.Bridge.Finite.W4bNoHeight

/-!
# Lemma L: the reprojection (w4b l.958–985)

In the configuration `l = m − 1`, `m − 2 ∈ A`, `m − 1 ∉ B`, `1 ∈ B`, reduce `A` and `B' = B − 1`
modulo `l`. Every class of `Λ' = P' ∪ Q'` has two representatives in `T' = A + B'`, the classes `0`
and `−1` three. If `|Λ'| ≥ a`, Prop Q gives a height on a reduction, excluded by rigidity; if
`|Λ'| = a − 1`, then `b = a`, `P' = Q'`, Kneser's theorem gives `|D'| ≥ l − 2`, and `ρ₁(A) ≤ 3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace LD

variable {l m a b p : ℤ} {A B : Finset ℤ} (h : LD l m a b p A B)
include h

theorem reproj (hK : KneserRes) (hQ : PropQHyp) (hrp : Reproj l m A B) : FewRuns A B m := by
  obtain ⟨hl, hm2A, hm1B, h1B⟩ := hrp
  have hmg := h.m_ge; have hab := h.hab; have hm := h.hm
  have hlpos : 0 < l := by omega
  set B' := B.image (· - 1) with hB'
  have hB'mem : ∀ y, y ∈ B' ↔ y + 1 ∈ B := by
    intro y; simp only [hB', mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨y + 1, hy, by ring⟩
  have hB'bd : ∀ y ∈ B', -1 ≤ y ∧ y ≤ l := by
    intro y hy; have := h.hB _ ((hB'mem y).1 hy); omega
  have h0B' : (0 : ℤ) ∈ B' := (hB'mem 0).2 (by simpa using h1B)
  have hlB' : l ∈ B' := (hB'mem l).2 (by rw [hl, show m - 1 + 1 = m by ring]; exact h.hmB)
  have hm1B' : (-1 : ℤ) ∈ B' := (hB'mem (-1)).2 (by simpa using h.h0B)
  have hl1B' : l - 1 ∉ B' := by rw [hB'mem, hl, show m - 1 - 1 + 1 = m - 1 by ring]; exact hm1B
  have hl1A : l - 1 ∈ A := by rw [hl, show m - 1 - 1 = m - 2 by ring]; exact hm2A
  have hcB' : B'.card = B.card := card_image_of_injective _ (fun x y e => by simpa using e)
  have hTeq : A + B' = (A + B).image (· - 1) := by
    ext t; simp only [mem_add, mem_image, hB'mem]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x + (y + 1), ⟨x, hx, y + 1, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨x, hx, y - 1, by rwa [show y - 1 + 1 = y by ring], by ring⟩
  have hcT : ((A + B').card : ℤ) = 2 * a + b - 1 := by
    rw [hTeq, card_image_of_injective _ (fun x y e => by simpa using e), h.hT, hm]; ring
  set P' := resid A l
  set Q' := resid B' l
  have hP'c : (P'.card : ℤ) = a - 1 := by
    rw [card_resid_erase A l hlpos h.h0A h.hlA (by
      intro x hx y hy e
      simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
      have := h.hA x hx.1; have := h.hA y hy.1
      simp only at e
      rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e),
      h.hcA]
  have hQ'c : (Q'.card : ℤ) = b - 1 := by
    rw [card_resid_erase B' l hlpos h0B' hlB' (by
      intro x hx y hy e
      simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
      have hx' := hB'bd x hx.1; have hy' := hB'bd y hy.1
      simp only at e
      have hd : l ∣ x - y := Int.ModEq.dvd e.symm
      obtain ⟨k, hk⟩ := hd
      have : k = 0 ∨ k = 1 ∨ k = -1 := by
        have : -1 ≤ k := by by_contra hc; push Not at hc; nlinarith
        have : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith
        omega
      rcases this with rfl | rfl | rfl
      · linarith
      · exfalso
        have : x = l - 1 := by have := hx.2; omega
        exact hl1B' (this ▸ hx.1)
      · exfalso
        have : y = l - 1 := by have := hy.2; omega
        exact hl1B' (this ▸ hy.1)), hcB', h.hcB]
  -- residue facts
  have hres_self : ∀ x, 0 ≤ x → x < l → x % l = x := fun x h0 h1 => Int.emod_eq_of_lt h0 h1
  -- every class of `Λ'` has two representatives
  have hfib2 : ∀ s ∈ P' ∪ Q', 2 ≤ (fib (A + B') l s).card := by
    intro s hs
    have key : ∀ u, u % l = s → u ∈ A + B' → u + l ∈ A + B' → 2 ≤ (fib (A + B') l s).card := by
      intro u hu h1 h2
      have hsub : ({u, u + l} : Finset ℤ) ⊆ fib (A + B') l s := by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact mem_filter.2 ⟨h1, hu⟩
        · rw [mem_singleton.1 hv]
          exact mem_filter.2 ⟨h2, by rw [Int.add_emod_right]; exact hu⟩
      have := card_le_card hsub
      rwa [card_pair (by omega)] at this
    rcases mem_union.1 hs with hs | hs
    · obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
      have hxb := h.hA x hx
      by_cases hxl : x = l
      · apply key 0 (by rw [hxl, Int.emod_self, Int.zero_emod])
        · simpa using add_mem_add h.h0A h0B'
        · simpa using add_mem_add h.h0A hlB'
      · exact key x rfl (by simpa using add_mem_add hx h0B') (add_mem_add hx hlB')
    · obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
      have hyb := hB'bd y hy
      by_cases hyl : y = l
      · apply key 0 (by rw [hyl, Int.emod_self, Int.zero_emod])
        · simpa using add_mem_add h.h0A h0B'
        · simpa using add_mem_add h.h0A hlB'
      · exact key y rfl (by simpa using add_mem_add h.h0A hy)
          (by rw [show y + l = l + y by ring]; exact add_mem_add h.hlA hy)
  have hfib3 : ∀ s ∈ ({0, l - 1} : Finset ℤ), 3 ≤ (fib (A + B') l s).card := by
    intro s hs
    rcases mem_insert.1 hs with rfl | hs
    · have hsub : ({0, l, 2 * l} : Finset ℤ) ⊆ fib (A + B') l 0 := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact mem_filter.2 ⟨by simpa using add_mem_add h.h0A h0B', Int.zero_emod _⟩
        · exact mem_filter.2 ⟨by simpa using add_mem_add h.hlA h0B', Int.emod_self⟩
        · exact mem_filter.2 ⟨by rw [two_mul]; exact add_mem_add h.hlA hlB', by simp⟩
      have := card_le_card hsub
      rwa [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
    · rw [mem_singleton.1 hs]
      have hsub : ({-1, l - 1, 2 * l - 1} : Finset ℤ) ⊆ fib (A + B') l (l - 1) := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact mem_filter.2 ⟨by simpa using add_mem_add h.h0A hm1B',
            emod_eq_of_dvd (by omega) (by omega) ⟨-1, by ring⟩⟩
        · exact mem_filter.2 ⟨by simpa [sub_eq_add_neg] using add_mem_add h.hlA hm1B',
            hres_self _ (by omega) (by omega)⟩
        · exact mem_filter.2 ⟨by rw [show 2 * l - 1 = (l - 1) + l by ring]; exact add_mem_add hl1A hlB',
            emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩⟩
      have := card_le_card hsub
      rwa [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
  have hΛD : P' ∪ Q' ⊆ resid (A + B') l := by
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
      exact mem_resid.2 ⟨x + 0, add_mem_add hx h0B', by simp⟩
    · obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
      exact mem_resid.2 ⟨0 + y, add_mem_add h.h0A hy, by simp⟩
  have h0P : (0 : ℤ) ∈ P' := mem_resid.2 ⟨0, h.h0A, by simp⟩
  have hl1P : l - 1 ∈ P' := mem_resid.2 ⟨l - 1, hl1A, hres_self _ (by omega) (by omega)⟩
  have hS3 : ({0, l - 1} : Finset ℤ) ⊆ P' ∪ Q' := by
    intro s hs
    rcases mem_insert.1 hs with rfl | hs
    · exact mem_union_left _ h0P
    · rw [mem_singleton.1 hs]; exact mem_union_left _ hl1P
  have hcount := card_ge_fibers (A + B') l (P' ∪ Q') {0, l - 1} hΛD hfib2 hS3 hfib3
  rw [card_pair (by omega), hcT] at hcount
  have hβ := card_double_le (A + B') l (P' ∪ Q')
  have hβ0 : 0 ≤ betaR (A + B') l (P' ∪ Q') := le_trans (by positivity) hβ
  have hΛP : (P'.card : ℤ) ≤ (P' ∪ Q').card := by exact_mod_cast card_le_card subset_union_left
  by_cases hΛ : ((P' ∪ Q').card : ℤ) = a - 1
  · -- `|Λ'| = a − 1`
    have hPQ : P' ∪ Q' = P' :=
      (eq_of_subset_of_card_le subset_union_left (by omega)).symm
    have hQP : Q' ⊆ P' := fun s hs => hPQ ▸ mem_union_right _ hs
    have hba : b = a := by
      have h1 : Q'.card ≤ P'.card := card_le_card hQP
      have h2 : (Q'.card : ℤ) ≤ P'.card := by exact_mod_cast h1
      omega
    have hQeq : Q' = P' := eq_of_subset_of_card_le hQP (by omega)
    have hl2a : l = 2 * a - 1 := by omega
    have hDl : ((resid (A + B') l).card : ℤ) ≤ l - 1 := by omega
    have hDeq : resid (P' + P') l = resid (A + B') l := by
      have := resid_add A B' l
      change resid (P' + Q') l = _ at this
      rw [hQeq] at this; exact this
    obtain ⟨hk, hk0, hkl, -, hkcl0, hkK0⟩ := hK l P' P' hlpos ⟨0, h0P⟩ ⟨0, h0P⟩
      (fun x hx => resid_bd hlpos hx) (fun x hx => resid_bd hlpos hx)
    have hkcl : ∀ z ∈ resid (A + B') l, (z + l / hk) % l ∈ resid (A + B') l := by
      rw [← hDeq]; exact hkcl0
    have hkK : (P'.card : ℤ) + P'.card ≤ (resid (A + B') l).card + hk := by
      rw [← hDeq]; exact hkK0
    by_cases hk1 : hk = 1
    · -- Kneser: `|D'| ≥ l − 2`, at most one doubled class outside `Λ'`
      rw [hk1] at hkK
      have hβ1 : betaR (A + B') l (P' ∪ Q') ≤ 1 := by omega
      set Mid := A.filter (fun i => 1 ≤ i ∧ i ≤ l - 2 ∧ i - 1 ∉ A)
      have hMid : (Mid.card : ℤ) ≤ 1 := by
        have : Mid.card ≤ (((resid (A + B') l) \ (P' ∪ Q')).filter
            (fun s => 2 ≤ (fib (A + B') l s).card)).card := by
          apply card_le_card_of_injOn (fun i => i - 1)
          · intro i hi
            dsimp only
            obtain ⟨hiA, hi1, hi2, hi3⟩ := mem_filter.1 hi
            have hiB' : i ∈ B' := by
              have hiP : i ∈ Q' := by
                rw [hQeq]; exact mem_resid.2 ⟨i, hiA, hres_self _ (by omega) (by omega)⟩
              obtain ⟨y, hy, hyi⟩ := mem_resid.1 hiP
              have hyb := hB'bd y hy
              have : y = i := by
                by_cases hy1 : y = -1
                · rw [hy1, emod_eq_of_dvd (r := l - 1) (by omega) (by omega) ⟨-1, by ring⟩] at hyi
                  omega
                · by_cases hy2 : y = l
                  · rw [hy2, Int.emod_self] at hyi; omega
                  · rwa [hres_self _ (by omega) (by omega)] at hyi
              rwa [← this]
            have e1 : i - 1 ∈ A + B' := by
              rw [sub_eq_add_neg]; exact add_mem_add hiA hm1B'
            have e2 : i - 1 + l ∈ A + B' := by
              rw [show i - 1 + l = (l - 1) + i by ring]; exact add_mem_add hl1A hiB'
            refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_resid.2 ⟨i - 1, e1, hres_self _ (by omega) (by omega)⟩,
              ?_⟩, ?_⟩
            · rw [hPQ]
              intro hP
              obtain ⟨x, hx, hxi⟩ := mem_resid.1 hP
              have hxb := h.hA x hx
              by_cases hxl : x = l
              · rw [hxl, Int.emod_self] at hxi
                exact hi3 (by rw [← hxi]; exact h.h0A)
              · rw [hres_self _ (by omega) (by omega)] at hxi
                exact hi3 (hxi ▸ hx)
            · have hsub : ({i - 1, i - 1 + l} : Finset ℤ) ⊆ fib (A + B') l (i - 1) := by
                intro v hv
                rcases mem_insert.1 hv with rfl | hv
                · exact mem_filter.2 ⟨e1, hres_self _ (by omega) (by omega)⟩
                · rw [mem_singleton.1 hv]
                  exact mem_filter.2 ⟨e2, by rw [Int.add_emod_right]; exact hres_self _ (by omega) (by omega)⟩
              have := card_le_card hsub
              rwa [card_pair (by omega)] at this
          · intro x _ y _ e; simpa using e
        omega
      refine ⟨1, le_rfl, by omega, Or.inl ?_⟩
      have := zruns_le_card_starts A ({0, l - 1} ∪ Mid) 1 (fun w hw hw1 => by
        have hwb := h.hA w hw
        rw [mem_union, mem_insert, mem_singleton]
        by_cases hw0 : w = 0
        · left; left; exact hw0
        · by_cases hwl : w = l - 1
          · left; right; exact hwl
          · by_cases hwl' : w = l
            · exfalso; exact hw1 (by rw [hwl']; exact hl1A)
            · right; exact mem_filter.2 ⟨hw, by omega, by omega, hw1⟩)
      have h2 := card_union_le ({0, l - 1} : Finset ℤ) Mid
      have h3 : (({0, l - 1} : Finset ℤ)).card ≤ 2 := card_le_two
      omega
    · -- a nontrivial period: the sumset would be everything
      exfalso
      obtain ⟨N, hN⟩ := hkl
      have hNpos : 0 < N := by
        rcases lt_trichotomy N 0 with hn | hn | hn
        · nlinarith
        · rw [hn] at hN; omega
        · exact hn
      have hk3 : 3 ≤ hk := by
        have : hk ≠ 2 := by intro e; rw [e] at hN; omega
        omega
      have hlN : l / hk = N := by rw [hN]; exact Int.mul_ediv_cancel_left _ (by omega)
      have hbound := card_le_hk_mul P' N hk l hNpos hk0 (by rw [hN]; ring)
        (fun x hx => resid_bd hlpos hx)
      have hNodd : N % 2 = 1 := by
        rcases Int.even_or_odd N with ⟨j, hj⟩ | ⟨j, hj⟩
        · exfalso
          have : l = 2 * (j * hk) := by rw [hN, hj]; ring
          omega
        · omega
      have hlarge : N < 2 * ((resid P' N).card : ℤ) := by
        by_contra hc; push Not at hc
        have hc' : 2 * ((resid P' N).card : ℤ) ≤ N - 1 := by omega
        have : 2 * (P'.card : ℤ) ≤ hk * (N - 1) := by nlinarith
        nlinarith
      have hfull := full_of_large P' N l hNpos hlpos ⟨hk, by rw [hN]; ring⟩
        (fun x hx => resid_bd hlpos hx) hlarge (by
          intro z hz; rw [hDeq] at hz ⊢; have := hkcl z hz; rwa [hlN] at this)
      have hsub : Ico 0 l ⊆ resid (P' + P') l := fun t ht =>
        hfull t (mem_Ico.1 ht).1 (mem_Ico.1 ht).2
      have := card_le_card hsub
      rw [Int.card_Ico, hDeq] at this
      omega
  · -- `|Λ'| ≥ a`: Prop Q
    exfalso
    have hgcd : (insert l (P' ∪ Q')).gcd id = 1 := by
      set g := (insert l (P' ∪ Q')).gcd id
      have h1 : g ∣ l := Finset.gcd_dvd (mem_insert_self _ _)
      have h2 : g ∣ l - 1 := Finset.gcd_dvd (mem_insert_of_mem (mem_union_left _ hl1P))
      have h3 : g ∣ 1 := by have := dvd_sub h1 h2; simpa using this
      have hg0 : 0 ≤ g := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
      exact Int.eq_one_of_dvd_one hg0 h3
    have e1 : ((resid A l).card : ℤ) = a - 1 := hP'c
    have e2 : ((resid B' l).card : ℤ) = b - 1 := hQ'c
    have e3 : (a : ℤ) ≤ (resid A l ∪ resid B' l).card := by
      have h1 : ((P' ∪ Q').card : ℤ) ≠ a - 1 := hΛ
      have h2 : (P'.card : ℤ) ≤ (P' ∪ Q').card := hΛP
      show (a : ℤ) ≤ (P' ∪ Q').card
      omega
    have e4 : ((resid (A + B') l).card : ℤ) + ((resid A l ∪ resid B' l).card : ℤ) + 2 +
        betaR (A + B') l (resid A l ∪ resid B' l) ≤ 2 * a + b - 1 := hcount
    have e5 : 0 ≤ betaR (A + B') l (resid A l ∪ resid B' l) := hβ0
    have := h.ha
    obtain ⟨k, hkl, hH⟩ := hQ l A B' (a - 1) (by omega) h0P (mem_resid.2 ⟨0, h0B', by simp⟩)
      (by omega) (by omega) hgcd (by omega) (by omega) (by omega) (by omega) (by omega)
    exact lemmaNoHeight l A B k hlpos h.h0A h.hlA hkl h.hR (hasHeightMod_shift hH)

end LD

end BridgePlan.Finite
