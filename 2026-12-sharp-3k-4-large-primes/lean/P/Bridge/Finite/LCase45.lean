import P.Bridge.Finite.LF2

/-!
# Lemma L, Cases 4 and 5: `1 ∈ B` outer, `m − 1 ∉ B` (w4b l.1036–1052)

Case 5 (`U_Q = {0}`, `z < q`) and Case 4 (`U_Q ≠ {0}`) end either with `ρ₁(A) ≤ 2`, with a
contradiction (`l ∈ A`, or two of `2m − 3, 2m − 2, 2m − 1` missing from `T`), or in the reprojection
configuration `l = m − 1`, `m − 2 ∈ A`, `m − 1 ∉ B`, `1 ∈ B` (excluded separately).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace LQ

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : LQ l m a b p q A B)
include h

/-- **Case 5.** -/
theorem case5 (h1B : 1 ∈ B) (hm1B : m - 1 ∉ B)
    (hUQ : ∀ t, 1 ≤ t → t < m - q → m - t ∉ B)
    {z : ℤ} (hzu : ∀ x, inF q m A x → x ∉ B → x = z) (hzq : z < q)
    (hRP : ¬ Reproj l m A B) : False := by
  have hq1 := h.hq1; have hq2 := h.hq2; have hmg := h.ld.m_ge; have := h.ld.hl1; have := h.ld.hl2
  have h1F : inF q m A 1 := h.inF_of_B h1B (by omega)
  have hq2' : 2 ≤ q := by
    by_contra hc
    have : q = 1 := by omega
    rw [← this] at h1F; exact h.q_notF h1F
  have hup : ∀ t, 1 ≤ t → t < m - q → q + t ∈ A := by
    intro t h1 h2
    rw [← not_not (a := q + t ∈ A), ← h.F5_up h1 h2]
    intro hF
    by_cases hB : m - t ∈ B
    · exact hUQ t h1 h2 hB
    · have := hzu _ hF hB; omega
  have hq1A : q - 1 ∉ A := by
    rw [← h.F5_low (by omega) (by omega), show q - (q - 1) = 1 by ring]; exact h1F
  have hqA := h.q_notA
  have hlA := h.ld.hlA
  by_cases hM1 : q = m - 1
  · rcases (show l = m - 1 ∨ l = m - 2 by omega) with e | e
    · rw [e, ← hM1] at hlA; exact hqA hlA
    · rw [e, show m - 2 = q - 1 by omega] at hlA; exact hq1A hlA
  have hm1A : m - 1 ∈ A := by have := hup (m - 1 - q) (by omega) (by omega); rwa [show q + (m - 1 - q) = m - 1 by ring] at this
  by_cases hM2 : q = m - 2
  · have hqB : q ∉ B := fun hb => h.q_notF (h.inF_of_B hb (by omega))
    apply h.win 2 3 (by omega) (by omega) (by omega)
    · intro hs
      rcases h.top2 hs with e | e
      · rw [← hM2] at e; exact hqA e
      · exact hm1B e.2
    · intro hs
      rcases h.top3 hs with e | e | e
      · rw [show m - 3 = q - 1 by omega] at e; exact hq1A e
      · exact hm1B e.2
      · rw [← hM2] at e; exact hqB e.2
  · have hm2A : m - 2 ∈ A := by
      have := hup (m - 2 - q) (by omega) (by omega); rwa [show q + (m - 2 - q) = m - 2 by ring] at this
    exact hRP ⟨h.l_eq_of (s := 0) hm1A, hm2A, hm1B, h1B⟩

/-- **Case 4.** -/
theorem case4 (h1B : 1 ∈ B) (ho1 : outer q m A B 1) (hm1B : m - 1 ∉ B)
    (hUQ : ∃ t, 1 ≤ t ∧ t < m - q ∧ m - t ∈ B)
    {z : ℤ} (hzF : inF q m A z) (hzu : ∀ x, inF q m A x → x ∉ B → x = z)
    (hRP : ¬ Reproj l m A B) : FewRuns A B m := by
  have hq1 := h.hq1; have hq2 := h.hq2; have hmg := h.ld.m_ge; have := h.ld.hl1; have := h.ld.hl2
  have h1F : inF q m A 1 := h.inF_of_B h1B (by omega)
  have hq2' : 2 ≤ q := by
    by_contra hc
    have : q = 1 := by omega
    rw [← this] at h1F; exact h.q_notF h1F
  have hFB : ∀ x, inF q m A x → x ≠ z → x ∈ B := fun x hx hxz => by
    by_contra hb; exact hxz (hzu x hx hb)
  have hF4 : ∀ t, 2 ≤ t → t < m - q → m - t ∈ B → inF q m A (m - (t - 1)) := by
    intro t h2 hM hB
    have := h.F4a h1F (by omega) ho1 hB (by omega) hM
    rwa [show 1 - t = -(t - 1) by ring, emod_neg_add (by omega) (by omega)] at this
  set S := (Ico 1 (m - q)).filter (fun t => m - t ∈ B) with hS
  have hne : S.Nonempty := by
    obtain ⟨t, h1, h2, h3⟩ := hUQ
    exact ⟨t, mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, h3⟩⟩
  set u0 := S.min' hne
  have hu0S : u0 ∈ S := S.min'_mem hne
  have hu0min : ∀ t ∈ S, u0 ≤ t := fun t ht => S.min'_le t ht
  obtain ⟨hu0I, hu0B⟩ := mem_filter.1 hu0S
  obtain ⟨hu01, hu0M⟩ := mem_Ico.1 hu0I
  have hu02 : 2 ≤ u0 := by
    by_contra hc
    have : u0 = 1 := by omega
    rw [this] at hu0B; exact hm1B hu0B
  have hEF : inF q m A (m - (u0 - 1)) := hF4 u0 hu02 hu0M hu0B
  have hEz : m - (u0 - 1) = z := by
    apply hzu _ hEF
    intro hb
    have := hu0min (u0 - 1) (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hb⟩)
    omega
  set E := u0 - 1 with hE
  set Sup := (Ico 1 (m - q)).filter (fun t => inF q m A (m - t)) with hSup
  have hESup : E ∈ Sup := mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hEF⟩
  set K := Sup.max' ⟨E, hESup⟩
  have hKSup : K ∈ Sup := Sup.max'_mem _
  have hKmax : ∀ t ∈ Sup, t ≤ K := fun t ht => Sup.le_max' t ht
  obtain ⟨hKI, hKF⟩ := mem_filter.1 hKSup
  obtain ⟨hK1, hKM⟩ := mem_Ico.1 hKI
  have hu0K : u0 ≤ K := hKmax u0 (mem_filter.2 ⟨hu0I, h.inF_of_B hu0B (by omega)⟩)
  have hUchar : ∀ t, 1 ≤ t → t < m - q → (inF q m A (m - t) ↔ E ≤ t ∧ t ≤ K) := by
    intro t h1 h2
    constructor
    · intro ht
      refine ⟨?_, hKmax t (mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, ht⟩)⟩
      by_contra hc
      have hB := hFB _ ht (by omega)
      have := hu0min t (mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, hB⟩)
      omega
    · rintro ⟨hEt, htK⟩
      exact pred_down (fun t => inF q m A (m - t)) K E hKF (fun w hw hEw hwK => by
        have hB := hFB _ hw (by omega)
        have := hF4 w (by omega) (by omega) hB
        rwa [show m - (w - 1) = m - (w - 1) by ring] at this) t hEt htK
  have hAup : ∀ t, 1 ≤ t → t < m - q → (q + t ∈ A ↔ ¬ (E ≤ t ∧ t ≤ K)) := by
    intro t h1 h2; rw [← hUchar t h1 h2, h.F5_up h1 h2, not_not]
  have hqA := h.q_notA
  have hql := h.q_ne_l
  by_cases hE1 : E = 1
  · have hz : z = m - 1 := by rw [← hEz]; omega
    by_cases hoz : outer q m A B z
    · have hLd : ∀ y, 1 ≤ y → y < q → inF q m A y → inF q m A (y - 1) := by
        intro y hy1 hyq hy
        have hyB := hFB y hy (by omega)
        have := h.F4b (u := 1) (by rw [← hz]; exact hzF) (by rw [← hz]; exact hoz) le_rfl (by omega)
          hyB (by omega) hyq
        rwa [Int.emod_eq_of_lt (by omega) (by omega)] at this
      refine ⟨1, le_rfl, by omega, Or.inl ?_⟩
      apply zruns_le_three' A 1 0 (q + K + 1) 0
      intro w hw hw1
      have hwb := h.ld.A_bd hw
      by_cases hwq : w < q
      · by_cases hw0 : w = 0
        · left; exact hw0
        · exfalso
          have hw1' : w ≠ 1 := fun e => hw1 (by rw [e]; simpa using h.ld.h0A)
          have e1 : ¬ inF q m A (q - w) := by rw [h.F5_low (by omega) hwq, not_not]; exact hw
          have e2 : inF q m A (q - (w - 1)) := by rw [h.F5_low (by omega) (by omega)]; exact hw1
          have := hLd (q - (w - 1)) (by omega) (by omega) e2
          rw [show q - (w - 1) - 1 = q - w by ring] at this
          exact e1 this
      · have hwq' : q < w := lt_of_le_of_ne (not_lt.1 hwq) (fun e => hqA (e ▸ hw))
        right; left
        have h1 := (hAup (w - q) (by omega) (by omega)).1 (by rwa [show q + (w - q) = w by ring])
        by_cases hwq1 : w = q + 1
        · exfalso; apply h1; omega
        · have h2 : ¬ ¬ (E ≤ w - q - 1 ∧ w - q - 1 ≤ K) := by
            rw [← hAup (w - q - 1) (by omega) (by omega), show q + (w - q - 1) = w - 1 by ring]
            exact hw1
          push Not at h2
          omega
    · exfalso
      have hKB : m - K ∈ B := hFB _ hKF (by omega)
      have hKM' : K = m - q - 1 := by
        by_contra hc
        have := h.F4c (u := 1) (v := K) (by rw [← hz]; exact hzF) (by rw [← hz]; exact hoz) le_rfl
          hKB (by omega) (by omega)
        have := hKmax (1 + K) (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, this⟩)
        omega
      have hqlt : q < l := by
        rcases lt_or_gt_of_ne hql with e | e
        · exact e
        · omega
      have := (hAup (l - q) (by omega) (by have := h.ld.hl2; omega)).1
        (by rw [show q + (l - q) = l by ring]; exact h.ld.hlA)
      omega
  · exfalso
    have hqlt : q < l := by
      rcases lt_or_gt_of_ne hql with e | e
      · exact e
      · omega
    have hnotA : ∀ t, 1 ≤ t → t < m - q → E ≤ t → t ≤ K → q + t ∉ A := by
      intro t h1 h2 h3 h4 hA
      exact (hAup t h1 h2).1 hA ⟨h3, h4⟩
    by_cases hg1 : K = m - q - 1
    · have h1 := hnotA K (by omega) (by omega) (by omega) le_rfl
      have h2 := hnotA (K - 1) (by omega) (by omega) (by omega) (by omega)
      rw [show q + K = m - 1 by omega] at h1
      rw [show q + (K - 1) = m - 2 by omega] at h2
      rcases (show l = m - 1 ∨ l = m - 2 by omega) with e | e
      · exact h1 (e ▸ h.ld.hlA)
      · exact h2 (e ▸ h.ld.hlA)
    by_cases hg2 : K = m - q - 2
    · have h1 := hnotA K (by omega) (by omega) (by omega) le_rfl
      have h2 := hnotA (K - 1) (by omega) (by omega) (by omega) (by omega)
      rw [show q + K = m - 2 by omega] at h1
      rw [show q + (K - 1) = m - 3 by omega] at h2
      have hm2B : m - 2 ∉ B := by
        intro hb
        have := hu0min 2 (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hb⟩)
        omega
      apply h.win 2 3 (by omega) (by omega) (by omega)
      · intro hs
        rcases h.top2 hs with e | e
        · exact h1 e
        · exact hm1B e.2
      · intro hs
        rcases h.top3 hs with e | e | e
        · exact h2 e
        · exact hm1B e.2
        · exact hm2B e.2
    · have hm1A : m - 1 ∈ A := by
        have := (hAup (m - q - 1) (by omega) (by omega)).2 (by omega)
        rwa [show q + (m - q - 1) = m - 1 by ring] at this
      have hm2A : m - 2 ∈ A := by
        have := (hAup (m - q - 2) (by omega) (by omega)).2 (by omega)
        rwa [show q + (m - q - 2) = m - 2 by ring] at this
      exact hRP ⟨h.l_eq_of (s := 0) hm1A, hm2A, hm1B, h1B⟩

end LQ

end BridgePlan.Finite
