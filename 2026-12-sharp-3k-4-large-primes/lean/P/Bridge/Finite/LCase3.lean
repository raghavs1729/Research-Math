import P.Bridge.Finite.LF2

/-!
# Lemma L, Case 3: `1 ∈ B` outer, `m − 1 ∉ B`, `U_Q = {0}`, `z > q` (w4b l.1013–1034)

Setup (`C3`): `Q ⊆ [0, q)`, `L = Q`, `U = {0, E}` with `E = m − z`; `M = m − q = 2, 3` are
impossible and `E = 1` is the reprojection configuration, so `M ≥ 4`, `E ≥ 2`. Sub-case (3b) (no
positive inner point of `L`): `2Q` misses two points of `[q + 1, m − 1]`, which gives `ρ_d(B) ≤ 3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Data of Case 3 after the setup. -/
structure C3 (l m a b p q z : ℤ) (A B : Finset ℤ) : Prop where
  lq : LQ l m a b p q A B
  h1B : 1 ∈ B
  ho1 : LQ.outer q m A B 1
  hm1B : m - 1 ∉ B
  hQlow : ∀ y ∈ B, y < m → y < q
  hzF : inF q m A z
  hzB : z ∉ B
  hzq : q < z
  hzu : ∀ x, inF q m A x → x ∉ B → x = z
  hM : 4 ≤ m - q
  hE : 2 ≤ m - z

namespace LQ

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : LQ l m a b p q A B)
include h

theorem case3_setup (h1B : 1 ∈ B) (ho1 : outer q m A B 1) (hm1B : m - 1 ∉ B)
    (hUQ : ∀ t, 1 ≤ t → t < m - q → m - t ∉ B)
    {z : ℤ} (hzF : inF q m A z) (hzB : z ∉ B) (hzu : ∀ x, inF q m A x → x ∉ B → x = z)
    (hzq : q < z) (hRP : ¬ Reproj l m A B) : C3 l m a b p q z A B := by
  have hq1 := h.hq1; have hq2 := h.hq2; have hmg := h.ld.m_ge; have := h.ld.hl1; have := h.ld.hl2
  have hzm := hzF.2.1
  have hQlow : ∀ y ∈ B, y < m → y < q := by
    intro y hy hym
    have hyF := h.inF_of_B hy hym
    rcases lt_trichotomy y q with e | e | e
    · exact e
    · exact absurd (e ▸ hyF) h.q_notF
    · exact absurd (by rwa [show m - (m - y) = y by ring]) (hUQ (m - y) (by omega) (by omega))
  have hAup : ∀ t, 1 ≤ t → t < m - q → (q + t ∈ A ↔ t ≠ m - z) := by
    intro t h1 h2
    rw [← not_not (a := q + t ∈ A), ← h.F5_up h1 h2]
    constructor
    · intro hF e; apply hF; rw [e, show m - (m - z) = z by ring]; exact hzF
    · intro hne hF
      by_cases hB : m - t ∈ B
      · have := hQlow _ hB (by omega); omega
      · have := hzu _ hF hB; omega
  have hqA := h.q_notA
  have hql := h.q_ne_l
  refine ⟨h, h1B, ho1, hm1B, hQlow, hzF, hzB, hzq, hzu, ?_, ?_⟩
  · by_contra hM
    by_cases hM2 : m - q = 2
    · have hz : z = m - 1 := by omega
      have h1 : m - 1 ∉ A := by
        have := (hAup 1 le_rfl (by omega)).not.2 (by omega); rwa [show q + 1 = m - 1 by omega] at this
      rcases (show l = m - 1 ∨ l = m - 2 by omega) with e | e
      · exact h1 (e ▸ h.ld.hlA)
      · exact hqA (by rw [show q = m - 2 by omega, ← e]; exact h.ld.hlA)
    · have hM3 : m - q = 3 := by omega
      have hm1B' : m - 1 ∉ B := fun hb => by have := hQlow _ hb (by omega); omega
      have hm2B : m - 2 ∉ B := fun hb => by have := hQlow _ hb (by omega); omega
      have hm3A : m - 3 ∉ A := by rw [show m - 3 = q by omega]; exact hqA
      have h3 : 2 * m - 3 ∉ A + B := by
        intro hs
        rcases h.top3 hs with e | e | e
        · exact hm3A e
        · exact hm1B' e.2
        · exact hm2B e.2
      rcases (show z = m - 1 ∨ z = m - 2 by omega) with hz | hz
      · have h1 : m - 2 ∉ A := by
          have := (hAup 1 le_rfl (by omega)).not.2 (by omega); rwa [show q + 1 = m - 2 by omega] at this
        apply h.win 2 3 (by omega) (by omega) (by omega) _ h3
        intro hs
        rcases h.top2 hs with e | e
        · exact h1 e
        · exact hm1B' e.2
      · have h1 : m - 1 ∉ A := by
          have := (hAup 2 (by norm_num) (by omega)).not.2 (by omega); rwa [show q + 2 = m - 1 by omega] at this
        exact h.win 1 3 (by omega) (by omega) (by omega) (fun hs => h1 (h.top1 hs)) h3
  · by_contra hE
    have hM : 4 ≤ m - q := by
      by_contra hM
      -- repeat of the size argument is not needed: `E = 1` with `M ≤ 3` was handled above only
      -- when proving `4 ≤ m − q`; here we re-derive the contradiction from `M ≥ 2`
      have hz : z = m - 1 := by omega
      by_cases hM2 : m - q = 2
      · have h1 : m - 1 ∉ A := by
          have := (hAup 1 le_rfl (by omega)).not.2 (by omega); rwa [show q + 1 = m - 1 by omega] at this
        rcases (show l = m - 1 ∨ l = m - 2 by omega) with e | e
        · exact h1 (e ▸ h.ld.hlA)
        · exact hqA (by rw [show q = m - 2 by omega, ← e]; exact h.ld.hlA)
      · have hM3 : m - q = 3 := by omega
        have hm1B' : m - 1 ∉ B := fun hb => by have := hQlow _ hb (by omega); omega
        have hm2B : m - 2 ∉ B := fun hb => by have := hQlow _ hb (by omega); omega
        have hm3A : m - 3 ∉ A := by rw [show m - 3 = q by omega]; exact hqA
        have h3 : 2 * m - 3 ∉ A + B := by
          intro hs
          rcases h.top3 hs with e | e | e
          · exact hm3A e
          · exact hm1B' e.2
          · exact hm2B e.2
        have h1 : m - 2 ∉ A := by
          have := (hAup 1 le_rfl (by omega)).not.2 (by omega); rwa [show q + 1 = m - 2 by omega] at this
        apply h.win 2 3 (by omega) (by omega) (by omega) _ h3
        intro hs
        rcases h.top2 hs with e | e
        · exact h1 e
        · exact hm1B' e.2
    have hm1A : m - 1 ∈ A := by
      have := (hAup (m - q - 1) (by omega) (by omega)).2 (by omega)
      rwa [show q + (m - q - 1) = m - 1 by ring] at this
    have hm2A : m - 2 ∈ A := by
      have := (hAup (m - q - 2) (by omega) (by omega)).2 (by omega)
      rwa [show q + (m - q - 2) = m - 2 by ring] at this
    exact hRP ⟨h.l_eq_of (s := 0) hm1A, hm2A, hm1B, h1B⟩

end LQ

/-- `|Q ∪ (Q + d)| = |Q| + ρ_d(Q)`. -/
theorem card_union_shift (Q : Finset ℤ) (d : ℤ) :
    (Q ∪ Q.image (· + d)).card = Q.card + zruns Q d := by
  rw [zruns_eq_zends]
  have h1 : Q.image (· + d) \ Q = (Q.filter (fun x => x + d ∉ Q)).image (· + d) := by
    ext y
    simp only [mem_sdiff, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩; exact ⟨x, ⟨hx, hn⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hn⟩
  have h2 := card_union_add_card_inter Q (Q.image (· + d))
  have h3 := card_sdiff_add_card_inter (Q.image (· + d)) Q
  rw [h1, card_image_of_injective _ (add_left_injective d), inter_comm] at h3
  unfold zends
  omega

/-- Adding one point adds at most one run. -/
theorem zruns_insert_le (Q : Finset ℤ) (x d : ℤ) : zruns (insert x Q) d ≤ zruns Q d + 1 := by
  have := zruns_le_card_starts (insert x Q) (insert x (Q.filter (fun w => w - d ∉ Q))) d
    (fun w hw hw1 => by
      rcases mem_insert.1 hw with e | e
      · exact mem_insert.2 (Or.inl e)
      · exact mem_insert.2 (Or.inr (mem_filter.2 ⟨e, fun hq => hw1 (mem_insert.2 (Or.inr hq))⟩)))
  exact le_trans this (le_trans (card_insert_le _ _) le_rfl)

namespace C3

variable {l m a b p q z : ℤ} {A B : Finset ℤ} (c : C3 l m a b p q z A B)
include c

/-- **(3b)**: no positive inner point of `L`. -/
theorem case3b (hno : ∀ y ∈ B, 0 < y → y < q → LQ.outer q m A B y) : FewRuns A B m := by
  have h := c.lq
  have hq1 := h.hq1; have hq2 := h.hq2; have hmg := h.ld.m_ge
  have hM := c.hM; have hE := c.hE; have hzq := c.hzq; have hzm := c.hzF.2.1
  have hsum : ∀ x ∈ B, ∀ y ∈ B, x < m → y < m → q < x + y → x + y < m → x + y = z := by
    intro x hx y hy hxm hym h1 h2
    have hxq := c.hQlow x hx hxm; have hyq := c.hQlow y hy hym
    have hx0 : 0 < x := by
      by_contra hc; have := (h.ld.hB y hy).1; omega
    have := h.F2_outer (h.inF_of_B hx hxm) (hno x hx hx0 hxq) hy hym h1 (by omega)
    rw [Int.emod_eq_of_lt (by have := (h.ld.hB y hy).1; omega) h2] at this
    by_contra hne
    have hxyB : x + y ∉ B := fun hb => by have := c.hQlow _ hb h2; omega
    exact hne (c.hzu _ this hxyB)
  obtain ⟨g, d, hd1, hd2, hg1, hg2, hgz, hgdz⟩ : ∃ g d : ℤ, 1 ≤ d ∧ d ≤ 2 ∧ q + 1 ≤ g ∧
      g + d ≤ m - 1 ∧ g ≠ z ∧ g + d ≠ z := by
    by_cases hz1 : z = q + 1
    · exact ⟨q + 2, 1, le_rfl, by norm_num, by omega, by omega, by omega, by omega⟩
    · by_cases hz2 : z = q + 2
      · exact ⟨q + 1, 2, by norm_num, le_rfl, le_rfl, by omega, by omega, by omega⟩
      · exact ⟨q + 1, 1, le_rfl, by norm_num, le_rfl, by omega, by omega, by omega⟩
  set Q := B.erase m with hQ
  have hQB : ∀ x ∈ Q, x ∈ B ∧ x < m := fun x hx => by
    obtain ⟨hne, hx⟩ := mem_erase.1 hx; have := h.ld.hB x hx; exact ⟨hx, by omega⟩
  have hcQ : (Q.card : ℤ) = b - 1 := by
    rw [card_erase_of_mem h.ld.hmB]; have := h.ld.hcB
    have : 1 ≤ B.card := card_pos.2 ⟨m, h.ld.hmB⟩
    omega
  set S := Q ∪ Q.image (· + d)
  set S' := S.image (g + d - ·)
  have hdisj : Disjoint Q S' := by
    rw [disjoint_left]
    intro x hxQ hxS'
    obtain ⟨y, hy, e⟩ := mem_image.1 hxS'
    obtain ⟨hxB, hxm⟩ := hQB x hxQ
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨hyB, hym⟩ := hQB y hy
      have := hsum x hxB y hyB hxm hym (by have := c.hQlow y hyB hym; omega)
        (by have := c.hQlow y hyB hym; omega)
      omega
    · obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
      obtain ⟨hyB, hym⟩ := hQB y' hy'
      have := hsum x hxB y' hyB hxm hym (by have := c.hQlow y' hyB hym; omega)
        (by have := c.hQlow y' hyB hym; omega)
      omega
  have hsub : Q ∪ S' ⊆ Ico 0 m := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨hxB, hxm⟩ := hQB x hx; exact mem_Ico.2 ⟨(h.ld.hB x hxB).1, hxm⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      rcases mem_union.1 hy with hy | hy
      · obtain ⟨hyB, hym⟩ := hQB y hy
        have := c.hQlow y hyB hym; have := (h.ld.hB y hyB).1
        exact mem_Ico.2 ⟨by omega, by omega⟩
      · obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
        obtain ⟨hyB, hym⟩ := hQB y' hy'
        have := c.hQlow y' hyB hym; have := (h.ld.hB y' hyB).1
        exact mem_Ico.2 ⟨by omega, by omega⟩
  have hc1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun x y e => by simpa using e),
    card_union_shift, Int.card_Ico] at hc1
  have hBQ : B = insert m Q := (insert_erase h.ld.hmB).symm
  refine ⟨d, hd1, by omega, Or.inr ?_⟩
  rw [hBQ]
  have := zruns_insert_le Q m d
  have := h.ld.hm; have := h.ld.hab
  omega

end C3

end BridgePlan.Finite
