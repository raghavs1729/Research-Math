import P.Bridge.Finite.LCase1

/-!
# Lemma L, Case 2: `1 ∈ B` outer and `m − 1 ∈ B` (w4b l.1006–1011)

If `m − 1` is inner, the reflection puts the configuration in Case 1. If `m − 1` is outer, (F4) shows
that `L = F ∩ [0, q)` and `U = {u ∈ [0, m − q) : −u ∈ F}` have run starts only at `0` and at the
exceptional point (`z`, resp. `m − z`), which lies in only one of them; (F5) gives `ρ₁(A) ≤ 3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Ends of a finite set in step 1. -/
def endsF (X : Finset ℤ) : Finset ℤ := X.filter (fun x => x + 1 ∉ X)

theorem card_endsF (X : Finset ℤ) : (endsF X).card = zruns X 1 := by
  rw [zruns_eq_zends]; rfl

namespace LQ

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : LQ l m a b p q A B)
include h

/-- Counting starts of `A` (step 1) via the starts of `L` and the ends of `U`. -/
theorem runs_A_of_LU (z : ℤ)
    (hL : ∀ y, 2 ≤ y → y < q → inF q m A y → ¬ inF q m A (y - 1) → y = z)
    (Uset : Finset ℤ) (hU : ∀ t, 1 ≤ t → t < m - q → (t ∈ Uset ↔ inF q m A (m - t)))
    (hU0 : (0 : ℤ) ∈ Uset) (hUsub : ∀ u ∈ Uset, 0 ≤ u ∧ u < m - q)
    (hcount : (z < q → zruns Uset 1 ≤ 1) ∧ (q < z → zruns Uset 1 ≤ 2)) (hzq : z ≠ q) :
    zruns A 1 ≤ 3 := by
  have hq1 := h.hq1; have hq2 := h.hq2
  have hqA : q ∉ A := h.q_notA
  have hAm : ∀ w ∈ A, 0 ≤ w ∧ w ≤ m - 1 := fun w hw => h.ld.A_bd hw
  -- a start of `A` above `q` gives an end of `U`
  have hup : ∀ w ∈ A, w - 1 ∉ A → q < w → w - q - 1 ∈ endsF Uset := by
    intro w hw hw1 hwq
    have hwm := (hAm w hw).2
    have ht : w - q ∉ Uset := by
      rw [hU _ (by omega) (by omega), h.F5_up (by omega) (by omega), not_not,
        show q + (w - q) = w by ring]; exact hw
    have ht1 : w - q - 1 ∈ Uset := by
      by_cases hw' : w = q + 1
      · rw [hw']; simpa using hU0
      · rw [hU _ (by omega) (by omega), h.F5_up (by omega) (by omega),
          show q + (w - q - 1) = w - 1 by ring]; exact hw1
    refine mem_filter.2 ⟨ht1, ?_⟩
    rwa [show w - q - 1 + 1 = w - q by ring]
  -- a start of `A` in `[1, q)` comes from the start `z` of `L`
  have hlow : ∀ w ∈ A, w - 1 ∉ A → 0 < w → w < q → w = q - z + 1 := by
    intro w hw hw1 hw0 hwq
    have e1 : ¬ inF q m A (q - w) := by rw [h.F5_low (by omega) hwq, not_not]; exact hw
    have e2 : inF q m A (q - (w - 1)) := by rw [h.F5_low (by omega) (by omega)]; exact hw1
    have hw1' : w ≠ 1 := fun e => hw1 (by rw [e]; simpa using h.ld.h0A)
    have := hL (q - w + 1) (by omega) (by omega)
      (by rwa [show q - w + 1 = q - (w - 1) by ring]) (by rwa [show q - w + 1 - 1 = q - w by ring])
    omega
  rcases lt_or_gt_of_ne hzq with hzq' | hzq'
  · -- `z < q`
    have hc := hcount.1 hzq'
    rw [← card_endsF] at hc
    have := zruns_le_card_starts A ({0, q - z + 1} ∪ (endsF Uset).image (· + q + 1)) 1
      (fun w hw hw1 => by
        have := hAm w hw
        rw [mem_union, mem_insert, mem_singleton, mem_image]
        by_cases hw0 : w = 0
        · left; left; exact hw0
        · by_cases hwq : w < q
          · left; right; exact hlow w hw hw1 (by omega) hwq
          · right
            have hwq' : q < w := lt_of_le_of_ne (not_lt.1 hwq) (fun e => hqA (e ▸ hw))
            exact ⟨w - q - 1, hup w hw hw1 hwq', by ring⟩)
    have h2 := card_union_le ({0, q - z + 1} : Finset ℤ) ((endsF Uset).image (· + q + 1))
    have h3 := card_image_le (s := endsF Uset) (f := (· + q + 1))
    have h4 : (({0, q - z + 1} : Finset ℤ)).card ≤ 2 := card_le_two
    omega
  · -- `z > q`: no start of `A` in `[1, q)`
    have hc := hcount.2 hzq'
    rw [← card_endsF] at hc
    have := zruns_le_card_starts A ({0} ∪ (endsF Uset).image (· + q + 1)) 1
      (fun w hw hw1 => by
        have := hAm w hw
        rw [mem_union, mem_singleton, mem_image]
        by_cases hw0 : w = 0
        · left; exact hw0
        · by_cases hwq : w < q
          · exfalso; have := hlow w hw hw1 (by omega) hwq; omega
          · right
            have hwq' : q < w := lt_of_le_of_ne (not_lt.1 hwq) (fun e => hqA (e ▸ hw))
            exact ⟨w - q - 1, hup w hw hw1 hwq', by ring⟩)
    have h2 := card_union_le ({0} : Finset ℤ) ((endsF Uset).image (· + q + 1))
    have h3 := card_image_le (s := endsF Uset) (f := (· + q + 1))
    simp only [card_singleton] at h2
    omega

/-- The set `U` (with `0`). -/
def Uset (q m : ℤ) (A : Finset ℤ) : Finset ℤ :=
  (Ico 0 (m - q)).filter (fun u => u = 0 ∨ inF q m A (m - u))

theorem mem_Uset {t : ℤ} (h1 : 1 ≤ t) (h2 : t < m - q) : t ∈ Uset q m A ↔ inF q m A (m - t) := by
  simp only [Uset, mem_filter, mem_Ico]
  constructor
  · rintro ⟨-, e | e⟩
    · omega
    · exact e
  · intro e; exact ⟨⟨by omega, h2⟩, Or.inr e⟩

theorem case2 (h1B : 1 ∈ B) (ho1 : outer q m A B 1) (hm1B : m - 1 ∈ B) : FewRuns A B m := by
  have hq1 := h.hq1; have hq2 := h.hq2; have hmg := h.ld.m_ge
  by_cases hom : outer q m A B (m - 1)
  · obtain ⟨z, hzF, hzB, hz0, hzu⟩ := h.exists_z
    have hFB : ∀ x, inF q m A x → x ≠ z → x ∈ B := fun x hx hxz => by
      by_contra hb; exact hxz (hzu x hx hb)
    have h1F : inF q m A 1 := h.inF_of_B h1B (by omega)
    have hm1F : inF q m A (m - 1) := h.inF_of_B hm1B (by omega)
    have hq2' : 2 ≤ q := by
      by_contra hc
      have : q = 1 := by omega
      rw [← this] at h1F; exact h.q_notF h1F
    have hqm : q < m - 1 := by
      by_contra hc
      have : m - 1 = q := by omega
      rw [this] at hm1F; exact h.q_notF hm1F
    have hzq : z ≠ q := fun e => h.q_notF (e ▸ hzF)
    -- `L`: `y ∈ L ∖ {0, z}` has `y − 1 ∈ L`
    have hLs : ∀ y, 1 ≤ y → y < q → inF q m A y → y ≠ z → inF q m A (y - 1) := by
      intro y hy1 hyq hy hyz
      have := h.F4b hm1F hom le_rfl (by omega) (hFB y hy hyz) (by omega) hyq
      rwa [Int.emod_eq_of_lt (by omega) (by omega)] at this
    -- `U`: `u ∈ U ∖ {0, m − z}` has `u − 1 ∈ U`
    have hUs : ∀ u, 1 ≤ u → u < m - q → inF q m A (m - u) → m - u ≠ z →
        u = 1 ∨ inF q m A (m - (u - 1)) := by
      intro u hu1 huM hu huz
      by_cases hu1' : u = 1
      · left; exact hu1'
      · right
        have := h.F4a h1F (by omega) ho1 (hFB _ hu huz) hu1 huM
        rwa [show 1 - u = -(u - 1) by ring, emod_neg_add (by omega) (by omega)] at this
    refine ⟨1, le_rfl, by omega, Or.inl ?_⟩
    apply h.runs_A_of_LU z (fun y hy2 hyq hy hy1 => by
        by_contra hyz; exact hy1 (hLs y (by omega) hyq hy hyz))
      (Uset q m A) (fun t h1 h2 => h.mem_Uset h1 h2)
      (mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, by omega⟩, Or.inl rfl⟩)
      (fun u hu => by simp only [Uset, mem_filter, mem_Ico] at hu; exact hu.1) ?_ hzq
    have hst : ∀ u ∈ Uset q m A, u - 1 ∉ Uset q m A → u = 0 ∨ m - u = z := by
      intro u hu hu1
      simp only [Uset, mem_filter, mem_Ico] at hu
      rcases hu.2 with e | e
      · left; exact e
      · right
        by_contra huz
        rcases hUs u (by by_contra hc; have : u = 0 := by omega
                         rw [this] at e; simp [inF] at e) hu.1.2 e huz with e1 | e1
        · apply hu1; rw [e1]; exact mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, by omega⟩, Or.inl (by ring)⟩
        · apply hu1
          have hu0 : 1 ≤ u := by by_contra hc; have : u = 0 := by omega
                                 rw [this] at e; simp [inF] at e
          simp only [Uset, mem_filter, mem_Ico]
          exact ⟨⟨by omega, by omega⟩, Or.inr e1⟩
    constructor
    · intro hzq'
      have := zruns_le_card_starts (Uset q m A) {0} 1 (fun u hu hu1 => by
        rcases hst u hu hu1 with e | e
        · simpa using e
        · exfalso
          simp only [Uset, mem_filter, mem_Ico] at hu
          omega)
      simpa using this
    · intro _
      have := zruns_le_card_starts (Uset q m A) {0, m - z} 1 (fun u hu hu1 => by
        rcases hst u hu hu1 with e | e
        · simp [e]
        · simp [show u = m - z by omega])
      exact le_trans this card_le_two
  · -- `m − 1` inner: reflect to Case 1
    have hql := h.q_lt_l (Or.inl h1B)
    have hr := h.rf hql
    apply fewRuns_rf (l := l)
    apply hr.case1
    · exact E1P.mem_rf.2 (by simpa using hm1B)
    · unfold outer at hom ⊢
      push Not at hom
      rw [rf_add, E1P.mem_rf, not_not, show l + m - (l - q + m - 1) = q + m - (m - 1) by ring]
      exact hom

end LQ

end BridgePlan.Finite
