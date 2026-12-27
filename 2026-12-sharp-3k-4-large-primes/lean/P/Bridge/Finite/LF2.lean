import P.Bridge.Finite.LF
import P.Bridge.Finite.LRefl

/-!
# Lemma L: window facts, (F4), (F5), and the reflection of the data with `q`
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open E1P

set_option linter.unusedSectionVars false

/-- Upward closure of a predicate on an integer interval. -/
theorem pred_up (P : ℤ → Prop) (z hi : ℤ) (hz : P z) (hstep : ∀ w, P w → z ≤ w → w < hi → P (w + 1)) :
    ∀ t, z ≤ t → t ≤ hi → P t := by
  intro t hzt hti
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t - z = n := ⟨(t - z).toNat, by omega⟩
  induction n generalizing t with
  | zero => rwa [show t = z by omega]
  | succ n ih =>
    have := ih (t - 1) (by omega) (by omega) (by omega)
    have h2 := hstep (t - 1) this (by omega) (by omega)
    rwa [show t - 1 + 1 = t by ring] at h2

/-- Downward closure of a predicate on an integer interval. -/
theorem pred_down (P : ℤ → Prop) (z lo : ℤ) (hz : P z) (hstep : ∀ w, P w → lo < w → w ≤ z → P (w - 1)) :
    ∀ t, lo ≤ t → t ≤ z → P t := by
  intro t hlo hzt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z - t = n := ⟨(z - t).toNat, by omega⟩
  induction n generalizing t with
  | zero => rwa [show t = z by omega]
  | succ n ih =>
    have := ih (t + 1) (by omega) (by omega) (by omega)
    have h2 := hstep (t + 1) this (by omega) (by omega)
    rwa [show t + 1 - 1 = t by ring] at h2

/-- Two-step descent: a predicate closed under `t ↦ t − 2` (above `lo + 1`) holding at `t` holds
at `lo` or `lo + 1` (the one of the parity of `t`). -/
theorem pred_down2 (P : ℤ → Prop) (lo : ℤ) (hstep : ∀ w, P w → lo + 2 ≤ w → P (w - 2)) :
    ∀ t, lo ≤ t → P t → P (lo + (t - lo) % 2) := by
  intro t hlo hP
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t - lo = n := ⟨(t - lo).toNat, by omega⟩
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    by_cases ht : lo + 2 ≤ t
    · have := ih (n - 2) (by omega) (t - 2) (by omega) (hstep t hP ht) (by omega)
      rwa [show (t - 2 - lo) % 2 = (t - lo) % 2 by omega] at this
    · rcases (show t = lo ∨ t = lo + 1 by omega) with rfl | rfl
      · simpa using hP
      · simpa using hP

theorem emod_neg_add {m s : ℤ} (h1 : 0 < s) (h2 : s < m) : (-s) % m = m - s :=
  emod_eq_of_dvd (by omega) (by omega) ⟨-1, by ring⟩

/-- The reprojection configuration. -/
def Reproj (l m : ℤ) (A B : Finset ℤ) : Prop := l = m - 1 ∧ m - 2 ∈ A ∧ m - 1 ∉ B ∧ 1 ∈ B

instance (q m : ℤ) (A : Finset ℤ) : DecidablePred (inF q m A) := fun x => by
  unfold inF; infer_instance

namespace LQ

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : LQ l m a b p q A B)
include h

theorem top1 (hs : 2 * m - 1 ∈ A + B) : m - 1 ∈ A := by
  obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 hs
  have := h.ld.A_bd hx; have := h.ld.hB y hy
  rwa [show m - 1 = x by omega]

theorem top2 (hs : 2 * m - 2 ∈ A + B) : m - 2 ∈ A ∨ (m - 1 ∈ A ∧ m - 1 ∈ B) := by
  obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 hs
  have := h.ld.A_bd hx; have := h.ld.hB y hy
  rcases (show x = m - 2 ∨ x = m - 1 by omega) with rfl | rfl
  · left; exact hx
  · right; exact ⟨hx, by rwa [show m - 1 = y by omega]⟩

theorem top3 (hs : 2 * m - 3 ∈ A + B) :
    m - 3 ∈ A ∨ (m - 2 ∈ A ∧ m - 1 ∈ B) ∨ (m - 1 ∈ A ∧ m - 2 ∈ B) := by
  obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 hs
  have := h.ld.A_bd hx; have := h.ld.hB y hy
  rcases (show x = m - 3 ∨ x = m - 2 ∨ x = m - 1 by omega) with rfl | rfl | rfl
  · left; exact hx
  · right; left; exact ⟨hx, by rwa [show m - 1 = y by omega]⟩
  · right; right; exact ⟨hx, by rwa [show m - 2 = y by omega]⟩

theorem l_eq_of {s : ℤ} (hs : m - 1 ∈ A) : l = m - 1 := by
  have := h.ld.hA _ hs; have := h.ld.hl2; omega

theorem q_ne_l : q ≠ l := fun e => h.hqT (e ▸ (h.ld.inA h.ld.hlA).1)

/-- Window facts: at most one of `2m − 3, 2m − 2, 2m − 1` is missing from `T`. -/
theorem win (i j : ℤ) (hi : i = 3 ∨ i = 2 ∨ i = 1) (hj : j = 3 ∨ j = 2 ∨ j = 1) (hij : i ≠ j)
    (h1 : 2 * m - i ∉ A + B) (h2 : 2 * m - j ∉ A + B) : False := by
  have hw := h.ld.window
  have hp := h.ld.hp
  have hsub : (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) ⊆
      ({0, 1, 2} : Finset ℤ) \ {3 - i, 3 - j} := by
    intro s hs
    simp only [mem_filter, mem_insert, mem_singleton] at hs
    simp only [mem_sdiff, mem_insert, mem_singleton]
    refine ⟨hs.1, ?_⟩
    rintro (e | e)
    · exact h1 (by rw [show 2 * m - i = s + p by omega]; exact hs.2.2)
    · exact h2 (by rw [show 2 * m - j = s + p by omega]; exact hs.2.2)
  have := card_le_card hsub
  have hc : (({0, 1, 2} : Finset ℤ) \ {3 - i, 3 - j}).card ≤ 1 := by
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp_all <;> decide
  omega

/-- `l = m − 2`: `1, 2m − 3, 2m − 2 ∈ T`. -/
theorem win_lm2 (hl : l = m - 2) : 1 ∈ A + B ∧ 2 * m - 3 ∈ A + B ∧ 2 * m - 2 ∈ A + B := by
  have hmg := h.ld.m_ge
  have hw := h.ld.window
  have hp := h.ld.hp
  have h2 : 2 * m - 1 ∉ A + B := fun hT => by have := h.ld.T_bd hT; omega
  have hsub : (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) ⊆
      (({0, 1} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) := by
    intro s hs
    simp only [mem_filter, mem_insert, mem_singleton] at hs ⊢
    refine ⟨?_, hs.2⟩
    rcases hs.1 with e | e | e
    · left; exact e
    · right; exact e
    · exfalso; exact h2 (by rw [show 2 * m - 1 = s + p by omega]; exact hs.2.2)
  have hc := card_le_card hsub
  rw [hw] at hc
  have hc2 : ((({0, 1} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B)).card ≤ 2 :=
    le_trans (card_filter_le _ _) (by simp)
  have heq := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [show ((({0, 1} : Finset ℤ))).card = 2 by simp]; omega)
  have h1m : (1 : ℤ) ∈ (({0, 1} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) := by
    rw [heq]; simp
  have h0m : (0 : ℤ) ∈ (({0, 1} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) := by
    rw [heq]; simp
  simp only [mem_filter] at h1m h0m
  refine ⟨h1m.2.1, ?_, ?_⟩
  · rw [show 2 * m - 3 = 0 + p by omega]; exact h0m.2.2
  · rw [show 2 * m - 2 = 1 + p by omega]; exact h1m.2.2

/-- `q ≤ l − 1` when `1 ∈ B` or `m − 1 ∈ B`. -/
theorem q_lt_l (hnb : 1 ∈ B ∨ m - 1 ∈ B) : q ≤ l - 1 := by
  have hql : q ≠ l := fun e => h.hqT (e ▸ (h.ld.inA h.ld.hlA).1)
  have := h.hq2; have := h.ld.hl1; have := h.ld.hl2; have := h.ld.m_ge
  by_contra hc
  have hq : q = m - 1 := by omega
  have hl : l = m - 2 := by omega
  rcases hnb with h1 | h1
  · have := h.inF_of_B h1 (by omega)
    apply this.2.2
    rw [hq, show m - 1 - 1 = m - 2 by ring, Int.emod_eq_of_lt (by omega) (by omega), ← hl]
    exact h.ld.hlA
  · have := h.inF_of_B h1 (by omega)
    rw [← hq] at this; exact h.q_notF this

/-- The reflection, with `q ↦ l − q`. -/
theorem rf (hql : q ≤ l - 1) : LQ l m a b p (l - q) (rf l A) (rf m B) := by
  have hT' := rf_add l m A B
  have hq1 := h.hq1; have hq2 := h.hq2; have := h.ld.hl2
  refine ⟨h.ld.rf, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hT', mem_rf, show l + m - (l - q) = q + m by ring]; exact h.hqmT
  · rw [hT', mem_rf, show l + m - (l - q + m) = q by ring]; exact h.hqT
  · intro s hs0 hs1 hsq
    rw [hT', mem_rf, mem_rf]
    by_cases hsl : s ≤ l
    · rcases h.hall (l - s) (by omega) (by omega) (by omega) with e | e
      · right; rwa [show l + m - (s + m) = l - s by ring]
      · left; rwa [show l + m - s = l - s + m by ring]
    · rcases h.hall (l + m - s) (by omega) (by omega) (by omega) with e | e
      · left; exact e
      · exfalso; have := h.ld.T_bd e; omega

/-- **(F5)**, lower part: for `0 ≤ s < q`, `q − s ∈ F ↔ s ∉ A`. -/
theorem F5_low {s : ℤ} (h0 : 0 ≤ s) (h1 : s < q) : inF q m A (q - s) ↔ s ∉ A := by
  have := h.hq2
  unfold inF
  rw [show q - (q - s) = s by ring, Int.emod_eq_of_lt h0 (by omega)]
  constructor
  · exact fun h => h.2.2
  · exact fun hs => ⟨by omega, by omega, hs⟩

/-- **(F5)**, upper part: for `1 ≤ t < m − q`, `m − t ∈ F ↔ q + t ∉ A`. -/
theorem F5_up {t : ℤ} (h0 : 1 ≤ t) (h1 : t < m - q) : inF q m A (m - t) ↔ q + t ∉ A := by
  have := h.hq1
  unfold inF
  rw [emod_eq_of_dvd (r := q + t) (by omega) (by omega) ⟨-1, by ring⟩]
  constructor
  · exact fun h => h.2.2
  · exact fun hs => ⟨by omega, by omega, hs⟩

/-- **(F4)** (a): `x ∈ L ∖ {0}` outer and `m − u ∈ B`, `1 ≤ u < m − q`: `x − u (mod m) ∈ F`. -/
theorem F4a {x u : ℤ} (hx : inF q m A x) (hxq : x < q) (ho : outer q m A B x)
    (hu : m - u ∈ B) (hu1 : 1 ≤ u) (hu2 : u < m - q) : inF q m A ((x - u) % m) := by
  have := hx.1
  have := h.F2_outer hx ho hu (by omega) (by omega) (by omega)
  rwa [show x + (m - u) = (x - u) + m * 1 by ring, Int.add_mul_emod_self_left] at this

/-- **(F4)** (b): `m − u ∈ F` outer, `1 ≤ u < m − q`, `y ∈ B`, `0 < y < q`: `y − u (mod m) ∈ F`. -/
theorem F4b {u y : ℤ} (hu : inF q m A (m - u)) (ho : outer q m A B (m - u)) (hu1 : 1 ≤ u)
    (hu2 : u < m - q) (hy : y ∈ B) (hy0 : 0 < y) (hyq : y < q) : inF q m A ((y - u) % m) := by
  have := h.F2_outer hu ho hy (by omega) (by omega) (by omega)
  rwa [show m - u + y = (y - u) + m * 1 by ring, Int.add_mul_emod_self_left] at this

/-- **(F4)** (c): `m − u ∈ F` inner, `m − v ∈ B`, `u, v ≥ 1`, `u + v < m − q`: `m − (u + v) ∈ F`. -/
theorem F4c {u v : ℤ} (hu : inF q m A (m - u)) (hin : ¬ outer q m A B (m - u)) (hu1 : 1 ≤ u)
    (hv : m - v ∈ B) (hv1 : 1 ≤ v) (huv : u + v < m - q) : inF q m A (m - (u + v)) := by
  have := h.hq1; have := h.hq2
  have := h.F2_inner hu (by omega) hin hv (by omega) (Or.inr (by omega))
  rwa [show m - u + (m - v) = (m - (u + v)) + m * 1 by ring, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by have := h.hq1; omega) (by omega)] at this

end LQ

end BridgePlan.Finite
