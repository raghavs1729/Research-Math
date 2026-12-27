import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ENDPOINT exterior: the parity dichotomy at one end (ENDPOINT l.57–63, replacing X3–X6)

Abstract setting of one exterior end, pair `(Y, Z)`, third side `X`: `Y` and the reflected `Z̃ = Q − Z`
are disjoint in `[0, Q]` with at most `σ` common holes `H`; the translates `Z̃ + u`, `u ∈ U` (`U` the
deficits of `X` at the opposite end, `0 ∈ U`) avoid `Y`; `Y` and `U` satisfy the count (2).

**Dichotomy.** If `Z̃` has a point `z₀ ≤ N₀`, then every `u ∈ U` through `M` is even
(`M ≥ 100 N₀`, `N₀ ≥ 100 (D + σ + 10)`). Proof: `A = Z̃ ∩ [0, M]`, `B = U ∩ [0, M]`; `A + B ⊆ Z̃ ∪ H`
through `2M`, so `|A + B| ≤ |A| + |B| + r` with `2r ≤ N₀ + 3D + 4σ` (counts (2) and `z₀ + B ⊆ A ∪ H`).
The integer `3k − 4` theorem (hypothesis `hG3`, the body of `IntThreeKStmt`) gives a common difference
`d`: `d = 1` puts `A` in an interval of length `|A| + r`, leaving too few points of `Y` there;
`d ≥ 3` leaves `B` too small; so `d = 2` and `0 ∈ B` makes `B` even.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

-- ===== ParityDichotomy =====

/-- A set of integers in `[0, M]` inside one progression of difference `d` has `d (|B| − 1) ≤ M`. -/
theorem ap_card_le {B : Finset ℤ} {d b₀ M : ℤ} (hd : 1 ≤ d) (hM0 : 0 ≤ M) (hB : ∀ y ∈ B, 0 ≤ y ∧ y ≤ M)
    (hap : ∀ y ∈ B, ∃ k, y = b₀ + d * k) : d * ((B.card : ℤ) - 1) ≤ M := by
  rcases B.eq_empty_or_nonempty with h | ⟨y₀, hy₀⟩
  · subst h; simp only [card_empty, Nat.cast_zero, zero_sub, mul_neg, mul_one]
    linarith
  have hsub : B.image (fun y => y / d) ⊆ Icc 0 (M / d) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have := hB y hy
    rw [mem_Icc]
    exact ⟨Int.ediv_nonneg this.1 (by omega), Int.ediv_le_ediv (by omega) this.2⟩
  have hinj : Set.InjOn (fun y => y / d) B := by
    intro y hy y' hy' h
    simp only at h
    obtain ⟨k, rfl⟩ := hap y hy
    obtain ⟨k', rfl⟩ := hap y' hy'
    have e1 := Int.emod_add_mul_ediv (b₀ + d * k) d
    have e2 := Int.emod_add_mul_ediv (b₀ + d * k') d
    have r1 := Int.emod_nonneg (b₀ + d * k) (by omega : d ≠ 0)
    have r2 := Int.emod_nonneg (b₀ + d * k') (by omega : d ≠ 0)
    have r3 := Int.emod_lt_of_pos (b₀ + d * k) (by omega : 0 < d)
    have r4 := Int.emod_lt_of_pos (b₀ + d * k') (by omega : 0 < d)
    rw [h] at e1
    have hdiff : d * (k - k') = (b₀ + d * k) % d - (b₀ + d * k') % d := by linarith
    rcases lt_trichotomy k k' with hk | hk | hk
    · have : d * (k - k') ≤ -d := by nlinarith
      linarith
    · rw [hk]
    · have : d ≤ d * (k - k') := by nlinarith
      linarith
  have h1 := card_le_card hsub
  rw [card_image_of_injOn hinj, Int.card_Icc] at h1
  have h2 : ((B.card : ℕ) : ℤ) ≤ M / d + 1 := by
    have : ((M / d + 1 - 0).toNat : ℤ) = M / d + 1 := by
      rw [Int.toNat_of_nonneg (by have := Int.ediv_nonneg hM0 (by omega : (0 : ℤ) ≤ d); omega)]; ring
    rw [← this]; exact_mod_cast h1
  have h3 := Int.mul_ediv_self_le (x := M) (k := d) (by omega)
  have : d * ((B.card : ℤ) - 1) ≤ d * (M / d) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by omega)
  linarith

/-- Two disjoint sets of nonnegative integers have at most `n + 1` points through `n`. -/
theorem disj_count_le (Y Z : Finset ℤ) (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Z, 0 ≤ z) (hd : ∀ y ∈ Y, y ∉ Z)
    {n : ℤ} (hn : 0 ≤ n) : ((Y.filter (· ≤ n)).card : ℤ) + (Z.filter (· ≤ n)).card ≤ n + 1 := by
  have hsub : Y.filter (· ≤ n) ∪ Z.filter (· ≤ n) ⊆ Icc 0 n := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · have := mem_filter.1 h; exact mem_Icc.2 ⟨hY x this.1, this.2⟩
    · have := mem_filter.1 h; exact mem_Icc.2 ⟨hZ x this.1, this.2⟩
  have hdisj : Disjoint (Y.filter (· ≤ n)) (Z.filter (· ≤ n)) := by
    rw [disjoint_left]; intro x h1 h2; exact hd x (mem_filter.1 h1).1 (mem_filter.1 h2).1
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, Int.card_Icc] at this
  have h' : ((n + 1 - 0).toNat : ℤ) = n + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
  have : (((Y.filter (· ≤ n)).card + (Z.filter (· ≤ n)).card : ℕ) : ℤ) ≤ ((n + 1 - 0).toNat : ℤ) := by
    exact_mod_cast this
  push_cast at this; linarith

/-- The common holes of two disjoint sets in `[0, Q]`. -/
theorem holes_card {Q : ℤ} (Y Zt : Finset ℤ) (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Zt, 0 ≤ z ∧ z ≤ Q)
    (hd : ∀ y ∈ Y, y ∉ Zt) (hQ : 0 ≤ Q) :
    (((Icc 0 Q).filter (fun x => x ∉ Y ∧ x ∉ Zt)).card : ℤ) + (Y.filter (· ≤ Q)).card + Zt.card = Q + 1 := by
  classical
  have h1 := card_filter_add_card_filter_not (s := Icc 0 Q) (fun x => x ∈ Y ∨ x ∈ Zt)
  have h2 : (Icc 0 Q).filter (fun x => x ∈ Y ∨ x ∈ Zt) = Y.filter (· ≤ Q) ∪ Zt := by
    ext x; simp only [mem_filter, mem_Icc, mem_union]
    constructor
    · rintro ⟨⟨h0, hq⟩, h | h⟩
      · exact Or.inl ⟨h, hq⟩
      · exact Or.inr h
    · rintro (⟨h, hq⟩ | h)
      · exact ⟨⟨hY x h, hq⟩, Or.inl h⟩
      · exact ⟨hZ x h, Or.inr h⟩
  have h3 : (Icc 0 Q).filter (fun x => ¬ (x ∈ Y ∨ x ∈ Zt)) = (Icc 0 Q).filter (fun x => x ∉ Y ∧ x ∉ Zt) := by
    apply filter_congr; intro x _; exact not_or
  have hdisj : Disjoint (Y.filter (· ≤ Q)) Zt := by
    rw [disjoint_left]; intro x h1 h2; exact hd x (mem_filter.1 h1).1 h2
  rw [h2, h3, card_union_of_disjoint hdisj, Int.card_Icc] at h1
  have h' : ((Q + 1 - 0).toNat : ℤ) = Q + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
  have : (((Y.filter (· ≤ Q)).card + Zt.card + ((Icc 0 Q).filter (fun x => x ∉ Y ∧ x ∉ Zt)).card : ℕ) : ℤ) =
      ((Q + 1 - 0).toNat : ℤ) := by exact_mod_cast h1
  push_cast at this; linarith

/-- **The parity dichotomy at one end.** -/
theorem parity_of_near
    (hG3 : ∀ (A B : Finset ℤ), A.Nonempty → B.Nonempty → ∀ r : ℤ, ((A + B).card : ℤ) = A.card + B.card + r →
      r ≤ min (A.card : ℤ) B.card - 4 →
      ∃ d : ℤ, 1 ≤ d ∧ ∃ a₀ b₀ : ℤ, (∀ x ∈ A, ∃ k, 0 ≤ k ∧ k ≤ A.card + r ∧ x = a₀ + d * k) ∧
        (∀ y ∈ B, ∃ k, 0 ≤ k ∧ k ≤ B.card + r ∧ y = b₀ + d * k))
    {Y Zt U : Finset ℤ} {Q M N₀ σ D : ℤ}
    (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Zt, 0 ≤ z) (hU : ∀ u ∈ U, 0 ≤ u) (hU0 : (0 : ℤ) ∈ U)
    (hdisj : ∀ y ∈ Y, y ∉ Zt)
    (hH : (((Icc 0 Q).filter (fun x => x ∉ Y ∧ x ∉ Zt)).card : ℤ) ≤ σ)
    (htr : ∀ z ∈ Zt, ∀ u ∈ U, z + u ≤ Q → z + u ∉ Y)
    (hcY : ∀ n, 0 ≤ n → n ≤ 2 * M → n + 1 - D ≤ 2 * ((Y.filter (· ≤ n)).card : ℤ))
    (hcU : ∀ n, 0 ≤ n → n ≤ M → n + 1 - D ≤ 2 * ((U.filter (· ≤ n)).card : ℤ))
    (hσ : 0 ≤ σ) (hD : 0 ≤ D) (hN : 100 * (D + σ + 10) ≤ N₀) (hM : 100 * N₀ ≤ M) (hQ : 2 * M ≤ Q)
    {z₀ : ℤ} (hz : z₀ ∈ Zt) (hz₀ : z₀ ≤ N₀) :
    ∀ u ∈ U, u ≤ M → 2 ∣ u := by
  classical
  set H := (Icc 0 Q).filter (fun x => x ∉ Y ∧ x ∉ Zt) with hHdef
  set A := Zt.filter (· ≤ M) with hA
  set B := U.filter (· ≤ M) with hB
  have hz0 := hZ z₀ hz
  -- (1) the sumset
  have hsum : A + B ⊆ Zt.filter (· ≤ 2 * M) ∪ H := by
    intro s hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
    have hx' := mem_filter.1 hx; have hy' := mem_filter.1 hy
    have h0 := hZ x hx'.1; have h1 := hU y hy'.1
    have hnY := htr x hx'.1 y hy'.1 (by linarith)
    by_cases hZ' : x + y ∈ Zt
    · exact mem_union_left _ (mem_filter.2 ⟨hZ', by linarith⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 ⟨by linarith, by linarith⟩, hnY, hZ'⟩)
  have c1 : ((A + B).card : ℤ) ≤ (Zt.filter (· ≤ 2 * M)).card + σ := by
    have := (card_le_card hsum).trans (card_union_le _ _)
    have : ((A + B).card : ℤ) ≤ (Zt.filter (· ≤ 2 * M)).card + H.card := by exact_mod_cast this
    linarith
  -- (2) upper counts of `Z̃`
  have u2M := disj_count_le Y Zt hY hZ hdisj (n := 2 * M) (by linarith)
  have uM := disj_count_le Y Zt hY hZ hdisj (n := M) (by linarith)
  have y2M := hcY (2 * M) (by linarith) le_rfl
  have yM := hcY M (by linarith) (by linarith)
  -- (3) lower count of `A`
  have hsub3 : (U.filter (· ≤ M - z₀)).image (fun u => z₀ + u) ⊆ A ∪ H := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
    have hu' := mem_filter.1 hu
    have h1 := hU u hu'.1
    have hnY := htr z₀ hz u hu'.1 (by linarith)
    by_cases hZ' : z₀ + u ∈ Zt
    · exact mem_union_left _ (mem_filter.2 ⟨hZ', by linarith⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 ⟨by linarith, by linarith⟩, hnY, hZ'⟩)
  have c3 : ((U.filter (· ≤ M - z₀)).card : ℤ) ≤ A.card + σ := by
    have := (card_le_card hsub3).trans (card_union_le _ _)
    rw [card_image_of_injective _ (fun a b h => by simpa using h)] at this
    have : ((U.filter (· ≤ M - z₀)).card : ℤ) ≤ A.card + H.card := by exact_mod_cast this
    linarith
  have uMz := hcU (M - z₀) (by linarith) (by linarith)
  have bM := hcU M (by linarith) le_rfl
  -- nonemptiness and the defect
  have hAne : A.Nonempty := ⟨z₀, mem_filter.2 ⟨hz, by linarith⟩⟩
  have hBne : B.Nonempty := ⟨0, mem_filter.2 ⟨hU0, by linarith⟩⟩
  set r := ((A + B).card : ℤ) - A.card - B.card with hr
  have hrle : 2 * r ≤ N₀ + 3 * D + 4 * σ := by
    have : (A.card : ℤ) = (Zt.filter (· ≤ M)).card := rfl
    have : (B.card : ℤ) = (U.filter (· ≤ M)).card := rfl
    linarith
  have hrmin : r ≤ min (A.card : ℤ) B.card - 4 := by
    rw [le_sub_iff_add_le, le_min_iff]
    constructor
    · linarith
    · have : (B.card : ℤ) = (U.filter (· ≤ M)).card := rfl
      linarith
  obtain ⟨d, hd1, a₀, b₀, hAap, hBap⟩ := hG3 A B hAne hBne r (by rw [hr]; ring) hrmin
  -- `B` lies in `[0, M]`
  have hBr : ∀ y ∈ B, 0 ≤ y ∧ y ≤ M := fun y hy => ⟨hU y (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩
  rcases lt_trichotomy d 2 with hd | hd | hd
  · -- `d = 1`: `A` in a short interval
    exfalso
    have hd1' : d = 1 := by omega
    subst hd1'
    set n := a₀ + A.card + r with hn
    have hAn : ∀ x ∈ A, x ≤ n := by
      intro x hx
      obtain ⟨k, -, hk, rfl⟩ := hAap x hx
      linarith
    have ha₀ : a₀ ≤ z₀ := by
      obtain ⟨k, hk, -, hk'⟩ := hAap z₀ (mem_filter.2 ⟨hz, by linarith⟩)
      linarith
    have hn0 : 0 ≤ n := hAn z₀ (mem_filter.2 ⟨hz, by linarith⟩) |>.trans' hz0
    have hAsub : A ⊆ Zt.filter (· ≤ n) := by
      intro x hx; exact mem_filter.2 ⟨(mem_filter.1 hx).1, hAn x hx⟩
    have hAc := card_le_card hAsub
    have un := disj_count_le Y Zt hY hZ hdisj hn0
    have hAc' : (A.card : ℤ) ≤ (Zt.filter (· ≤ n)).card := by exact_mod_cast hAc
    have hAM : (A.card : ℤ) = (Zt.filter (· ≤ M)).card := rfl
    have hnM : n ≤ 2 * M := by linarith
    have yn := hcY n hn0 hnM
    linarith
  · -- `d = 2`: `B` is even
    subst hd
    intro u hu huM
    obtain ⟨k, -, -, hk⟩ := hBap u (mem_filter.2 ⟨hu, huM⟩)
    obtain ⟨k', -, -, hk'⟩ := hBap 0 (mem_filter.2 ⟨hU0, by linarith⟩)
    exact ⟨k - k', by linarith⟩
  · -- `d ≥ 3`: `B` too small
    exfalso
    have h := ap_card_le (by omega) (by linarith) hBr (fun y hy => by obtain ⟨k, -, -, hk⟩ := hBap y hy; exact ⟨k, hk⟩)
    have hB1 : (1 : ℤ) ≤ B.card := by exact_mod_cast card_pos.2 hBne
    have : 3 * ((B.card : ℤ) - 1) ≤ d * ((B.card : ℤ) - 1) := by nlinarith
    have : (B.card : ℤ) = (U.filter (· ≤ M)).card := rfl
    linarith

end BridgePlan.HalfA
