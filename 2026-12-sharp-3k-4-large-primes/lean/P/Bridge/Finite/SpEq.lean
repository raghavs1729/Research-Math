import P.Bridge.Finite.SpData
import P.Bridge.Finite.LPQ6
import P.Bridge.Finite.W4bNoHeight
import P.Bridge.Finite.LQL5
import P.Bridge.Finite.LTS4

/-!
# SPLIT, equal diameters (w4.tex l.1036–1095), via Prop Q

With `l = m` and `a ≤ b`: `P = A mod m`, `Q = B mod m` have `a − 1`, `b − 1` elements, every class of
`Λ = P ∪ Q` has two representatives in `T = A + B` and `0` has three, so `|D| + β ≤ a + b + r − |Λ|`.
This is hypothesis (b) of Prop Q (`propQ_proof`, proved) with `κ = R − 1`; (a) `|Λ| ≥ R` and (c)
`|D| ≤ m − 2` hold unless `P = Q`, i.e. `A = B`, i.e. `X = Y` of size `R`, excluded by the first
correction. Prop Q gives a height modulo a divisor of `m`, excluded by rigidity (`lemmaNoHeight`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- Generation modulo `m` from `gcd(A ∪ B) = 1`. -/
theorem gen_of_gcd {A B : Finset ℤ} {m : ℤ} (hg : (A ∪ B).gcd id = 1) :
    (insert m (resid A m ∪ resid B m)).gcd id = 1 := by
  set g := (insert m (resid A m ∪ resid B m)).gcd id with hgdef
  have hgm : g ∣ m := gcd_dvd (mem_insert_self _ _)
  have hdiv : g ∣ (A ∪ B).gcd id := by
    apply Finset.dvd_gcd
    intro x hx
    have hr : g ∣ x % m := by
      apply gcd_dvd
      refine mem_insert_of_mem ?_
      rcases mem_union.1 hx with hx | hx
      · exact mem_union_left _ (mem_resid.2 ⟨x, hx, rfl⟩)
      · exact mem_union_right _ (mem_resid.2 ⟨x, hx, rfl⟩)
    simp only [id]
    rw [← Int.emod_add_mul_ediv x m]
    exact dvd_add hr (dvd_mul_of_dvd_left hgm _)
  rw [hg] at hdiv
  have hnn : 0 ≤ g := by
    rw [hgdef]
    have := Finset.normalize_gcd (s := insert m (resid A m ∪ resid B m)) (f := (id : ℤ → ℤ))
    rw [← this, ← Int.abs_eq_normalize]; exact abs_nonneg _
  exact Int.eq_one_of_dvd_one hnn hdiv

/-- Residues of a set in `[0, m]` containing `0` and `m`. -/
theorem card_resid_ends {A : Finset ℤ} {m : ℤ} (hm : 0 < m) (hA : InIcc A m) (h0 : (0 : ℤ) ∈ A)
    (hmA : m ∈ A) : ((resid A m).card : ℤ) = A.card - 1 := by
  have he : resid A m = (A.erase m).image (· % m) := by
    ext s; simp only [mem_resid, mem_image, mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hym : y = m
      · exact ⟨0, ⟨by omega, h0⟩, by rw [hym]; simp⟩
      · exact ⟨y, ⟨hym, hy⟩, rfl⟩
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [he, card_image_of_injOn, card_erase_of_mem hmA]
  · have : 1 ≤ A.card := card_pos.2 ⟨0, h0⟩
    push_cast [Nat.cast_sub this]; ring
  · intro x hx y hy e
    simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
    have bx := hA x hx.1; have by' := hA y hy.1
    simp only at e
    rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e

/-- Equal residues give equal sets (both in `[0, m]` with `0, m`). -/
theorem eq_of_resid_eq {A B : Finset ℤ} {m : ℤ} (hm : 0 < m) (hA : InIcc A m) (hB : InIcc B m)
    (h0A : (0 : ℤ) ∈ A) (hmA : m ∈ A) (h0B : (0 : ℤ) ∈ B) (hmB : m ∈ B)
    (he : resid A m = resid B m) : A = B := by
  have key : ∀ (S S' : Finset ℤ), InIcc S m → InIcc S' m → (0 : ℤ) ∈ S' → m ∈ S' →
      resid S m = resid S' m → S ⊆ S' := by
    intro S S' hS hS' h0 hm' hee x hx
    by_cases hxm : x = m
    · rw [hxm]; exact hm'
    have bx := hS x hx
    have : x % m ∈ resid S' m := by rw [← hee]; exact mem_resid.2 ⟨x, hx, rfl⟩
    obtain ⟨y, hy, ey⟩ := mem_resid.1 this
    have by' := hS' y hy
    rw [Int.emod_eq_of_lt bx.1 (by omega)] at ey
    by_cases hym : y = m
    · rw [hym, Int.emod_self] at ey; rw [← ey]; exact h0
    · rw [Int.emod_eq_of_lt by'.1 (by omega)] at ey; rw [← ey]; exact hy
  exact Subset.antisymm (key A B hA hB h0B hmB he) (key B A hB hA h0A hmA he.symm)

namespace SD

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m : ℤ}

set_option maxHeartbeats 1600000 in
/-- **Equal diameters are impossible** (with `a ≤ b`). -/
theorem eq_false_le (hK : KneserRes) (hKem : KempermanHyp) (h : SD X Y Z A B m m)
    (hab : X.card ≤ Y.card) (hRig : Rigid A B) : False := by
  have hm2 := h.two_m
  have hr1 := h.hr
  have hsz := h.sizes
  have hT := h.T_le
  have hcA := h.cA; have hcB := h.cB
  set r := trioR X Y Z with hr
  have hm : 0 < m := by omega
  set P := resid A m with hP
  set Q := resid B m with hQ
  have hPc : (P.card : ℤ) = X.card - 1 := by
    rw [hP, card_resid_ends hm h.bA h.h0A h.hlA, hcA]
  have hQc : (Q.card : ℤ) = Y.card - 1 := by
    rw [hQ, card_resid_ends hm h.bB h.h0B h.hmB, hcB]
  -- `P = Q` is excluded at size `R`
  have notEq : P = Q → (X.card : ℤ) ≤ r + 3 → False := by
    intro he hXR
    have hAB := eq_of_resid_eq hm h.bA h.bB h.h0A h.hlA h.h0B h.hmB he
    have hXY : X = Y := by rw [← h.hA.1, ← h.hB.1, hAB]
    have hT' : IsTranslate X Y := ⟨0, by rw [hXY]; simp⟩
    have := h.translate_size hT'
    omega
  set Λ := P ∪ Q with hΛ
  have hΛP : (P.card : ℤ) ≤ Λ.card := by exact_mod_cast card_le_card subset_union_left
  have hΛQ : (Q.card : ℤ) ≤ Λ.card := by exact_mod_cast card_le_card subset_union_right
  have hΛeq : ∀ S ⊆ Λ, (S.card : ℤ) = Λ.card → S = Λ := fun S hS hc =>
    eq_of_subset_of_card_le hS (by omega)
  -- (a)
  have ha : r + 3 ≤ (Λ.card : ℤ) := by
    by_contra hc
    apply notEq _ (by omega)
    rw [hΛeq P subset_union_left (by omega), hΛeq Q subset_union_right (by omega)]
  -- the count
  have hΛD : Λ ⊆ resid (A + B) m := by
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
      exact mem_resid.2 ⟨x + 0, add_mem_add hx h.h0B, by simp⟩
    · obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
      exact mem_resid.2 ⟨0 + y, add_mem_add h.h0A hy, by simp⟩
  have two : ∀ s ∈ Λ, 2 ≤ (fib (A + B) m s).card := by
    intro s hs
    obtain ⟨u, hu, w, hw, hne, e1, e2⟩ : ∃ u ∈ A + B, ∃ w ∈ A + B, u ≠ w ∧ u % m = s ∧ w % m = s := by
      rcases mem_union.1 hs with hs | hs
      · obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
        exact ⟨x + 0, add_mem_add hx h.h0B, x + m, add_mem_add hx h.hmB, by omega, by simp,
          by simp⟩
      · obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
        exact ⟨0 + y, add_mem_add h.h0A hy, m + y, add_mem_add h.hlA hy, by omega, by simp,
          by simp⟩
    have := card_le_card (show ({u, w} : Finset ℤ) ⊆ fib (A + B) m s by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      unfold fib; rw [mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨hu, e1⟩
      · exact ⟨hw, e2⟩)
    rwa [card_pair hne] at this
  have h0Λ : (0 : ℤ) ∈ Λ := mem_union_left _ (mem_resid.2 ⟨0, h.h0A, by simp⟩)
  have three : ∀ s ∈ ({0} : Finset ℤ), 3 ≤ (fib (A + B) m s).card := by
    intro s hs
    rw [mem_singleton.1 hs]
    have := card_le_card (show ({0, m, m + m} : Finset ℤ) ⊆ fib (A + B) m 0 by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      unfold fib; rw [mem_filter]
      rcases hz with rfl | rfl | rfl
      · exact ⟨by simpa using add_mem_add h.h0A h.h0B, by simp⟩
      · exact ⟨by simpa using add_mem_add h.hlA h.h0B, by simp⟩
      · exact ⟨add_mem_add h.hlA h.hmB, by simp⟩)
    rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
    exact this
  have hcnt := card_ge_fibers (A + B) m Λ {0} hΛD two (singleton_subset_iff.2 h0Λ) three
  simp only [card_singleton, Nat.cast_one] at hcnt
  have hβ := betaR_nonneg' (A + B) m Λ
  -- (c)
  have hc : ((resid (A + B) m).card : ℤ) ≤ m - 2 := by
    by_contra hcon
    apply notEq _ (by omega)
    rw [hΛeq P subset_union_left (by omega), hΛeq Q subset_union_right (by omega)]
  obtain ⟨k, hkm, hH⟩ := propQ_proof hK hKem (quotLemma_proof hK) (twoSing_proof hK) m A B (r + 2)
    (by omega) (mem_resid.2 ⟨0, h.h0A, by simp⟩) (mem_resid.2 ⟨0, h.h0B, by simp⟩)
    (by have : (2 : ℤ) ≤ P.card := by omega
        exact_mod_cast this)
    (by have : (2 : ℤ) ≤ Q.card := by omega
        exact_mod_cast this)
    (gen_of_gcd h.hgcd) (by show r + 2 ≤ (P.card : ℤ); omega)
    (by show r + 2 ≤ (Q.card : ℤ); omega) (by show r + 2 + 1 ≤ (Λ.card : ℤ); omega)
    (by show ((resid (A + B) m).card : ℤ) + betaR (A + B) m Λ ≤
          P.card + Q.card - 1 - (Λ.card - (r + 2) - 1)
        omega) hc
  exact lemmaNoHeight m A B k hm h.h0A h.hlA hkm hRig hH

end SD

end BridgePlan.Finite
