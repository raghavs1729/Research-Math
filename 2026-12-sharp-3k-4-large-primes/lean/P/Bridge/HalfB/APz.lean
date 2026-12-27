import P.Bridge.HalfB.IntAP

/-!
# Block `HalfB`: arithmetic progressions of integers (helpers for Lemma w8b-pair (c))

`ap r g n = {r, r + g, …, r + (n − 1)g}`.
* `ap_add`: `ap 0 g a + ap r g b = ap r g (a + b − 1)` (`a, b ≥ 1`).
* `ap_step_eq`: two equal progressions with at least two terms have the same step (`g, g' > 0`).
* `ap_of_common`: `IntAP.common_step` in the form `A = ap (min A) d |A|`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.APz

/-- `{r + g j : j < n}`. -/
def ap (r g : ℤ) (n : ℕ) : Finset ℤ := (range n).image (fun j : ℕ => r + g * j)

theorem mem_ap {r g : ℤ} {n : ℕ} {x : ℤ} : x ∈ ap r g n ↔ ∃ j : ℕ, j < n ∧ x = r + g * j := by
  simp only [ap, mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem card_ap {r g : ℤ} (hg : 0 < g) (n : ℕ) : (ap r g n).card = n := by
  unfold ap
  rw [card_image_of_injective _ (fun a b h => by
    have : g * (a : ℤ) = g * b := by linarith
    exact_mod_cast mul_left_cancel₀ hg.ne' this), card_range]

theorem ap_add {g r : ℤ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ap 0 g a + ap r g b = ap r g (a + b - 1) := by
  ext x
  simp only [mem_add, mem_ap]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, _, ⟨j', hj', rfl⟩, rfl⟩
    exact ⟨j + j', by omega, by push_cast; ring⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨_, ⟨min k (a - 1), by omega, rfl⟩, _, ⟨k - min k (a - 1), by omega, rfl⟩, ?_⟩
    have : ((min k (a - 1) : ℕ) : ℤ) + ((k - min k (a - 1) : ℕ) : ℤ) = k := by
      have : min k (a - 1) ≤ k := min_le_left _ _
      push_cast [Nat.cast_sub this]; ring
    linear_combination g * this

theorem ap_step_eq {r r' g g' : ℤ} {n : ℕ} (hg : 0 < g) (hg' : 0 < g') (hn : 2 ≤ n)
    (h : ap r g n = ap r' g' n) : g = g' := by
  have h0 : r ∈ ap r' g' n := h ▸ mem_ap.2 ⟨0, by omega, by simp⟩
  have h0' : r' ∈ ap r g n := h.symm ▸ mem_ap.2 ⟨0, by omega, by simp⟩
  obtain ⟨i, -, hi⟩ := mem_ap.1 h0
  obtain ⟨i', -, hi'⟩ := mem_ap.1 h0'
  have hr : r = r' := by
    have : g' * (i : ℤ) + g * (i' : ℤ) = 0 := by linarith
    have : g' * (i : ℤ) = 0 := by nlinarith [show (0 : ℤ) ≤ i by positivity, show (0 : ℤ) ≤ i' by positivity]
    have : (i : ℤ) = 0 := by rcases mul_eq_zero.1 this with h | h <;> [omega; exact h]
    linarith
  subst hr
  have h1 : r + g ∈ ap r g' n := h ▸ mem_ap.2 ⟨1, by omega, by simp⟩
  have h1' : r + g' ∈ ap r g n := h.symm ▸ mem_ap.2 ⟨1, by omega, by simp⟩
  obtain ⟨k, -, hk⟩ := mem_ap.1 h1
  obtain ⟨k', -, hk'⟩ := mem_ap.1 h1'
  have e1 : g = g' * k := by linarith
  have e2 : g' = g * k' := by linarith
  have hk1 : (1 : ℤ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at e1; omega
    · exact_mod_cast h0
  have hk1' : (1 : ℤ) ≤ k' := by
    rcases Nat.eq_zero_or_pos k' with h0 | h0
    · subst h0; simp at e2; omega
    · exact_mod_cast h0
  nlinarith

/-- `IntAP.common_step` with `ap`. -/
theorem ap_of_common (A B : Finset ℤ) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hs : (A + B).card + 1 ≤ A.card + B.card) :
    ∃ d : ℤ, 0 < d ∧ ∃ a b : ℤ, A = ap a d A.card ∧ B = ap b d B.card := by
  obtain ⟨d, hd, h1, h2⟩ := IntAP.common_step A B hA hB hs
  exact ⟨d, hd, _, _, h1, h2⟩

/-- A progression with least element `0`. -/
theorem ap_zero {H : Finset ℤ} {a d : ℤ} (hd : 0 < d) (hH : H = ap a d H.card) (h0 : (0 : ℤ) ∈ H)
    (hnn : ∀ w ∈ H, 0 ≤ w) : H = ap 0 d H.card := by
  have ha : a ∈ H := by rw [hH]; exact mem_ap.2 ⟨0, by have := card_pos.2 ⟨_, h0⟩; omega, by simp⟩
  have ha0 := hnn a ha
  rw [hH] at h0
  obtain ⟨j, -, hj⟩ := mem_ap.1 h0
  have : a = 0 := by nlinarith [show (0 : ℤ) ≤ j by positivity]
  rw [this] at hH; exact hH

/-- Membership in `ap 0 g n`. -/
theorem mem_ap0 {g : ℤ} (hg : 0 < g) {n : ℕ} {v : ℤ} :
    v ∈ ap 0 g n ↔ 0 ≤ v ∧ g ∣ v ∧ v ≤ g * ((n : ℤ) - 1) := by
  rw [mem_ap]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨by positivity, ⟨j, by ring⟩, ?_⟩
    have : (j : ℤ) ≤ n - 1 := by omega
    nlinarith
  · rintro ⟨h0, ⟨k, rfl⟩, h1⟩
    have hk0 : 0 ≤ k := by
      by_contra hn; push Not at hn; nlinarith
    have hk1 : k ≤ (n : ℤ) - 1 := by
      by_contra hn; push Not at hn; nlinarith
    exact ⟨k.toNat, by omega, by rw [Int.toNat_of_nonneg hk0]; ring⟩

end BridgePlan.HalfB.APz
