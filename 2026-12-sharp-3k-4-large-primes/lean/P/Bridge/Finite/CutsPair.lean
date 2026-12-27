import P.Bridge.Finite.E3Cut
import P.Bridge.Finite.Triangle

/-!
# Lemma `lem:uneqcuts`, last step: a pair `(W₁, W₂)` with `W₁ + W₂ ⊆ A`

`cuts_pair`: `A ⊆ [0, m)` with `|A| = a ≥ 11` and more than three runs in every step `1 ≤ d ≤ m`
(so at most `a − 4` pairs of any one difference), and `W₁ + W₂ ⊆ A` with `|W₁|, |W₂| ≥ 2` and
`|W₁| + |W₂| ≥ a − 1`, is impossible (w4.tex, proof of `lem:uneqcuts`, last sentence; the argument of the
last paragraph of the proof of `lem:thlast`): a side of size two gives `a − 3` pairs of one difference; a
side of size three gives the closure property and `a ≤ 10` (Lemma `lem:triangle`); two sides of size at
least four give a progression of `a − 2` terms in `A` (Lemma `lem:integer`, the named input `IntegerAP`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Cuts

set_option linter.unusedSectionVars false

/-- `t mod m` for `−m ≤ t < 2m`. -/
theorem emod_spec {m t : ℤ} (_hm : 0 < m) (h1 : -m ≤ t) (h2 : t < 2 * m) :
    (0 ≤ t ∧ t < m ∧ t % m = t) ∨ (m ≤ t ∧ t % m = t - m) ∨ (t < 0 ∧ t % m = t + m) := by
  rcases lt_or_ge t 0 with h | h
  · right; right
    refine ⟨h, ?_⟩
    rw [show t = (t + m) + m * (-1) by ring, Int.add_mul_emod_self_left]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring
  rcases lt_or_ge t m with h' | h'
  · left; exact ⟨h, h', Int.emod_eq_of_lt h h'⟩
  · right; left
    refine ⟨h', ?_⟩
    rw [show t = (t - m) + m * 1 by ring, Int.add_mul_emod_self_left]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring

variable {A : Finset ℤ} {a m : ℤ}

/-- At most `a − 4` pairs of one difference `1 ≤ e ≤ m`. -/
theorem pairs_le (hc : (A.card : ℤ) = a) (hrun : ∀ d, 1 ≤ d → d ≤ m → 3 < zruns A d)
    {e : ℤ} (Z : Finset ℤ) (h1 : 1 ≤ e) (h2 : e ≤ m) (hZ : Z ⊆ A) (hZe : ∀ z ∈ Z, z + e ∈ A) :
    (Z.card : ℤ) ≤ a - 4 := by
  have hc' : (A.card : ℤ) = (a - 1) + 1 := by omega
  have := zpairs_card_le hc' (hrun e h1 h2)
  have := card_le_card (show Z ⊆ zpairs A e from fun z hz => mem_filter.2 ⟨hZ hz, hZe z hz⟩)
  omega

/-- A difference of two elements of `A ⊆ [0, m)` is less than `m`. -/
theorem diff_lt (hb : ∀ x ∈ A, 0 ≤ x ∧ x < m) {x e : ℤ} (hx : x ∈ A) (hxe : x + e ∈ A) : e < m := by
  have := hb x hx; have := hb _ hxe; omega

/-- A side with three elements `s < t < v`. -/
theorem side_three (hc : (A.card : ℤ) = a) (ha : 11 ≤ a) (hb : ∀ x ∈ A, 0 ≤ x ∧ x < m)
    (hrun : ∀ d, 1 ≤ d → d ≤ m → 3 < zruns A d) {W1 : Finset ℤ} {s t v : ℤ} (hst : s < t)
    (htv : t < v) (hsub : W1 + {s, t, v} ⊆ A) (hsz : a - 4 ≤ W1.card) : False := by
  have hW1 : W1.Nonempty := card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hW1
  have mem : ∀ x ∈ W1, ∀ w, w = s ∨ w = t ∨ w = v → x + w ∈ A := by
    intro x hx w hw
    refine hsub (add_mem_add hx ?_)
    rcases hw with rfl | rfl | rfl <;> simp
  set u := t - s
  set v' := v - s
  set W := W1.image (· + s) with hW
  have hWc : W.card = W1.card := card_image_of_injective _ (add_left_injective _)
  have hWA : ∀ x ∈ W, x ∈ A ∧ x + u ∈ A ∧ x + v' ∈ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    refine ⟨mem y hy s (by tauto), ?_, ?_⟩
    · rw [show y + s + u = y + t by ring]; exact mem y hy t (by tauto)
    · rw [show y + s + v' = y + v by ring]; exact mem y hy v (by tauto)
  have hx0s := hWA (x0 + s) (mem_image.2 ⟨x0, hx0, rfl⟩)
  have hum : u ≤ m := (diff_lt hb hx0s.1 hx0s.2.1).le
  have hvm : v' ≤ m := (diff_lt hb hx0s.1 hx0s.2.2).le
  have hvum : v' - u ≤ m := by
    have e : x0 + s + u + (v' - u) ∈ A := by
      rw [show x0 + s + u + (v' - u) = x0 + s + v' by ring]; exact hx0s.2.2
    have := diff_lt (e := v' - u) hb hx0s.2.1 e
    omega
  have hP1 : zpairs A u = W := by
    symm; apply eq_of_subset_of_card_le
    · intro x hx; exact mem_filter.2 ⟨(hWA x hx).1, (hWA x hx).2.1⟩
    · have := pairs_le hc hrun (zpairs A u) (by omega) hum (filter_subset _ _)
        (fun z hz => (mem_filter.1 hz).2)
      omega
  have hP2 : zpairs A v' = W := by
    symm; apply eq_of_subset_of_card_le
    · intro x hx; exact mem_filter.2 ⟨(hWA x hx).1, (hWA x hx).2.2⟩
    · have := pairs_le hc hrun (zpairs A v') (by omega) hvm (filter_subset _ _)
        (fun z hz => (mem_filter.1 hz).2)
      omega
  have hP3 : zpairs A (v' - u) = W.image (· + u) := by
    symm; apply eq_of_subset_of_card_le
    · intro w hw; obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
      exact mem_filter.2 ⟨(hWA x hx).2.1,
        by rw [show x + u + (v' - u) = x + v' by ring]; exact (hWA x hx).2.2⟩
    · rw [card_image_of_injective _ (add_left_injective _)]
      have := pairs_le hc hrun (zpairs A (v' - u)) (by omega) hvum (filter_subset _ _)
        (fun z hz => (mem_filter.1 hz).2)
      omega
  have hcl : TriClosed A u v' := by
    constructor
    · intro x hx hxu
      have : x ∈ zpairs A u := mem_filter.2 ⟨hx, hxu⟩
      rw [hP1] at this; exact (hWA x this).2.2
    · intro x hx hxv
      have : x ∈ zpairs A v' := mem_filter.2 ⟨hx, hxv⟩
      rw [hP2] at this; exact (hWA x this).2.1
    · intro x hxu hxv
      have : x + u ∈ zpairs A (v' - u) :=
        mem_filter.2 ⟨hxu, by rw [show x + u + (v' - u) = x + v' by ring]; exact hxv⟩
      rw [hP3] at this
      obtain ⟨x', hx', e⟩ := mem_image.1 this
      rw [show x = x' by linarith]; exact (hWA x' hx').1
  have hz := card_zpairs_add_zends A u
  rw [hP1] at hz
  have hzk : zends A u ≤ 4 := by omega
  have := two_card_le u v' (by omega) (by omega) 4 A hcl hzk
  omega

/-- A side with two or three elements. -/
theorem side_small (hc : (A.card : ℤ) = a) (ha : 11 ≤ a) (hb : ∀ x ∈ A, 0 ≤ x ∧ x < m)
    (hrun : ∀ d, 1 ≤ d → d ≤ m → 3 < zruns A d) {W1 W2 : Finset ℤ}
    (h2 : W2.card = 2 ∨ W2.card = 3) (hsub : W1 + W2 ⊆ A) (hsz : a - 1 ≤ W1.card + W2.card) :
    False := by
  rcases h2 with h2 | h2
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    -- `s < t`
    obtain ⟨s, t, hst, hW⟩ : ∃ s t, s < t ∧ ({x, y} : Finset ℤ) = {s, t} := by
      rcases lt_or_gt_of_ne hxy with e | e
      · exact ⟨x, y, e, rfl⟩
      · exact ⟨y, x, e, pair_comm _ _⟩
    rw [hW] at hsub
    rw [h2] at hsz
    have hW1 : W1.Nonempty := card_pos.1 (by omega)
    obtain ⟨x0, hx0⟩ := hW1
    have ms : ∀ z ∈ W1, z + s ∈ A := fun z hz => hsub (add_mem_add hz (by simp))
    have mt : ∀ z ∈ W1, z + t ∈ A := fun z hz => hsub (add_mem_add hz (by simp))
    have hlt := diff_lt (e := t - s) hb (ms x0 hx0)
      (by rw [show x0 + s + (t - s) = x0 + t by ring]; exact mt x0 hx0)
    have := pairs_le hc hrun (W1.image (· + s)) (e := t - s) (by omega) hlt.le
      (fun z hz => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; exact ms y hy)
      (fun z hz => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        rw [show y + s + (t - s) = y + t by ring]; exact mt y hy)
    rw [card_image_of_injective _ (add_left_injective _)] at this
    omega
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 h2
    rw [h2] at hsz
    have hsz' : a - 4 ≤ W1.card := by omega
    have go : ∀ s t v : ℤ, s < t → t < v → ({x, y, z} : Finset ℤ) = {s, t, v} → False := by
      intro s t v h1 h2 e
      rw [e] at hsub
      exact side_three hc ha hb hrun h1 h2 hsub hsz'
    have perm : ∀ s t v : ℤ, ({s, t, v} : Finset ℤ) = {s, v, t} ∧ ({s, t, v} : Finset ℤ) = {t, s, v} ∧
        ({s, t, v} : Finset ℤ) = {t, v, s} ∧ ({s, t, v} : Finset ℤ) = {v, s, t} ∧
        ({s, t, v} : Finset ℤ) = {v, t, s} := by
      intro s t v
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext w; simp only [mem_insert, mem_singleton]; tauto)
    rcases lt_or_gt_of_ne hxy with e1 | e1 <;> rcases lt_or_gt_of_ne hxz with e2 | e2 <;>
      rcases lt_or_gt_of_ne hyz with e3 | e3
    · exact go x y z e1 e3 rfl
    · exact go x z y e2 e3 (perm x y z).1
    · omega
    · exact go z x y e2 e1 (perm x y z).2.2.2.1
    · exact go y x z e1 e2 (perm x y z).2.1
    · omega
    · exact go y z x e3 e2 (perm x y z).2.2.1
    · exact go z y x e3 e1 (perm x y z).2.2.2.2

/-- **The last step of `lem:uneqcuts`.** -/
theorem cuts_pair (hAP : IntegerAP) (hc : (A.card : ℤ) = a) (ha : 11 ≤ a)
    (hb : ∀ x ∈ A, 0 ≤ x ∧ x < m) (hrun : ∀ d, 1 ≤ d → d ≤ m → 3 < zruns A d)
    {W1 W2 : Finset ℤ} (h1 : 2 ≤ W1.card) (h2 : 2 ≤ W2.card) (hsub : W1 + W2 ⊆ A)
    (hsz : a - 1 ≤ W1.card + W2.card) : False := by
  classical
  by_cases hs2 : W2.card ≤ 3
  · exact side_small hc ha hb hrun (by omega) hsub hsz
  by_cases hs1 : W1.card ≤ 3
  · exact side_small hc ha hb hrun (W1 := W2) (W2 := W1) (by omega) (by rwa [add_comm]) (by omega)
  push Not at hs1 hs2
  have hXSc : ((W1 + W2).card : ℤ) ≤ a := by have := card_le_card hsub; omega
  have hXne : W1.Nonempty := card_pos.1 (by omega)
  have hSne : W2.Nonempty := card_pos.1 (by omega)
  obtain ⟨c, e, he, hAPc⟩ := hAP W1 W2 hXne hSne (by
    split_ifs with htr
    · obtain ⟨t, ht⟩ := htr
      have : W2.card = W1.card := by rw [ht, card_image_of_injective _ (add_left_injective _)]
      rw [min_eq_left (by omega)]; omega
    · rcases le_total (W1.card : ℤ) W2.card with e | e
      · rw [min_eq_left e]; omega
      · rw [min_eq_right e]; omega)
  set n := W1.card + W2.card
  have hAPW : ∀ i : ℕ, i + 1 < n → c + i * e ∈ A := fun i hi => hsub (hAPc i hi)
  have he_m : e ≤ m := by
    have e0 := hAPW 0 (by omega)
    have e1 := hAPW 1 (by omega)
    push_cast at e0 e1
    have := diff_lt (e := e) hb e0 (by simpa using e1)
    omega
  have hc2 := pairs_le hc hrun ((range (n - 2)).image (fun i : ℕ => c + i * e)) he he_m
    (by intro w hw; obtain ⟨i, hi, rfl⟩ := mem_image.1 hw; rw [mem_range] at hi
        exact hAPW i (by omega))
    (by intro w hw; obtain ⟨i, hi, rfl⟩ := mem_image.1 hw; rw [mem_range] at hi
        have := hAPW (i + 1) (by omega); push_cast at this ⊢
        rwa [show c + (i + 1) * e = c + i * e + e by ring] at this)
  rw [card_image_of_injective _ (fun i j hij => by
    have : (i : ℤ) * e = j * e := by linarith
    exact_mod_cast mul_right_cancel₀ he.ne' this), card_range] at hc2
  have : (n : ℤ) ≥ a - 1 := by simp only [n]; push_cast; omega
  omega

end Cuts

end BridgePlan.Finite
