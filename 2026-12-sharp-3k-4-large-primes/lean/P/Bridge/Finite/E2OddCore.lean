import P.Bridge.Finite.E2Refl

/-!
# Lemma E2, Step 3 (`q` odd), the core contradiction

After `m − 1` is inner: `W ∩ (q, m] = [α, m]`, `2α = q + 1 + m`. With `g` the least integer of `[0, q]`
outside `W` and `k` the least point of `W` above `g`: `2k < q` is impossible (facts (i)–(v) of Lemma E1,
Step 4(c), "word for word", and the final count `|S| = (q+1)/2`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E2P

variable {m α q : ℤ} {W : Finset ℤ} (h : E2P m α q W)
include h

/-- Reflection on `[0, q]` for `q` odd. -/
theorem srefl_odd (hodd : q % 2 = 1) {s : ℤ} (h0 : 0 ≤ s) (hs : s ≤ q) : s ∈ W ↔ q - s ∉ W := by
  have hq2 := h.q2
  have := h.refl_odd hodd s
  rwa [inR_lt h0 (by omega), inR_lt (by omega) (by omega)] at this

theorem odd_core (hodd : q % 2 = 1) (hαq : q < α) (hα2 : 2 * α = q + 1 + m)
    (hup : ∀ t, α ≤ t → t ≤ m → t ∈ W) (g k : ℤ) (hg2 : 2 ≤ g) (hgk : g < k) (hkq : 2 * k < q)
    (hlow : ∀ t, 0 ≤ t → t ≤ g - 1 → t ∈ W) (hgap : ∀ s, g ≤ s → s ≤ k - 1 → s ∉ W)
    (hk : k ∈ W) : False := by
  have hq2 := h.q2; have hm := h.hm; have hα := h.α2
  set hh := m - α with hhdef
  have hm' : m = q + 2 * hh + 1 := by omega
  have hsr := fun {s : ℤ} (h0 : 0 ≤ s) (hs : s ≤ q) => h.srefl_odd hodd h0 hs
  -- (i)
  have t_low : ∀ t, 0 ≤ t → t ≤ 2 * g - 2 → t ∈ W.erase α + W := by
    intro t h0 h1
    have := h.sum_mem (hlow (min t (g - 1)) (by omega) (by omega))
      (hlow (t - min t (g - 1)) (by omega) (by omega)) (by omega)
    rwa [show min t (g - 1) + (t - min t (g - 1)) = t by ring] at this
  have hk1 : k - 1 + m ∈ W.erase α + W := by
    have := h.sum_mem hk h.hm1 (by omega)
    rwa [show k + (m - 1) = k - 1 + m by ring] at this
  have hk1' : k - 1 ∉ W.erase α + W := fun h' =>
    (h.hole1 (k - 1) (by omega) (by omega) (hgap _ (by omega) le_rfl) (by omega)).1 h' hk1
  have hk2g : 2 * g ≤ k := by
    by_contra hc; exact hk1' (t_low _ (by omega) (by omega))
  have t_up : ∀ r, g ≤ r → r ≤ 2 * g - 2 → r + m ∉ W.erase α + W := fun r h1 h2 =>
    (h.hole1 r (by omega) (by omega) (hgap r h1 (by omega)) (by omega)).1 (t_low r (by omega) h2)
  -- (ii)
  have hk3 : 2 * g + hh - 1 ≤ k := by
    by_contra hc
    have hw := hup (2 * g - 2 + m - k) (by omega) (by omega)
    have := h.sum_mem hk hw (by omega)
    rw [show k + (2 * g - 2 + m - k) = 2 * g - 2 + m by ring] at this
    exact t_up (2 * g - 2) (by omega) le_rfl this
  -- (iii)
  have hiii : ∀ t, 2 * g + 2 * hh + 1 ≤ t → t ≤ k + 2 * g + 2 * hh - 2 → t ≤ q → t ∉ W := by
    intro t h1 h2 h3 ht
    set τ := t - 2 * hh - 1
    set s := min (k - 1) (τ - g)
    have hs1 : g ≤ s := by omega
    have hs2 : s ≤ k - 1 := by omega
    have hsW := hgap s hs1 hs2
    have hqs : q - s ∈ W := by
      by_contra hc; exact hsW ((hsr (s := s) (by omega) (by omega)).2 hc)
    have := h.sum_mem ht hqs (by omega)
    rw [show t + (q - s) = (τ - s) + m by omega] at this
    exact t_up (τ - s) (by omega) (by omega) this
  -- (iv)
  have hqk : q - k ∉ W := (hsr (s := k) (by omega) (by omega)).1 hk
  have hqk1 : q - k + 1 ∈ W := by
    have h' := hgap (k - 1) (by omega) le_rfl
    by_contra hc
    exact h' ((hsr (s := k - 1) (by omega) (by omega)).2
      (by rwa [show q - (k - 1) = q - k + 1 by ring]))
  have hiv : q - k ∉ W.erase α + W := by
    intro h'
    have h2 := (h.hole1 (q - k) (by omega) (by omega) hqk (by omega)).1 h'
    apply h2
    have := h.sum_mem hqk1 h.hm1 (by omega)
    rwa [show q - k + 1 + (m - 1) = q - k + m by ring] at this
  -- (v)
  have hv : ∀ w, ((0 ≤ w ∧ w ≤ g - 1) ∨ w = k) → k + w ∈ W := by
    intro w hw
    have hwW : w ∈ W := by
      rcases hw with hw | rfl
      · exact hlow w hw.1 hw.2
      · exact hk
    have hn := (h.hole_rule hiv hwW).2 (by omega)
    have := (hsr (s := q - k - w) (by omega) (by omega)).not.1 hn
    push Not at this
    rwa [show q - (q - k - w) = k + w by ring] at this
  have hkup : k ≤ g + 2 * hh + 1 := by
    by_contra hc
    set t := max k (2 * g + 2 * hh + 1)
    have := hv (t - k) (.inl ⟨by omega, by omega⟩)
    rw [show k + (t - k) = t by ring] at this
    exact hiii t (by omega) (by omega) (by omega) this
  have h2k := hv k (.inr rfl)
  by_cases hg3 : 3 ≤ g
  · exact hiii (k + k) (by omega) (by omega) (by omega) h2k
  have hg : g = 2 := by omega
  subst hg
  by_cases hk22 : k ≤ 2 * hh + 2
  · exact hiii (k + k) (by omega) (by omega) (by omega) h2k
  have hkv : k = 2 * hh + 3 := by omega
  -- the last case
  have h2T : (2 : ℤ) ∈ W.erase α + W := by
    have := h.sum_mem h.h1 h.h1 (by omega); norm_num at this; exact this
  have hm2 : 2 + m ∉ W.erase α + W :=
    (h.hole1 2 (by omega) (by omega) (hgap 2 le_rfl (by omega)) (by omega)).1 h2T
  have hstep : ∀ w ∈ W, k ≤ w → w ≤ q → w - k ∈ W := by
    intro w hw h1 h2
    have hn := (h.hole_rule hm2 hw).2 (by omega)
    have := (h.refl_odd hodd (2 + m - w)).not.1 (by rwa [inR_lt (by omega) (by omega)])
    push Not at this
    rwa [show q - (2 + m - w) = w - k by omega, inR_lt (by omega) (by omega)] at this
  have hmod : ∀ n : ℕ, ∀ w ∈ W, w ≤ q → w ≤ n → w % k = 0 ∨ w % k = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw h1 h2
      have hw0 := (h.mem_le hw).1
      by_cases hwk : w < k
      · by_cases hw2 : 2 ≤ w
        · exact absurd hw (hgap w hw2 (by omega))
        · interval_cases w <;> simp [Int.emod_eq_of_lt, show (1 : ℤ) < k by omega]
      · have := ih (w - k).toNat (by omega) (w - k) (hstep w hw (by omega) h1) (by omega) (by omega)
        rwa [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod] at this
  -- counting: `2|S| = q + 1`
  set S := W.filter (· ≤ q) with hS
  have hcS : 2 * (S.card : ℤ) = q + 1 := by
    have hU : Icc 0 q = S ∪ S.image (q - ·) := by
      ext s; simp only [mem_Icc, mem_union, mem_image, hS, mem_filter]
      constructor
      · rintro ⟨h0, h1⟩
        by_cases hsW : s ∈ W
        · left; exact ⟨hsW, h1⟩
        · right; refine ⟨q - s, ⟨?_, by omega⟩, by ring⟩
          by_contra hc; exact hsW ((hsr h0 h1).2 hc)
      · rintro (⟨hw, h1⟩ | ⟨t, ⟨ht, h1⟩, rfl⟩)
        · exact ⟨(h.mem_le hw).1, h1⟩
        · exact ⟨by omega, by have := (h.mem_le ht).1; omega⟩
    have hD : Disjoint S (S.image (q - ·)) := by
      rw [disjoint_left]; intro s hs hs'
      obtain ⟨t, ht, e⟩ := mem_image.1 hs'
      rw [hS, mem_filter] at hs ht
      have := (hsr (h.mem_le ht.1).1 ht.2).1 ht.1
      rw [e] at this; exact this hs.1
    have := card_union_of_disjoint hD
    rw [← hU, card_image_of_injective _ (fun a b e => by simpa using e), Int.card_Icc] at this
    omega
  have hup' := card_le_of_mod01 S k (q - 1) (by omega) (by omega) (by
    intro w hw; rw [hS, mem_filter] at hw
    refine ⟨(h.mem_le hw.1).1, ?_, hmod w.toNat w hw.1 hw.2 (by omega)⟩
    rcases lt_or_eq_of_le hw.2 with e | e
    · omega
    · exact absurd (e ▸ hw.1) h.q_notin)
  have hk5 : 5 ≤ k := by omega
  have a1 := Int.mul_ediv_self_le (show k ≠ 0 by omega) (x := q - 1)
  have a2 := Int.mul_ediv_self_le (show k ≠ 0 by omega) (x := q - 1 - 1)
  have b1 := Int.ediv_nonneg (show 0 ≤ q - 1 by omega) (show 0 ≤ k by omega)
  have b2 := Int.ediv_nonneg (show 0 ≤ q - 1 - 1 by omega) (show 0 ≤ k by omega)
  have c1 : 5 * ((q - 1) / k) ≤ k * ((q - 1) / k) := by nlinarith
  have c2 : 5 * ((q - 1 - 1) / k) ≤ k * ((q - 1 - 1) / k) := by nlinarith
  omega

end E2P

end BridgePlan.Finite
