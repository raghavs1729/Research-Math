import P.Bridge.Finite.E1Step4

/-!
# Lemma E1, Step 4(c): `q + 1 ∈ T` (w4b.tex, proof of `lem:w4b-E1`)

Then `W ∩ (q, m] = [y, m]` with `2y − 1 = q + m`; with `S = W ∩ [0, q]`, `g` the least integer of
`[0, q]` outside `S` and `k` the least point of `S` above `g`: either `B` has at most three `1`-runs,
or `g < k < x`, which facts (i)–(v) and a final count exclude.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E1N

variable {m x y : ℤ} {W : Finset ℤ} (h : E1N m x y W)
include h

/-- The upper part in case 4(c): `y > q`, `2y = q + 1 + m`, `[y, m] ⊆ W`, nothing of `W` in `(q, y)`. -/
theorem s4c_upper (hx : 2 ≤ x) (hT : 2 * x + 1 ∈ W.erase x + W.erase y) :
    2 * x < y ∧ 2 * y = 2 * x + 1 + m ∧ (∀ t, y ≤ t → t ≤ m → t ∈ W) ∧
      (∀ w ∈ W, 2 * x < w → y ≤ w) := by
  have hx2 := h.x2; obtain ⟨hq1, hq1m⟩ := h.qp1
  have hH : 2 * x + 1 + m ∉ W.erase x + W.erase y :=
    (h.hole1 (2 * x + 1) (by omega) (by omega) hq1 (by omega)).1 hT
  have c1 : ∀ w ∈ W, 2 * x + 1 ≤ w → (w - 1 ∈ W ∨ (w = y ∧ 2 * x + 1 + m = 2 * y)) := by
    intro w hw h1
    have hwb := h.mem_le hw
    rcases h.hole_rule hH hw (by omega) (by omega) with h3 | h3
    · left
      rwa [show 2 * x - (2 * x + 1 + m) + w = w - 1 - m by ring,
        h.inR_iff_add (by omega) (by omega), show w - 1 - m + m = w - 1 by ring] at h3
    · right; exact h3
  have hF : (W.filter (2 * x < ·)).Nonempty := ⟨m, mem_filter.2 ⟨h.hmm, by omega⟩⟩
  set w0 := (W.filter (2 * x < ·)).min' hF with hw0
  have hw0F := min'_mem _ hF
  rw [← hw0, mem_filter] at hw0F
  have hw02 : 2 * x + 1 < w0 := by
    rcases lt_or_eq_of_le (show 2 * x + 1 ≤ w0 by omega) with h' | h'
    · exact h'
    · exact absurd (h' ▸ hw0F.1) hq1
  have hmin : ∀ w ∈ W, 2 * x < w → w0 ≤ w := fun w hw h1 => by
    have := min'_le (W.filter (2 * x < ·)) w (mem_filter.2 ⟨hw, h1⟩); rwa [← hw0] at this
  have hw0y : w0 = y ∧ 2 * x + 1 + m = 2 * y := by
    rcases c1 w0 hw0F.1 (by omega) with h3 | h3
    · have := hmin _ h3 (by omega); omega
    · exact h3
  obtain ⟨rfl, hy2⟩ := hw0y
  refine ⟨hw0F.2, hy2.symm, ?_, hmin⟩
  apply Icc_sub_of_down W m w0 h.hmm
  intro w hw h1 h2
  rcases c1 w hw (by omega) with h3 | h3
  · exact h3
  · omega

/-- Case 4(c) with `g < k < x` is impossible. -/
theorem s4c_core (hx : 2 ≤ x) (hyq : 2 * x < y) (hy2 : 2 * y = 2 * x + 1 + m)
    (hup : ∀ t, y ≤ t → t ≤ m → t ∈ W) (g k : ℤ) (hg2 : 2 ≤ g) (hgk : g < k) (hkx : k < x)
    (hlow : ∀ t, 0 ≤ t → t ≤ g - 1 → t ∈ W) (hgap : ∀ s, g ≤ s → s ≤ k - 1 → s ∉ W)
    (hk : k ∈ W) : False := by
  have hx2 := h.x2; have hm := h.hm
  set hh := m - y with hhdef
  have hm' : m = 2 * x + 2 * hh + 1 := by omega
  -- (i)
  have t_low : ∀ t, 0 ≤ t → t ≤ 2 * g - 2 → t ∈ W.erase x + W.erase y := by
    intro t h0 h1
    have := h.sum_mem (hlow (min t (g - 1)) (by omega) (by omega))
      (hlow (t - min t (g - 1)) (by omega) (by omega)) (by omega)
    rwa [show min t (g - 1) + (t - min t (g - 1)) = t by ring] at this
  have hk1 : k - 1 + m ∈ W.erase x + W.erase y := by
    have := h.sum_mem hk h.hm1 (by omega)
    rwa [show k + (m - 1) = k - 1 + m by ring] at this
  have hk1' : k - 1 ∉ W.erase x + W.erase y := fun h' =>
    (h.hole1 (k - 1) (by omega) (by omega) (hgap _ (by omega) le_rfl) (by omega)).1 h' hk1
  have hk2g : 2 * g ≤ k := by
    by_contra hc; exact hk1' (t_low _ (by omega) (by omega))
  have t_up : ∀ r, g ≤ r → r ≤ 2 * g - 2 → r + m ∉ W.erase x + W.erase y := fun r h1 h2 =>
    (h.hole1 r (by omega) (by omega) (hgap r h1 (by omega)) (by omega)).1 (t_low r (by omega) h2)
  -- (ii)
  have hk3 : 2 * g + hh - 1 ≤ k := by
    by_contra hc
    have hw := hup (2 * g - 2 + m - k) (by omega) (by omega)
    have := h.sum_mem hk hw (by omega)
    rw [show k + (2 * g - 2 + m - k) = 2 * g - 2 + m by ring] at this
    exact t_up (2 * g - 2) (by omega) le_rfl this
  -- (iii)
  have hiii : ∀ t, 2 * g + 2 * hh + 1 ≤ t → t ≤ k + 2 * g + 2 * hh - 2 → t ≤ 2 * x → t ∉ W := by
    intro t h1 h2 h3 ht
    set τ := t - 2 * hh - 1
    set s := min (k - 1) (τ - g)
    have hs1 : g ≤ s := by omega
    have hs2 : s ≤ k - 1 := by omega
    have hsW := hgap s hs1 hs2
    have hqs : 2 * x - s ∈ W := by
      by_contra hc; exact hsW ((h.srefl (s := s) (by omega) (by omega) (by omega)).2 hc)
    have := h.sum_mem ht hqs (by omega)
    rw [show t + (2 * x - s) = (τ - s) + m by omega] at this
    exact t_up (τ - s) (by omega) (by omega) this
  -- (iv)
  have hqk : 2 * x - k ∉ W := (h.srefl (s := k) (by omega) (by omega) (by omega)).1 hk
  have hqk1 : 2 * x - k + 1 ∈ W := by
    have h' := hgap (k - 1) (by omega) le_rfl
    by_contra hc
    exact h' ((h.srefl (s := k - 1) (by omega) (by omega) (by omega)).2
      (by rwa [show 2 * x - (k - 1) = 2 * x - k + 1 by ring]))
  have hiv : 2 * x - k ∉ W.erase x + W.erase y := by
    intro h'
    have h2 := (h.hole1 (2 * x - k) (by omega) (by omega) hqk (by omega)).1 h'
    apply h2
    have := h.sum_mem hqk1 h.hm1 (by omega)
    rwa [show 2 * x - k + 1 + (m - 1) = 2 * x - k + m by ring] at this
  -- (v)
  have hv : ∀ w, ((0 ≤ w ∧ w ≤ g - 1) ∨ w = k) → k + w ∈ W := by
    intro w hw
    have hwW : w ∈ W := by
      rcases hw with hw | rfl
      · exact hlow w hw.1 hw.2
      · exact hk
    rcases h.hole_rule hiv hwW (by omega) (by omega) with h3 | h3
    · rwa [show 2 * x - (2 * x - k) + w = k + w by ring, h.inR_iff (by omega) (by omega)] at h3
    · omega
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
  -- the last case `g = 2`, `k = 2h + 3`
  have h2T : (2 : ℤ) ∈ W.erase x + W.erase y := by
    have := h.sum_mem h.h1 h.h1 (by omega); norm_num at this; exact this
  have hm2 : 2 + m ∉ W.erase x + W.erase y :=
    (h.hole1 2 (by omega) (by omega) (hgap 2 le_rfl (by omega)) (by omega)).1 h2T
  have hstep : ∀ w ∈ W, k ≤ w → w ≤ 2 * x → w - k ∈ W := by
    intro w hw h1 h2
    rcases h.hole_rule (w := w) (by rwa [add_comm 2 m] at hm2) hw (by omega) (by omega) with h3 | h3
    · rwa [show 2 * x - (m + 2) + w = w - k by omega, h.inR_iff (by omega) (by omega)] at h3
    · omega
  have hmod : ∀ n : ℕ, ∀ w ∈ W, w ≤ 2 * x → w ≤ n → w % k = 0 ∨ w % k = 1 := by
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
  -- counting
  set S := W.filter (· ≤ 2 * x) with hS
  have hlowS : 2 * x ≤ 2 * (S.erase x).card := by
    have hsub : (Icc 0 (2 * x)).erase x ⊆ S.erase x ∪ (S.erase x).image (2 * x - ·) := by
      intro s hs
      rw [mem_erase, mem_Icc] at hs
      by_cases hsW : s ∈ W
      · exact mem_union_left _ (mem_erase.2 ⟨hs.1, mem_filter.2 ⟨hsW, hs.2.2⟩⟩)
      · have h' : 2 * x - s ∈ W := by
          by_contra hc; exact hsW ((h.srefl (s := s) hs.2.1 hs.2.2 hs.1).2 hc)
        exact mem_union_right _ (mem_image.2 ⟨2 * x - s, mem_erase.2 ⟨by omega,
          mem_filter.2 ⟨h', by omega⟩⟩, by ring⟩)
    have := card_le_card hsub
    have h2 := card_union_le (S.erase x) ((S.erase x).image (2 * x - ·))
    have h3 := card_image_le (s := S.erase x) (f := (2 * x - ·))
    have h4 : ((Icc 0 (2 * x)).erase x).card = (2 * x).toNat := by
      rw [card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]; omega
    omega
  have hxS : x ∈ S := mem_filter.2 ⟨h.xW, by omega⟩
  have hSc : (S.erase x).card + 1 = S.card := card_erase_add_one hxS
  set Q := 2 * x / k with hQ
  have hupS : S.card ≤ 2 * (Q.toNat + 1) := by
    have hsub : S ⊆ ((range (Q.toNat + 1)) ×ˢ (range 2)).image
        (fun p : ℕ × ℕ => (p.1 : ℤ) * k + p.2) := by
      intro w hw
      rw [mem_filter] at hw
      have hw0 := (h.mem_le hw.1).1
      have hk0 : 0 < k := by omega
      have hdiv : w / k ≤ Q := Int.ediv_le_ediv hk0 hw.2
      have hd0 : 0 ≤ w / k := Int.ediv_nonneg hw0 hk0.le
      rcases hmod w.toNat w hw.1 hw.2 (by omega) with hr | hr
      · refine mem_image.2 ⟨((w / k).toNat, 0), ?_, ?_⟩
        · simp only [mem_product, mem_range]; omega
        · have := Int.emod_add_ediv_mul w k
          simp only [Nat.cast_zero, add_zero]; rw [Int.toNat_of_nonneg hd0]; linarith
      · refine mem_image.2 ⟨((w / k).toNat, 1), ?_, ?_⟩
        · simp only [mem_product, mem_range]; omega
        · have := Int.emod_add_ediv_mul w k
          simp only [Nat.cast_one]; rw [Int.toNat_of_nonneg hd0]; linarith
    have := card_le_card hsub
    rw [card_image_of_injOn] at this
    · simpa [card_product, mul_comm] using this
    · intro p hp p' hp' he
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio] at hp hp'
      have hk0 : 0 < k := by omega
      have e2 : (p.2 : ℤ) = p'.2 := by
        have := congrArg (· % k) he
        simp only at this
        rw [Int.mul_add_emod_self_right, Int.mul_add_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at this
        exact this
      have e1 : (p.1 : ℤ) = p'.1 := by
        have : (p.1 : ℤ) * k = p'.1 * k := by linarith
        exact mul_right_cancel₀ hk0.ne' this
      exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  have hQ0 : 0 ≤ Q := Int.ediv_nonneg (by omega) (by omega)
  have hkQ : k * Q ≤ 2 * x := Int.mul_ediv_self_le (by omega)
  have hk5 : 5 ≤ k := by have := h.y2; omega
  have h5Q : 5 * Q ≤ k * Q := by nlinarith
  omega

end E1N

end BridgePlan.Finite
