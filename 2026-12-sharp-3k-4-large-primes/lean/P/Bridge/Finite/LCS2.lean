import P.Bridge.Finite.LCS1

/-!
# Critical splitting: the data, aperiodicity, elementary pairs

`CS`: the data of `CritSplitHyp` (a critical splitting `A' = P₁ + P₂`). `A'` is aperiodic (a period
would make `D' = A' + B'` periodic, but `D'` misses exactly `w`). An elementary pair of type (II) makes
`A'` a progression of difference `d`; if `gcd(d, l) > 1`, a coset height; otherwise `B'` is a
progression of difference `d` too and positions give a height. Types (I), (III), (IV) are excluded by
sizes.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The data of a critical splitting. -/
structure CS (l m a b p q w : ℤ) (A B P1 P2 : Finset ℤ) : Prop where
  n3 : N3 l m a b p q w A B
  h1 : P1 ⊆ resid A l
  h2 : P2 ⊆ resid A l
  h01 : (0 : ℤ) ∈ P1
  h02 : (0 : ℤ) ∈ P2
  c1 : 2 ≤ P1.card
  c2 : 2 ≤ P2.card
  hsum : resid (P1 + P2) l = resid A l
  hcard : (P1.card : ℤ) + P2.card = (resid A l).card + 1

namespace CS

variable {l m a b p q w : ℤ} {A B P1 P2 : Finset ℤ} (h : CS l m a b p q w A B P1 P2)
include h

theorem sizes : 25 ≤ l ∧ ((resid A l).card : ℤ) = a - 1 ∧ ((resid B l).card : ℤ) = b ∧
    l = a + b - 1 ∧ 13 ≤ a ∧ a ≤ b := by
  refine ⟨h.n3.lpos, h.n3.nb.card_A', h.n3.nb.card_B', ?_, h.n3.nb.lq.ld.ha, h.n3.nb.lq.ld.hab⟩
  have := h.n3.nb.hl; have := h.n3.nb.lq.ld.hm; omega

/-- `A'` is aperiodic. -/
theorem aper : Aper l (resid A l) := by
  obtain ⟨hl, -⟩ := h.sizes
  intro g hg0 hgl
  by_contra hc
  push Not at hc
  have hw0 := h.n3.hw0; have hwl := h.n3.hwl
  set s := (w - g) % l
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hs1 : s < l := Int.emod_lt_of_pos _ (by omega)
  have hsw : s ≠ w := by
    intro e
    have : (w - g) % l = w % l := by rw [Int.emod_eq_of_lt hw0 hwl]; exact e
    have := Int.ModEq.dvd this.symm
    rw [show w - g - w = -g by ring, dvd_neg] at this
    have := Int.le_of_dvd hg0 this; omega
  obtain ⟨t, ht, et⟩ := mem_resid.1 (h.n3.Dall hs0 hs1 hsw)
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
  obtain ⟨x'', hx'', ex⟩ := mem_resid.1 (hc (x % l) (mem_resid.2 ⟨x, hx, rfl⟩))
  apply h.n3.hw
  refine mem_resid.2 ⟨x'' + y, add_mem_add hx'' hy, ?_⟩
  have e1 : x'' ≡ x % l + g [ZMOD l] := ex
  have e2 : x % l + g ≡ x + g [ZMOD l] := (Int.mod_modEq x l).add_right g
  have e3 : x + y ≡ w - g [ZMOD l] := et
  have e4 : x'' + y ≡ w [ZMOD l] := by
    have h4 := (e1.trans e2).add_right y
    rw [show x + g + y = (x + y) + g by ring] at h4
    have h5 := h4.trans (e3.add_right g)
    rwa [show w - g + g = w by ring] at h5
  calc (x'' + y) % l = w % l := e4
    _ = w := Int.emod_eq_of_lt hw0 hwl

/-- Progressions: `A'` is a progression of difference `d` of length `|A'|`. -/
theorem ap_A {g g' d : ℤ} (hP1 : P1 = (range P1.card).image (fun i : ℕ => (g + i * d) % l))
    (hP2 : P2 = (range P2.card).image (fun j : ℕ => (g' + j * d) % l)) :
    (∀ x ∈ resid A l, ∃ s : ℕ, (s : ℤ) < (resid A l).card ∧ x = (g + g' + s * d) % l) ∧
    (∀ s : ℕ, (s : ℤ) < (resid A l).card → (g + g' + s * d) % l ∈ resid A l) := by
  have hc := h.hcard
  constructor
  · intro x hx
    rw [← h.hsum] at hx
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
    rw [hP1] at hu; rw [hP2] at hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    rw [mem_range] at hi hj
    refine ⟨i + j, by push_cast; omega, ?_⟩
    rw [← Int.add_emod]; push_cast; ring_nf
  · intro s hs
    rw [← h.hsum]
    set i := min s (P1.card - 1)
    have hi : i < P1.card := by have := h.c1; omega
    have hj : s - i < P2.card := by have := h.c2; omega
    have hu : (g + i * d) % l ∈ P1 := by
      rw [hP1]; exact mem_image.2 ⟨i, mem_range.2 hi, rfl⟩
    have hv : (g' + ((s - i : ℕ) : ℤ) * d) % l ∈ P2 := by
      rw [hP2]; exact mem_image.2 ⟨s - i, mem_range.2 hj, rfl⟩
    refine mem_resid.2 ⟨_, add_mem_add hu hv, ?_⟩
    rw [← Int.add_emod]
    congr 1
    have : ((s - i : ℕ) : ℤ) = s - i := by push_cast [Nat.cast_sub (show i ≤ s by omega)]; ring
    rw [this]; ring

/-- An elementary pair is impossible. -/
theorem not_elem (hE : ElemPair l P1 P2) : False := by
  obtain ⟨hl, hA, hB, hlab, ha, hab⟩ := h.sizes
  have hc := h.hcard
  have hc1 := h.c1; have hc2 := h.c2
  rcases hE with h1 | h1 | ⟨g, g', d, hP1, hP2, -⟩ | h1 | ⟨h1, -⟩
  · omega
  · omega
  · obtain ⟨hAel, hAin⟩ := h.ap_A hP1 hP2
    set G := g + g'
    set K := ((resid A l).card : ℤ)
    have hlpos : 0 < l := by omega
    have hAb : ∀ x ∈ resid A l, 0 ≤ x ∧ x < l := fun x hx => resid_bd hlpos hx
    have hBb : ∀ x ∈ resid B l, 0 ≤ x ∧ x < l := fun x hx => resid_bd hlpos hx
    have h0A : (0 : ℤ) ∈ resid A l := mem_resid.2 ⟨0, h.n3.nb.lq.ld.h0A, by simp⟩
    have h0B : (0 : ℤ) ∈ resid B l := mem_resid.2 ⟨0, h.n3.nb.lq.ld.h0B, by simp⟩
    by_cases hg : Int.gcd d l = 1
    · -- generator: positions
      set xe := (G + (K.toNat - 1 : ℕ) * d) % l
      have hK1 : 1 ≤ K.toNat := by omega
      have hendA : ∀ e ∈ cends (resid A l) l d, e = xe := by
        intro e he
        obtain ⟨he1, he2⟩ := mem_filter.1 he
        obtain ⟨s, hs, rfl⟩ := hAel e he1
        by_contra hne
        have hs' : (s : ℤ) + 1 < K := by
          by_contra hc'
          apply hne
          have : s = K.toNat - 1 := by omega
          rw [this]
        apply he2
        have := hAin (s + 1) (by push_cast; omega)
        rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl l), ← Int.add_emod]
        convert this using 2; push_cast; ring
      have hwf := h.n3.wf
      have hw0 := h.n3.hw0; have hwl := h.n3.hwl
      set ye := (w - xe - d) % l
      have hendB : ∀ e ∈ cends (resid B l) l d, e = ye := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
        have hyb := hBb y hy1
        set z := (y + d) % l
        have hz0 : 0 ≤ z := Int.emod_nonneg _ (by omega)
        have hz1 : z < l := Int.emod_lt_of_pos _ hlpos
        have hzA : (w - z) % l ∈ resid A l := by
          by_contra hc'; exact hy2 ((hwf.2.2 z hz0 hz1).2 hc')
        have hyA : (w - y) % l ∉ resid A l := (hwf.2.2 y hyb.1 hyb.2).1 hy1
        have hx : (w - z) % l ∈ cends (resid A l) l d := by
          refine mem_filter.2 ⟨hzA, ?_⟩
          have : ((w - z) % l + d) % l = (w - y) % l := by
            have e1 : (w - z) % l + d ≡ w - z + d [ZMOD l] := (Int.mod_modEq _ l).add_right d
            have e2 : w - z + d ≡ w - (y + d) + d [ZMOD l] :=
              ((Int.mod_modEq (y + d) l).sub_left w).add_right d
            rw [show w - (y + d) + d = w - y by ring] at e2
            exact e1.trans e2
          rw [this]; exact hyA
        have hxe := hendA _ hx
        have e3 : y ≡ w - xe - d [ZMOD l] := by
          rw [← hxe]
          have e1 : w - (w - z) % l - d ≡ w - (w - z) - d [ZMOD l] :=
            ((Int.mod_modEq (w - z) l).sub_left w).sub_right d
          rw [show w - (w - z) - d = z - d by ring] at e1
          have e2 : z - d ≡ y + d - d [ZMOD l] := (Int.mod_modEq (y + d) l).sub_right d
          rw [show y + d - d = y by ring] at e2
          exact (e1.trans e2).symm
        have : y % l = ye := e3
        rwa [Int.emod_eq_of_lt hyb.1 hyb.2] at this
      set d' := Int.gcdA d l
      have hd' : d * d' ≡ 1 [ZMOD l] := by
        have hb := Int.gcd_eq_gcd_ab d l
        rw [hg] at hb
        show (d * d') % l = 1 % l
        rw [show d * d' = 1 + l * (-(Int.gcdB d l)) by push_cast at hb; linarith,
          Int.add_mul_emod_self_left]
      exact h.n3.noRes' (pos_res hlpos hd' (fun x hx => ap_index hlpos hAb hg hd' hendA hx)
        (fun y hy => ap_index hlpos hBb hg hd' hendB hy) (by omega) (by omega) hAb)
    · -- not a generator: a coset height
      set g0 : ℤ := (Int.gcd d l : ℤ)
      have hg0d : g0 ∣ d := Int.gcd_dvd_left d l
      have hg0l : g0 ∣ l := Int.gcd_dvd_right d l
      have hg0 : 2 ≤ g0 := by
        have h1 : Int.gcd d l ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
        have : (Int.gcd d l : ℤ) ≠ 1 := by exact_mod_cast hg
        omega
      have hcls : ∀ x ∈ resid A l, x % g0 = G % g0 := by
        intro x hx
        obtain ⟨s, -, rfl⟩ := hAel x hx
        rw [Int.emod_emod_of_dvd _ hg0l]
        obtain ⟨u, hu⟩ := hg0d
        rw [hu, show G + (s : ℤ) * (g0 * u) = G + g0 * (s * u) by ring, Int.add_mul_emod_self_left]
      have hG : G % g0 = 0 := by rw [← hcls 0 h0A]; simp
      have hA0 : ∀ x ∈ resid A l, x % g0 = 0 := fun x hx => by rw [hcls x hx, hG]
      by_cases hB0 : ∀ y ∈ resid B l, y % g0 = 0
      · exact h.n3.gen_cls hg0 hg0l hA0 hB0
      · push Not at hB0
        obtain ⟨y, hy, hy0⟩ := hB0
        exact h.n3.noRes' (coset_res hg0l hA0 ⟨y, hy, 0, h0B, by simpa using hy0⟩)
  · rw [h.hsum] at h1; omega
  · rw [h.hsum] at h1; omega

end CS

end BridgePlan.Finite
