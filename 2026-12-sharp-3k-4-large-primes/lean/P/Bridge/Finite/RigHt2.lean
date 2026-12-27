import P.Bridge.Finite.RigHt1

/-!
# RIGID: Theorem `thm:heights`, the core

`heights_core`: for a modular additive height `(F, G)` on `(X, Y)` with `F x ≠ F x'` and
`c = (x − x') / (F x − F x')`, the maps `z ↦ z − c F z` and `w ↦ w − c G w` are constant on `X` and
on `Y` (w4.tex l.476–520: the case `|U| ≥ 2` or `|V| ≥ 2` is contradictory). Otherwise
`heights_UV` makes `U, V` progressions with a common difference `e`, and the index heights
`f'(z) = (z − c F z − u₀)/e`, `g'(w) = (w − c G w − v₀)/e` form an integer additive height that is
nonconstant on `X` but not injective (`f' x = f' x'`), against `prop_rigid`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem PairHyp.card_add_lt {X Y : Finset (ZMod p)} (h : PairHyp X Y) : X.card + Y.card + 1 ≤ p := by
  obtain ⟨h4X, h4Y, hsp, -, -⟩ := h
  have hXn : X.Nonempty := by rw [← card_pos]; omega
  have hYn : Y.Nonempty := by rw [← card_pos]; omega
  have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hXn hYn
  rcases le_total p (X.card + Y.card - 1) with h | h
  · rw [min_eq_left h] at hcd; omega
  · rw [min_eq_right h] at hcd; omega

theorem ModHeight.symm {X Y : Finset (ZMod p)} {F G : ZMod p → ZMod p} (h : ModHeight X Y F G) :
    ModHeight Y X G F := by
  intro y hy y' hy' x hx x' hx' he
  have := h x hx x' hx' y hy y' hy' (by rw [add_comm, he, add_comm])
  rw [add_comm, this, add_comm]

/-- The index of a term of a progression. -/
theorem idx_val {u0 e : ZMod p} (he : e ≠ 0) {k : ℕ} (hk : k < p) :
    ((u0 + (k : ZMod p) * e - u0) * e⁻¹).val = k := by
  rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ he, mul_one, ZMod.val_natCast,
    Nat.mod_eq_of_lt hk]

theorem idx_mul {u0 e : ZMod p} (he : e ≠ 0) (z : ZMod p) :
    (((z - u0) * e⁻¹).val : ZMod p) * e = z - u0 := by
  rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ he, mul_one]

/-- **The core of `thm:heights`.** -/
theorem heights_core (hV : VosperHyp p) (hI : IntDiamHyp) {X Y : Finset (ZMod p)}
    (hXY : PairHyp X Y) {F G : ZMod p → ZMod p} (hFG : ModHeight X Y F G) {x x' : ZMod p}
    (hx : x ∈ X) (hx' : x' ∈ X) (hne : F x ≠ F x') :
    (∀ z ∈ X, z - (x - x') / (F x - F x') * F z = x - (x - x') / (F x - F x') * F x) ∧
      (∀ w ∈ Y, ∀ w' ∈ Y, w - (x - x') / (F x - F x') * G w =
        w' - (x - x') / (F x - F x') * G w') := by
  set c := (x - x') / (F x - F x') with hc
  have hsub : F x - F x' ≠ 0 := sub_ne_zero.2 hne
  have hxx : x - c * F x = x' - c * F x' := by
    rw [hc]; field_simp; ring
  have hxne : x ≠ x' := fun h => hne (by rw [h])
  by_contra hcon
  set X1 := X.image (alphaMap c F) with hX1
  set Y1 := Y.image (alphaMap c G) with hY1
  have memU : ∀ z ∈ X, z - c * F z ∈ X1.image Prod.fst := fun z hz =>
    mem_image.2 ⟨alphaMap c F z, mem_image_of_mem _ hz, rfl⟩
  have memV : ∀ w ∈ Y, w - c * G w ∈ Y1.image Prod.fst := fun w hw =>
    mem_image.2 ⟨alphaMap c G w, mem_image_of_mem _ hw, rfl⟩
  have hUV : 2 ≤ (X1.image Prod.fst).card ∨ 2 ≤ (Y1.image Prod.fst).card := by
    rcases not_and_or.1 hcon with h | h
    · simp only [not_forall] at h
      obtain ⟨z, hz, hzne⟩ := h
      left
      have := card_le_card (show ({z - c * F z, x - c * F x} : Finset (ZMod p)) ⊆ X1.image Prod.fst
        by intro w hw; rcases mem_insert.1 hw with rfl | hw
           · exact memU z hz
           · rw [mem_singleton.1 hw]; exact memU x hx)
      rwa [card_pair hzne] at this
    · simp only [not_forall] at h
      obtain ⟨w, hw, w', hw', hwne⟩ := h
      right
      have := card_le_card (show ({w - c * G w, w' - c * G w'} : Finset (ZMod p)) ⊆
          Y1.image Prod.fst
        by intro v hv; rcases mem_insert.1 hv with rfl | hv
           · exact memV w hw
           · rw [mem_singleton.1 hv]; exact memV w' hw')
      rwa [card_pair hwne] at this
  have hfib2 : ∃ u, 2 ≤ (cfib X1 u).card := by
    refine ⟨x - c * F x, ?_⟩
    have := card_le_card (show ({F x, F x'} : Finset (ZMod p)) ⊆ cfib X1 (x - c * F x) by
      intro w hw
      rw [mem_cfib, hX1, mem_image]
      rcases mem_insert.1 hw with rfl | hw
      · exact ⟨x, hx, rfl⟩
      · rw [mem_singleton.1 hw]; exact ⟨x', hx', by simp only [alphaMap]; rw [← hxx]⟩)
    rwa [card_pair hne] at this
  obtain ⟨e, u0, v0, he, hm2, hmV, hU, hVe⟩ := heights_UV hV hI hXY hFG c hfib2 hUV
  set m := (X1.image Prod.fst).card with hm
  have hmX : m ≤ X.card := le_trans card_image_le card_image_le
  have hmY : m ≤ Y.card := by
    rw [hmV]; exact le_trans card_image_le card_image_le
  have hlt := hXY.card_add_lt
  -- index heights
  set f' : ZMod p → ℤ := fun z => (((z - c * F z - u0) * e⁻¹).val : ℤ) with hf'
  set g' : ZMod p → ℤ := fun w => (((w - c * G w - v0) * e⁻¹).val : ℤ) with hg'
  have idxU : ∀ z ∈ X, ((z - c * F z - u0) * e⁻¹).val < m := by
    intro z hz
    have := memU z hz
    rw [hU, mem_image] at this
    obtain ⟨k, hk, hke⟩ := this
    rw [mem_range] at hk
    rw [← hke, idx_val he (by omega)]; exact hk
  have idxV : ∀ w ∈ Y, ((w - c * G w - v0) * e⁻¹).val < m := by
    intro w hw
    have := memV w hw
    rw [hVe, mem_image] at this
    obtain ⟨k, hk, hke⟩ := this
    rw [mem_range] at hk
    rw [← hke, idx_val he (by omega)]; exact hk
  have hfg' : IntHeight X Y f' g' := by
    intro z hz z' hz' w hw w' hw' hsum
    have hh := hFG z hz z' hz' w hw w' hw' hsum
    simp only [hf', hg']
    have e1 := idx_mul he (z - c * F z) (u0 := u0)
    have e2 := idx_mul he (z' - c * F z') (u0 := u0)
    have e3 := idx_mul he (w - c * G w) (u0 := v0)
    have e4 := idx_mul he (w' - c * G w') (u0 := v0)
    have hcast : ((((z - c * F z - u0) * e⁻¹).val + ((w - c * G w - v0) * e⁻¹).val : ℕ) : ZMod p) =
        ((((z' - c * F z' - u0) * e⁻¹).val + ((w' - c * G w' - v0) * e⁻¹).val : ℕ) : ZMod p) := by
      apply mul_right_cancel₀ he
      push_cast
      rw [add_mul, add_mul, e1, e2, e3, e4]
      linear_combination hsum - c * hh
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at hcast
    · exact_mod_cast hcast
    · have := idxU z' hz'; have := idxV w' hw'; omega
    · have := idxU z hz; have := idxV w hw; omega
  -- `f'` is nonconstant and not injective
  have hval : ∀ k : ℕ, k < m → ∃ z ∈ X, f' z = k := by
    intro k hk
    have : u0 + (k : ZMod p) * e ∈ X1.image Prod.fst := by
      rw [hU]; exact mem_image.2 ⟨k, mem_range.2 hk, rfl⟩
    obtain ⟨q, hq, hqe⟩ := mem_image.1 this
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
    refine ⟨z, hz, ?_⟩
    simp only [hf']
    have : z - c * F z = u0 + (k : ZMod p) * e := hqe
    rw [this, idx_val he (by omega)]
  obtain ⟨z0, hz0, hf0⟩ := hval 0 (by omega)
  obtain ⟨z1, hz1, hf1⟩ := hval 1 (by omega)
  rcases prop_rigid hV hI hXY hfg' with ⟨hconst, -⟩ | ⟨hinj, -⟩
  · have := hconst z0 hz0 z1 hz1; rw [hf0, hf1] at this; norm_num at this
  · apply hxne
    apply hinj hx hx'
    simp only [hf']
    rw [hxx]

end BridgePlan.Finite
