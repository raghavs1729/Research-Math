import P.Bridge.Finite.RigHt2

/-!
# RIGID: Theorem `thm:heights` (a), (b) and Corollary `cor:rigid` (finite input 1)

* `modular_affine` (`thm:heights`(b)): a modular additive height is affine with a common slope.
* `int_iso` (`thm:heights`(a)): an integer additive height, nonconstant on one side, is an
  isomorphism of `X + Y` onto `f(X) + g(Y) ⊆ ℤ` (normalize by the gcd of all differences, reduce
  modulo `p`, apply `heights_core`).
* `rigid_modular_proof`, `rigid_rational_proof`: the auxiliary statements `rigid_modular`,
  `rigid_rational` (2.1), from Vosper, the integer `3k − 4` theorem and block B1's
  `no_integer_iso` (Lemma 2.11(ii)), taken as the named hypothesis `NoIntIsoHyp`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- Block B1's `no_integer_iso` (auxiliary statement, Lemma 2.11(ii)) as a named hypothesis. -/
def NoIntIsoHyp : Prop :=
  ∀ A B C : Finset (ZMod p), Extremal A B C → 1 ≤ trioR A B C → ∀ f g : ZMod p → ℤ,
    Set.InjOn f B → Set.InjOn g C →
      ¬ (∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, (x + y = x' + y' ↔ f x + g y = f x' + g y'))

/-- **`thm:heights`(b).** -/
theorem modular_affine (hV : VosperHyp p) (hI : IntDiamHyp) {X Y : Finset (ZMod p)}
    (hXY : PairHyp X Y) {F G : ZMod p → ZMod p} (hFG : ModHeight X Y F G) :
    ∃ l c c' : ZMod p, (∀ x ∈ X, F x = l * x + c) ∧ ∀ y ∈ Y, G y = l * y + c' := by
  have h4X := hXY.1
  have h4Y := hXY.2.1
  obtain ⟨x0, hx0⟩ : X.Nonempty := by rw [← card_pos]; omega
  obtain ⟨y0, hy0⟩ : Y.Nonempty := by rw [← card_pos]; omega
  by_cases hF : ∃ x ∈ X, ∃ x' ∈ X, F x ≠ F x'
  · obtain ⟨x, hx, x', hx', hne⟩ := hF
    obtain ⟨h1, h2⟩ := heights_core hV hI hXY hFG hx hx' hne
    set c := (x - x') / (F x - F x') with hc
    have hcne : c ≠ 0 := by
      rw [hc]
      exact div_ne_zero (sub_ne_zero.2 (fun h => hne (by rw [h])))
        (sub_ne_zero.2 hne)
    refine ⟨c⁻¹, -c⁻¹ * (x - c * F x), -c⁻¹ * (y0 - c * G y0), fun z hz => ?_, fun w hw => ?_⟩
    · have := h1 z hz
      field_simp
      linear_combination -this
    · have := h2 w hw y0 hy0
      field_simp
      linear_combination -this
  · push_neg at hF
    by_cases hG : ∃ y ∈ Y, ∃ y' ∈ Y, G y ≠ G y'
    · exfalso
      obtain ⟨y, hy, y', hy', hne⟩ := hG
      obtain ⟨-, h2⟩ := heights_core hV hI hXY.symm hFG.symm hy hy' hne
      have hall : ∀ z ∈ X, z = x0 := by
        intro z hz
        have := h2 z hz x0 hx0
        rw [hF z hz x0 hx0] at this
        linear_combination this
      have : X ⊆ {x0} := fun z hz => mem_singleton.2 (hall z hz)
      have := card_le_card this
      rw [card_singleton] at this
      omega
    · push_neg at hG
      exact ⟨0, F x0, G y0, fun z hz => by rw [hF z hz x0 hx0]; ring,
        fun w hw => by rw [hG w hw y0 hy0]; ring⟩

/-- From constant first coordinates to an isomorphism. -/
theorem iso_of_const {X Y : Finset (ZMod p)} {f g : ZMod p → ℤ} (hfg : IntHeight X Y f g)
    {D : ℤ} (hD : D ≠ 0) {x0 y0 : ZMod p}
    (hdf : ∀ z ∈ X, f z - f x0 = D * ((f z - f x0) / D))
    (hdg : ∀ w ∈ Y, g w - g y0 = D * ((g w - g y0) / D)) (c : ZMod p)
    (hX : ∀ z ∈ X, ∀ z' ∈ X, z - c * (((f z - f x0) / D : ℤ) : ZMod p) =
      z' - c * (((f z' - f x0) / D : ℤ) : ZMod p))
    (hY : ∀ w ∈ Y, ∀ w' ∈ Y, w - c * (((g w - g y0) / D : ℤ) : ZMod p) =
      w' - c * (((g w' - g y0) / D : ℤ) : ZMod p)) :
    ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, (x + y = x' + y' ↔ f x + g y = f x' + g y') := by
  intro x hx x' hx' y hy y' hy'
  refine ⟨hfg x hx x' hx' y hy y' hy', fun h => ?_⟩
  have h1 : D * ((f x - f x0) / D + (g y - g y0) / D) =
      D * ((f x' - f x0) / D + (g y' - g y0) / D) := by
    rw [mul_add, mul_add, ← hdf x hx, ← hdf x' hx', ← hdg y hy, ← hdg y' hy']; linarith
  have h2 := mul_left_cancel₀ hD h1
  have h3 : (((f x - f x0) / D : ℤ) : ZMod p) + (((g y - g y0) / D : ℤ) : ZMod p) =
      (((f x' - f x0) / D : ℤ) : ZMod p) + (((g y' - g y0) / D : ℤ) : ZMod p) := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod p)) h2
  have := hX x hx x' hx'
  have := hY y hy y' hy'
  linear_combination hX x hx x' hx' + hY y hy y' hy' + c * h3

/-- **`thm:heights`(a).** -/
theorem int_iso (hV : VosperHyp p) (hI : IntDiamHyp) {X Y : Finset (ZMod p)}
    (hXY : PairHyp X Y) {f g : ZMod p → ℤ} (hfg : IntHeight X Y f g)
    (hnc : (∃ x ∈ X, ∃ x' ∈ X, f x ≠ f x') ∨ ∃ y ∈ Y, ∃ y' ∈ Y, g y ≠ g y') :
    ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, (x + y = x' + y' ↔ f x + g y = f x' + g y') := by
  have h4X := hXY.1
  have h4Y := hXY.2.1
  obtain ⟨x0, hx0⟩ : X.Nonempty := by rw [← card_pos]; omega
  obtain ⟨y0, hy0⟩ : Y.Nonempty := by rw [← card_pos]; omega
  set S : Finset ℤ := (X ×ˢ X).image (fun q => f q.1 - f q.2) ∪
    (Y ×ˢ Y).image (fun q => g q.1 - g q.2) with hS
  set D := S.gcd id with hDdef
  have memSX : ∀ z ∈ X, ∀ z' ∈ X, f z - f z' ∈ S := fun z hz z' hz' =>
    mem_union_left _ (mem_image.2 ⟨(z, z'), mem_product.2 ⟨hz, hz'⟩, rfl⟩)
  have memSY : ∀ w ∈ Y, ∀ w' ∈ Y, g w - g w' ∈ S := fun w hw w' hw' =>
    mem_union_right _ (mem_image.2 ⟨(w, w'), mem_product.2 ⟨hw, hw'⟩, rfl⟩)
  have hD : D ≠ 0 := by
    intro h0
    rw [hDdef, Finset.gcd_eq_zero_iff] at h0
    rcases hnc with ⟨x, hx, x', hx', hne⟩ | ⟨y, hy, y', hy', hne⟩
    · exact hne (sub_eq_zero.1 (h0 _ (memSX x hx x' hx')))
    · exact hne (sub_eq_zero.1 (h0 _ (memSY y hy y' hy')))
  have dvdX : ∀ z ∈ X, ∀ z' ∈ X, D ∣ f z - f z' := fun z hz z' hz' => gcd_dvd (memSX z hz z' hz')
  have dvdY : ∀ w ∈ Y, ∀ w' ∈ Y, D ∣ g w - g w' := fun w hw w' hw' => gcd_dvd (memSY w hw w' hw')
  have hdf : ∀ z ∈ X, f z - f x0 = D * ((f z - f x0) / D) := fun z hz =>
    (Int.mul_ediv_cancel' (dvdX z hz x0 hx0)).symm
  have hdg : ∀ w ∈ Y, g w - g y0 = D * ((g w - g y0) / D) := fun w hw =>
    (Int.mul_ediv_cancel' (dvdY w hw y0 hy0)).symm
  set f1 : ZMod p → ℤ := fun z => (f z - f x0) / D with hf1
  set g1 : ZMod p → ℤ := fun w => (g w - g y0) / D with hg1
  have hfg1 : ModHeight X Y (fun z => ((f1 z : ℤ) : ZMod p)) (fun w => ((g1 w : ℤ) : ZMod p)) := by
    intro z hz z' hz' w hw w' hw' hsum
    have h := hfg z hz z' hz' w hw w' hw' hsum
    have h1 : D * (f1 z + g1 w) = D * (f1 z' + g1 w') := by
      simp only [hf1, hg1]
      rw [mul_add, mul_add, ← hdf z hz, ← hdf z' hz', ← hdg w hw, ← hdg w' hw']; linarith
    have h2 := mul_left_cancel₀ hD h1
    have h3 := congrArg (fun t : ℤ => (t : ZMod p)) h2
    simp only [Int.cast_add] at h3
    exact h3
  -- some difference survives modulo `p`
  have hmod : (∃ x ∈ X, ∃ x' ∈ X, ((f1 x : ℤ) : ZMod p) ≠ ((f1 x' : ℤ) : ZMod p)) ∨
      ∃ y ∈ Y, ∃ y' ∈ Y, ((g1 y : ℤ) : ZMod p) ≠ ((g1 y' : ℤ) : ZMod p) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hcX, hcY⟩ := hcon
    have hpD : (p : ℤ) * D ∣ D := by
      apply Finset.dvd_gcd
      intro s hs
      rcases mem_union.1 hs with hs | hs
      · obtain ⟨⟨z, z'⟩, hq, rfl⟩ := mem_image.1 hs
        obtain ⟨hz, hz'⟩ := mem_product.1 hq
        have hp : (p : ℤ) ∣ f1 z - f1 z' := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [hcX z hz z' hz', sub_self]
        have : f z - f z' = D * (f1 z - f1 z') := by
          simp only [hf1]; rw [mul_sub, ← hdf z hz, ← hdf z' hz']; ring
        simp only [id]; rw [this, mul_comm (p : ℤ)]
        exact mul_dvd_mul_left D hp
      · obtain ⟨⟨w, w'⟩, hq, rfl⟩ := mem_image.1 hs
        obtain ⟨hw, hw'⟩ := mem_product.1 hq
        have hp : (p : ℤ) ∣ g1 w - g1 w' := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [hcY w hw w' hw', sub_self]
        have : g w - g w' = D * (g1 w - g1 w') := by
          simp only [hg1]; rw [mul_sub, ← hdg w hw, ← hdg w' hw']; ring
        simp only [id]; rw [this, mul_comm (p : ℤ)]
        exact mul_dvd_mul_left D hp
    obtain ⟨k, hk⟩ := hpD
    have : (p : ℤ) * k = 1 := by
      have : D * ((p : ℤ) * k) = D * 1 := by rw [mul_one]; linarith [hk]
      exact mul_left_cancel₀ hD this
    have hp2 := (Fact.out : p.Prime).two_le
    have : (p : ℤ) ∣ 1 := ⟨k, this.symm⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    omega
  rcases hmod with ⟨x, hx, x', hx', hne⟩ | ⟨y, hy, y', hy', hne⟩
  · obtain ⟨h1, h2⟩ := heights_core hV hI hXY hfg1 hx hx' hne
    exact iso_of_const hfg hD hdf hdg _
      (fun z hz z' hz' => by rw [h1 z hz, h1 z' hz']) h2
  · obtain ⟨h1, h2⟩ := heights_core hV hI hXY.symm hfg1.symm hy hy' hne
    exact iso_of_const hfg hD hdf hdg _ h2
      (fun w hw w' hw' => by rw [h1 w hw, h1 w' hw'])

/-- **2.1(ii), `rigid_modular`.** -/
theorem rigid_modular_proof (hV : VosperHyp p) (hI : IntDiamHyp) {A B C : Finset (ZMod p)}
    (h : Extremal A B C) (hr : 1 ≤ trioR A B C) (f g : ZMod p → ZMod p)
    (hfg : ∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, x + y = x' + y' → f x + g y = f x' + g y') :
    ∃ l c c' : ZMod p, (∀ x ∈ B, f x = l * x + c) ∧ ∀ y ∈ C, g y = l * y + c' :=
  modular_affine hV hI (pairHyp_of h hr) hfg

/-- **2.1(i), `rigid_rational`.** -/
theorem rigid_rational_proof (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C) (f g : ZMod p → ℚ)
    (hfg : ∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, x + y = x' + y' → f x + g y = f x' + g y') :
    (∀ x ∈ B, ∀ x' ∈ B, f x = f x') ∧ (∀ y ∈ C, ∀ y' ∈ C, g y = g y') := by
  by_contra hcon
  set N : ℕ := (∏ x ∈ B, (f x).den) * ∏ y ∈ C, (g y).den with hN'
  have hNpos : (N : ℚ) ≠ 0 := by
    rw [hN']; push_cast
    exact mul_ne_zero (prod_ne_zero_iff.2 (fun x _ => by exact_mod_cast (f x).den_nz))
      (prod_ne_zero_iff.2 (fun y _ => by exact_mod_cast (g y).den_nz))
  have intB : ∀ x ∈ B, ∃ k : ℤ, (N : ℚ) * f x = k := by
    intro x hx
    obtain ⟨M, hM⟩ : (f x).den ∣ N := dvd_mul_of_dvd_left (dvd_prod_of_mem _ hx) _
    refine ⟨M * (f x).num, ?_⟩
    rw [hM]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  have intC : ∀ y ∈ C, ∃ k : ℤ, (N : ℚ) * g y = k := by
    intro y hy
    obtain ⟨M, hM⟩ : (g y).den ∣ N := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hy) _
    refine ⟨M * (g y).num, ?_⟩
    rw [hM]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  set fi : ZMod p → ℤ := fun x => ⌊(N : ℚ) * f x⌋ with hfi
  set gi : ZMod p → ℤ := fun y => ⌊(N : ℚ) * g y⌋ with hgi
  have efi : ∀ x ∈ B, (fi x : ℚ) = N * f x := by
    intro x hx; obtain ⟨k, hk⟩ := intB x hx; simp only [hfi]; rw [hk, Int.floor_intCast]
  have egi : ∀ y ∈ C, (gi y : ℚ) = N * g y := by
    intro y hy; obtain ⟨k, hk⟩ := intC y hy; simp only [hgi]; rw [hk, Int.floor_intCast]
  have hfgi : IntHeight B C fi gi := by
    intro x hx x' hx' y hy y' hy' hsum
    have := hfg x hx x' hx' y hy y' hy' hsum
    have : ((fi x + gi y : ℤ) : ℚ) = ((fi x' + gi y' : ℤ) : ℚ) := by
      push_cast; rw [efi x hx, efi x' hx', egi y hy, egi y' hy']; rw [← mul_add, ← mul_add, this]
    exact_mod_cast this
  have hnc : (∃ x ∈ B, ∃ x' ∈ B, fi x ≠ fi x') ∨ ∃ y ∈ C, ∃ y' ∈ C, gi y ≠ gi y' := by
    rcases not_and_or.1 hcon with h1 | h1
    · simp only [not_forall] at h1
      obtain ⟨x, hx, x', hx', hne⟩ := h1
      refine Or.inl ⟨x, hx, x', hx', fun he => hne ?_⟩
      have : (fi x : ℚ) = fi x' := by rw [he]
      rw [efi x hx, efi x' hx'] at this
      exact mul_left_cancel₀ hNpos this
    · simp only [not_forall] at h1
      obtain ⟨y, hy, y', hy', hne⟩ := h1
      refine Or.inr ⟨y, hy, y', hy', fun he => hne ?_⟩
      have : (gi y : ℚ) = gi y' := by rw [he]
      rw [egi y hy, egi y' hy'] at this
      exact mul_left_cancel₀ hNpos this
  have hiso := int_iso hV hI (pairHyp_of h hr) hfgi hnc
  obtain ⟨y0, hy0⟩ : C.Nonempty := h.bad.1.2.2.1
  obtain ⟨x0, hx0⟩ : B.Nonempty := h.bad.1.2.1
  refine hN A B C h hr fi gi (fun x hx x' hx' he => ?_) (fun y hy y' hy' he => ?_) hiso
  · have := (hiso x hx x' hx' y0 hy0 y0 hy0).2 (by rw [he])
    exact add_right_cancel this
  · have := (hiso x0 hx0 x0 hx0 y hy y' hy').2 (by rw [he])
    exact add_left_cancel this

end BridgePlan.Finite
