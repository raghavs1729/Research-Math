import P.Bridge.Finite.MinRig2

/-!
# Rigidity at a minimizing lift (w4.tex `lem:minheights`(b))

`rigid_min`: clear denominators and apply the descent: all determinants vanish, so all difference
vectors lie on the line through `(x₁ − x₀, F x₁ − F x₀)`, i.e. the height is affine with one slope.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- **`lem:minheights`(b).** -/
theorem rigid_min (hV : VosperHyp p) (hI : IntDiamHyp) {X Y Z : Finset (ZMod p)}
    (h : Extremal X Y Z) (hr : 1 ≤ trioR X Y Z) {A B : Finset ℤ} (hA : IsLift A X) (hB : IsLift B Y)
    (hmin : ∀ U V : Finset ℤ, IsLift U X → IsLift V Y → loss A B X Y ≤ loss U V X Y)
    (hX2 : 2 ≤ X.card) (hY1 : 1 ≤ Y.card) : Rigid A B := by
  intro f g hfg
  set N : ℕ := (∏ x ∈ A, (f x).den) * ∏ y ∈ B, (g y).den with hN'
  have hNpos : (N : ℚ) ≠ 0 := by
    rw [hN']; push_cast
    exact mul_ne_zero (prod_ne_zero_iff.2 (fun x _ => by exact_mod_cast (f x).den_nz))
      (prod_ne_zero_iff.2 (fun y _ => by exact_mod_cast (g y).den_nz))
  have intA : ∀ x ∈ A, ∃ k : ℤ, (N : ℚ) * f x = k := by
    intro x hx
    obtain ⟨M, hM⟩ : (f x).den ∣ N := dvd_mul_of_dvd_left (dvd_prod_of_mem _ hx) _
    refine ⟨M * (f x).num, ?_⟩
    rw [hM]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  have intB : ∀ y ∈ B, ∃ k : ℤ, (N : ℚ) * g y = k := by
    intro y hy
    obtain ⟨M, hM⟩ : (g y).den ∣ N := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hy) _
    refine ⟨M * (g y).num, ?_⟩
    rw [hM]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  set F : ℤ → ℤ := fun x => ⌊(N : ℚ) * f x⌋ with hF
  set G : ℤ → ℤ := fun y => ⌊(N : ℚ) * g y⌋ with hG
  have eF : ∀ x ∈ A, (F x : ℚ) = N * f x := by
    intro x hx; obtain ⟨k, hk⟩ := intA x hx; simp only [hF]; rw [hk, Int.floor_intCast]
  have eG : ∀ y ∈ B, (G y : ℚ) = N * g y := by
    intro y hy; obtain ⟨k, hk⟩ := intB y hy; simp only [hG]; rw [hk, Int.floor_intCast]
  have hFG : ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x + y = x' + y' → F x + G y = F x' + G y' := by
    intro x hx x' hx' y hy y' hy' e
    have := hfg x hx x' hx' y hy y' hy' e
    have : ((F x + G y : ℤ) : ℚ) = ((F x' + G y' : ℤ) : ℚ) := by
      push_cast; rw [eF x hx, eF x' hx', eG y hy, eG y' hy', ← mul_add, ← mul_add, this]
    exact_mod_cast this
  -- two points of `A`
  have hAc : 2 ≤ A.card := by rw [hA.2]; exact hX2
  obtain ⟨x0, hx0, x1, hx1, hne⟩ := one_lt_card.1 (by omega : 1 < A.card)
  obtain ⟨y0, hy0⟩ : B.Nonempty := by rw [← card_pos, hB.2]; omega
  have hdes := descent hV hI h hr hA hB hmin x0 y0 hx0 hy0
  have zero : ∀ b z, dmem A B b z → ddet (dvec F G x0 y0 true x1) (dvec F G x0 y0 b z) = 0 :=
    fun b z hz => hdes _ F G hFG true b x1 z (by simp [dmem, hx1]) hz le_rfl
  have hu : ((x1 : ℚ) - x0) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne.symm)
  set c : ℚ := ((F x1 : ℚ) - F x0) / ((x1 : ℚ) - x0) with hc
  have lineA : ∀ x ∈ A, (F x : ℚ) = F x0 + c * (x - x0) := by
    intro x hx
    have := zero true x (by simp [dmem, hx])
    simp only [ddet, dvec, if_true] at this
    have q : ((x1 - x0 : ℤ) : ℚ) * ((F x - F x0 : ℤ) : ℚ) - ((F x1 - F x0 : ℤ) : ℚ) * ((x - x0 : ℤ) : ℚ) = 0 := by
      exact_mod_cast this
    push_cast at q
    rw [hc]; field_simp; linear_combination q
  have lineB : ∀ y ∈ B, (G y : ℚ) = G y0 + c * (y - y0) := by
    intro y hy
    have := zero false y (by simp [dmem, hy])
    simp only [ddet, dvec, if_true, Bool.false_eq_true, if_false] at this
    have q : ((x1 - x0 : ℤ) : ℚ) * ((G y - G y0 : ℤ) : ℚ) - ((F x1 - F x0 : ℤ) : ℚ) * ((y - y0 : ℤ) : ℚ) = 0 := by
      exact_mod_cast this
    push_cast at q
    rw [hc]; field_simp; linear_combination q
  refine ⟨c / N, (F x0 - c * x0) / N, (G y0 - c * y0) / N, fun x hx => ?_, fun y hy => ?_⟩
  · have := lineA x hx; rw [eF x hx] at this
    field_simp; linear_combination this
  · have := lineB y hy; rw [eG y hy] at this
    field_simp; linear_combination this

end BridgePlan.Finite
