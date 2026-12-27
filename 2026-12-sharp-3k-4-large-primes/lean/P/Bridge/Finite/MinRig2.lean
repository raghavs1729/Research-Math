import P.Bridge.Finite.MinRig1
import P.Bridge.Finite.RigCor

/-!
# Rigidity at a minimizing lift (w4.tex `lem:minheights`(b)), the descent

For lifts `A, B` of two sides `X, Y` of an extremal failure (`r ≥ 1`) whose loss is minimal among all
lifts of `(X, Y)`, every rational height on `(A, B)` is affine with a common slope (`rigid_min`).
Write an integer height `(F, G)` through the vectors `(x − x₀, F x − F x₀)`, `(y − y₀, G y − G y₀)`;
it is affine iff all `2 × 2` determinants vanish. By minimality and `tilt_lift`, every congruence of
sums is respected by `F, G` modulo `p`, so the reductions form a modular height, affine with slope
`L` by `rigid_modular`; then `((F − L x − C)/p, (G − L y − C')/p)` is again an integer height whose
determinants are those of `(F, G)` divided by `p`. A nonzero determinant cannot be divided forever.
This replaces the lattice argument of the source.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- The difference vector of a point of `A` (`b = true`) or of `B` (`b = false`). -/
def dvec (F G : ℤ → ℤ) (x0 y0 : ℤ) (b : Bool) (z : ℤ) : ℤ × ℤ :=
  if b then (z - x0, F z - F x0) else (z - y0, G z - G y0)

/-- The determinant of two difference vectors. -/
def ddet (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

/-- Membership of an indexed point. -/
def dmem (A B : Finset ℤ) (b : Bool) (z : ℤ) : Prop := if b then z ∈ A else z ∈ B

/-- **Congruences are respected modulo `p`** at a minimizing lift. -/
theorem cong_respected {X Y : Finset (ZMod p)} {A B : Finset ℤ} (hA : IsLift A X) (hB : IsLift B Y)
    (hmin : ∀ U V : Finset ℤ, IsLift U X → IsLift V Y → loss A B X Y ≤ loss U V X Y)
    (F G : ℤ → ℤ)
    (hFG : ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x + y = x' + y' → F x + G y = F x' + G y')
    {x y x' y' : ℤ} (hx : x ∈ A) (hy : y ∈ B) (hx' : x' ∈ A) (hy' : y' ∈ B)
    (hc : ((x + y : ℤ) : ZMod p) = ((x' + y' : ℤ) : ZMod p)) :
    (p : ℤ) ∣ F x + G y - (F x' + G y') := by
  by_cases hs : x + y = x' + y'
  · rw [hFG x hx x' hx' y hy y' hy' hs, sub_self]; exact dvd_zero _
  · by_contra hnd
    obtain ⟨U, V, hU, hV, hlt⟩ := tilt_lift hA hB F G hFG hx hy hx' hy' hs hc hnd
    exact absurd (hmin U V hU hV) (not_le.2 hlt)

/-- **One step of the descent.** -/
theorem descent_step (hV : VosperHyp p) (hI : IntDiamHyp) {X Y Z : Finset (ZMod p)}
    (h : Extremal X Y Z) (hr : 1 ≤ trioR X Y Z) {A B : Finset ℤ} (hA : IsLift A X) (hB : IsLift B Y)
    (hmin : ∀ U V : Finset ℤ, IsLift U X → IsLift V Y → loss A B X Y ≤ loss U V X Y)
    (F G : ℤ → ℤ)
    (hFG : ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x + y = x' + y' → F x + G y = F x' + G y')
    (x0 y0 : ℤ) (hx0 : x0 ∈ A) (hy0 : y0 ∈ B) :
    ∃ F' G' : ℤ → ℤ,
      (∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x + y = x' + y' → F' x + G' y = F' x' + G' y') ∧
      ∀ b b' z z', dmem A B b z → dmem A B b' z' →
        (p : ℤ) * ddet (dvec F' G' x0 y0 b z) (dvec F' G' x0 y0 b' z') =
          ddet (dvec F G x0 y0 b z) (dvec F G x0 y0 b' z') := by
  -- the reductions form a modular height
  set Fm : ZMod p → ZMod p := fun z => ((F (liftOf A z) : ℤ) : ZMod p)
  set Gm : ZMod p → ZMod p := fun w => ((G (liftOf B w) : ℤ) : ZMod p)
  have hm : ∀ z ∈ X, ∀ z' ∈ X, ∀ w ∈ Y, ∀ w' ∈ Y, z + w = z' + w' → Fm z + Gm w = Fm z' + Gm w' := by
    intro z hz z' hz' w hw w' hw' e
    obtain ⟨a1, c1⟩ := liftOf_mem hA hz
    obtain ⟨a2, c2⟩ := liftOf_mem hA hz'
    obtain ⟨b1, d1⟩ := liftOf_mem hB hw
    obtain ⟨b2, d2⟩ := liftOf_mem hB hw'
    have hd := cong_respected hA hB hmin F G hFG a1 b1 a2 b2 (by push_cast; rw [c1, c2, d1, d2, e])
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    simp only [Fm, Gm]
    push_cast at this
    linear_combination this
  have h' : Extremal Z X Y := h.swap23.swap12
  have hr' : 1 ≤ trioR Z X Y := by unfold trioR at hr ⊢; linarith
  obtain ⟨l, c, c', hl1, hl2⟩ := rigid_modular_proof hV hI h' hr' Fm Gm hm
  set L : ℤ := (l.val : ℤ)
  set C : ℤ := (c.val : ℤ)
  set C' : ℤ := (c'.val : ℤ)
  have hdF : ∀ x ∈ A, (p : ℤ) ∣ F x - L * x - C := by
    intro x hx
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hxX : ((x : ℤ) : ZMod p) ∈ X := by rw [← hA.1]; exact mem_image_of_mem _ hx
    have := hl1 _ hxX
    simp only [Fm] at this
    rw [liftOf_cast hA hx] at this
    push_cast; simp only [L, C, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [this]; ring
  have hdG : ∀ y ∈ B, (p : ℤ) ∣ G y - L * y - C' := by
    intro y hy
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hyY : ((y : ℤ) : ZMod p) ∈ Y := by rw [← hB.1]; exact mem_image_of_mem _ hy
    have := hl2 _ hyY
    simp only [Gm] at this
    rw [liftOf_cast hB hy] at this
    push_cast; simp only [L, C', Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [this]; ring
  have hp0 : (p : ℤ) ≠ 0 := by have := (Fact.out : p.Prime).pos; omega
  refine ⟨fun x => (F x - L * x - C) / p, fun y => (G y - L * y - C') / p, ?_, ?_⟩
  · intro x hx x' hx' y hy y' hy' e
    have e1 := Int.ediv_mul_cancel (hdF x hx)
    have e2 := Int.ediv_mul_cancel (hdF x' hx')
    have e3 := Int.ediv_mul_cancel (hdG y hy)
    have e4 := Int.ediv_mul_cancel (hdG y' hy')
    have hh := hFG x hx x' hx' y hy y' hy' e
    apply mul_right_cancel₀ hp0
    simp only
    rw [add_mul, add_mul, e1, e2, e3, e4]
    linear_combination hh - L * e
  · intro b b' z z' hz hz'
    have key : ∀ (b : Bool) (z : ℤ), dmem A B b z →
        (dvec (fun x => (F x - L * x - C) / p) (fun y => (G y - L * y - C') / p) x0 y0 b z).1 =
          (dvec F G x0 y0 b z).1 ∧
        (p : ℤ) * (dvec (fun x => (F x - L * x - C) / p) (fun y => (G y - L * y - C') / p)
          x0 y0 b z).2 = (dvec F G x0 y0 b z).2 - L * (dvec F G x0 y0 b z).1 := by
      intro b z hz
      cases b with
      | true =>
        simp only [dmem, if_true] at hz
        simp only [dvec, if_true]
        refine ⟨by trivial, ?_⟩
        rw [mul_sub, Int.mul_ediv_cancel' (hdF z hz), Int.mul_ediv_cancel' (hdF x0 hx0)]; ring
      | false =>
        simp only [dmem, Bool.false_eq_true, if_false] at hz
        simp only [dvec, Bool.false_eq_true, if_false]
        refine ⟨by trivial, ?_⟩
        rw [mul_sub, Int.mul_ediv_cancel' (hdG z hz), Int.mul_ediv_cancel' (hdG y0 hy0)]; ring
    obtain ⟨k1, k2⟩ := key b z hz
    obtain ⟨k3, k4⟩ := key b' z' hz'
    unfold ddet
    rw [k1, k3]
    linear_combination (dvec F G x0 y0 b z).1 * k4 - (dvec F G x0 y0 b' z').1 * k2

/-- **The descent.** -/
theorem descent (hV : VosperHyp p) (hI : IntDiamHyp) {X Y Z : Finset (ZMod p)}
    (h : Extremal X Y Z) (hr : 1 ≤ trioR X Y Z) {A B : Finset ℤ} (hA : IsLift A X) (hB : IsLift B Y)
    (hmin : ∀ U V : Finset ℤ, IsLift U X → IsLift V Y → loss A B X Y ≤ loss U V X Y)
    (x0 y0 : ℤ) (hx0 : x0 ∈ A) (hy0 : y0 ∈ B) :
    ∀ N : ℕ, ∀ F G : ℤ → ℤ,
      (∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x + y = x' + y' → F x + G y = F x' + G y') →
      ∀ b b' z z', dmem A B b z → dmem A B b' z' →
        (ddet (dvec F G x0 y0 b z) (dvec F G x0 y0 b' z')).natAbs ≤ N →
        ddet (dvec F G x0 y0 b z) (dvec F G x0 y0 b' z') = 0 := by
  intro N
  induction N with
  | zero => intro F G _ b b' z z' _ _ hN; omega
  | succ N ih =>
    intro F G hFG b b' z z' hz hz' hN
    obtain ⟨F', G', hFG', hdet⟩ := descent_step hV hI h hr hA hB hmin F G hFG x0 y0 hx0 hy0
    have e := hdet b b' z z' hz hz'
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    by_contra hne
    have hne' : ddet (dvec F' G' x0 y0 b z) (dvec F' G' x0 y0 b' z') ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e; exact hne e.symm
    apply hne'
    apply ih F' G' hFG' b b' z z' hz hz'
    rw [← e] at hN
    rw [Int.natAbs_mul] at hN
    have : 0 < (ddet (dvec F' G' x0 y0 b z) (dvec F' G' x0 y0 b' z')).natAbs := Int.natAbs_pos.2 hne'
    have hpa : 2 ≤ (p : ℤ).natAbs := by omega
    nlinarith

end BridgePlan.Finite
