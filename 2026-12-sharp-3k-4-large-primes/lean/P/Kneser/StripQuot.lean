import P.Kneser.StripDefs
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.MeasureTheory.Group.Action
import Mathlib.Tactic.Linarith

/-!
# Tools for the strip theorem: the line inequality and the quotient map

* `volume_add_ge_real`: `μX + μY ≤ μ(X + Y)` for nonempty compact `X, Y ⊆ ℝ` (the sets
  `X + min Y` and `max X + Y` lie in `X + Y` and meet in one point).
* `exists_chi`: a homomorphism `χ : F → ℝ/(rM)ℤ` with `χ f = −M`, `r` the order of `f` (exists since
  `ℝ/(rM)ℤ` is divisible, `Module.Baer.of_isDivisibleBy`).
* `stripQuot`: `Φ(x, e) = (x + χ e, e mod f) : ℝ × F → ℝ/(rM)ℤ × F/⟨f⟩`, with kernel `ℤ(M, f)`. This
  realizes the quotient `(ℝ × F)/⟨(M, f)⟩` of finite/strip.md l.27 as a product of a circle and a
  finite group (UNCLEAR U7), so that `compact_kneser_sheets` applies.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

/-- The **sumset inequality on the line** for nonempty compact sets. -/
theorem volume_add_ge_real {X Y : Set ℝ} (hX : IsCompact X) (hY : IsCompact Y)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) : volume X + volume Y ≤ volume (X + Y) := by
  set x₁ := sSup X
  set y₀ := sInf Y
  have hx₁ : x₁ ∈ X := hX.sSup_mem hXne
  have hy₀ : y₀ ∈ Y := hY.sInf_mem hYne
  have hP : y₀ +ᵥ X ⊆ X + Y := by
    rintro _ ⟨x, hx, rfl⟩
    show y₀ + x ∈ X + Y
    rw [add_comm y₀ x]
    exact Set.add_mem_add hx hy₀
  have hQ : x₁ +ᵥ Y ⊆ X + Y := Set.vadd_set_subset_add hx₁
  have hPQ : (y₀ +ᵥ X) ∩ (x₁ +ᵥ Y) ⊆ {x₁ + y₀} := by
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    simp only [vadd_eq_add] at hxy ⊢
    have h1 : x ≤ x₁ := le_csSup hX.bddAbove hx
    have h2 : y₀ ≤ y := csInf_le hY.bddBelow hy
    rw [mem_singleton_iff]
    linarith
  have hm : MeasurableSet (x₁ +ᵥ Y) := (hY.vadd x₁).isClosed.measurableSet
  have h0 : volume ((y₀ +ᵥ X) ∩ (x₁ +ᵥ Y)) = 0 :=
    measure_mono_null hPQ (measure_singleton _)
  calc volume X + volume Y = volume (y₀ +ᵥ X) + volume (x₁ +ᵥ Y) := by
        rw [measure_vadd, measure_vadd]
    _ = volume ((y₀ +ᵥ X) ∪ (x₁ +ᵥ Y)) := by
        rw [← measure_union_add_inter _ hm, h0, add_zero]
    _ ≤ volume (X + Y) := measure_mono (union_subset hP hQ)

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- A homomorphism `χ : F → ℝ/(rM)ℤ` with `χ f = −M`, `r = addOrderOf f`. -/
theorem exists_chi (M : ℝ) (f : F) :
    ∃ χ : F →+ AddCircle ((addOrderOf f : ℝ) * M), χ f = ((-M : ℝ) : AddCircle _) := by
  set r := addOrderOf f
  have hr : 0 < r := addOrderOf_pos f
  have : NeZero r := ⟨hr.ne'⟩
  let ι : ZMod r →+ F := ZMod.lift r ⟨zmultiplesHom F f, by
    rw [zmultiplesHom_apply, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
  let g : ZMod r →+ AddCircle ((r : ℝ) * M) :=
    ZMod.lift r ⟨zmultiplesHom _ ((-M : ℝ) : AddCircle _), by
      rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast,
        mul_neg, AddCircle.coe_neg, AddCircle.coe_period, neg_zero]⟩
  have hι : ∀ z : ℤ, ι z = z • f := fun z => by simp [ι, ZMod.lift_coe]
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have hk' : ι ((k.val : ℤ) : ZMod r) = 0 := by simpa using hk
    rw [hι, natCast_zsmul] at hk'
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hk'
    have hlt := ZMod.val_lt k
    have : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    rwa [ZMod.val_eq_zero] at this
  obtain ⟨χ, hχ⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_isDivisibleBy (AddCircle ((r : ℝ) * M))) ι hinj g
  refine ⟨χ, ?_⟩
  have h1 : ι ((1 : ℤ) : ZMod r) = f := by rw [hι, one_zsmul]
  have := congrArg (fun φ : ZMod r →+ AddCircle ((r : ℝ) * M) => φ ((1 : ℤ) : ZMod r)) hχ
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, h1] at this
  rw [this]
  simp only [g]
  rw [ZMod.lift_coe]
  simp

end CirclePlan
