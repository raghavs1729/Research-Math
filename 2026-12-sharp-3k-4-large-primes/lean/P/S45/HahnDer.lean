import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Derivation.Basic

/-!
# S45/HahnDer — coefficientwise derivations of Hahn series (input of B4.10)

For a derivation `δ` of a field `F`, `dmap δ` applies `δ` to every coefficient of a Hahn series over `F`
with exponents in `ℚ`. It is a derivation (`dmapDer`), it does not lower the order (`orderTop_dmap`),
so it preserves the ring of series of order `≥ 0` (`dmap_mem_pos`), and the logarithmic derivative
`dmap δ g / g` of a nonzero series has order `≥ 0` (`logDer_mem_pos`). In the t-adic picture: an
`x`-derivative does not lower the order in `t`.
-/

open HahnSeries Finset

noncomputable section

namespace Circle.S45.Hahn

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

/-- apply `δ` to every coefficient -/
def dmap (δ : Derivation R F F) (f : HahnSeries ℚ F) : HahnSeries ℚ F :=
  f.map (δ.toLinearMap : F →ₗ[R] F)

@[simp] theorem dmap_coeff (δ : Derivation R F F) (f : HahnSeries ℚ F) (q : ℚ) :
    (dmap δ f).coeff q = δ (f.coeff q) := rfl

theorem support_dmap (δ : Derivation R F F) (f : HahnSeries ℚ F) :
    (dmap δ f).support ⊆ f.support := by
  intro q hq h
  exact hq (by rw [dmap_coeff, h, map_zero])

theorem dmap_add (δ : Derivation R F F) (f g : HahnSeries ℚ F) :
    dmap δ (f + g) = dmap δ f + dmap δ g := by
  ext q; simp [map_add]

theorem dmap_smul (δ : Derivation R F F) (r : R) (f : HahnSeries ℚ F) :
    dmap δ (r • f) = r • dmap δ f := by
  ext q
  simp only [dmap_coeff, HahnSeries.coeff_smul]
  exact δ.map_smul r (f.coeff q)

theorem dmap_mul (δ : Derivation R F F) (f g : HahnSeries ℚ F) :
    dmap δ (f * g) = f * dmap δ g + g * dmap δ f := by
  ext a
  rw [HahnSeries.coeff_add, dmap_coeff, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support (support_dmap δ g), mul_comm g,
    HahnSeries.coeff_mul_left' f.isPWO_support (support_dmap δ f), map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ij _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dmap_coeff, dmap_coeff]
  ring

/-- `dmap δ` as a derivation -/
def dmapDer (δ : Derivation R F F) : Derivation R (HahnSeries ℚ F) (HahnSeries ℚ F) :=
  Derivation.mk'
    { toFun := dmap δ
      map_add' := dmap_add δ
      map_smul' := fun r f => by rw [RingHom.id_apply]; exact dmap_smul δ r f }
    (fun f g => by rw [smul_eq_mul, smul_eq_mul]; exact dmap_mul δ f g)

@[simp] theorem dmapDer_apply (δ : Derivation R F F) (f : HahnSeries ℚ F) :
    dmapDer δ f = dmap δ f := rfl

theorem dmap_C (δ : Derivation R F F) (c : F) : dmap δ (HahnSeries.C c) = HahnSeries.C (δ c) := by
  ext q
  simp only [dmap_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem dmap_single (δ : Derivation R F F) (q : ℚ) (c : F) :
    dmap δ (HahnSeries.single q c) = HahnSeries.single q (δ c) := by
  ext p
  simp only [dmap_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- a coefficientwise derivation does not lower the order -/
theorem orderTop_dmap (δ : Derivation R F F) (f : HahnSeries ℚ F) :
    f.orderTop ≤ (dmap δ f).orderTop := by
  by_cases hf : dmap δ f = 0
  · rw [hf, HahnSeries.orderTop_zero]; exact le_top
  have hf' : f ≠ 0 := by
    rintro rfl; apply hf; ext q; simp
  rw [HahnSeries.orderTop_of_ne_zero hf, HahnSeries.orderTop_of_ne_zero hf', WithTop.coe_le_coe]
  exact Set.IsWF.min_le_min_of_subset (support_dmap δ f)

/-- the series of order `≥ 0` -/
def Pos (f : HahnSeries ℚ F) : Prop := 0 ≤ f.orderTop

theorem pos_add {f g : HahnSeries ℚ F} (hf : Pos f) (hg : Pos g) : Pos (f + g) :=
  le_trans (le_min hf hg) HahnSeries.min_orderTop_le_orderTop_add

theorem pos_mul {f g : HahnSeries ℚ F} (hf : Pos f) (hg : Pos g) : Pos (f * g) := by
  unfold Pos
  calc (0 : WithTop ℚ) = 0 + 0 := (add_zero 0).symm
    _ ≤ f.orderTop + g.orderTop := add_le_add hf hg
    _ ≤ (f * g).orderTop := HahnSeries.orderTop_add_le_mul

theorem pos_neg {f : HahnSeries ℚ F} (hf : Pos f) : Pos (-f) := by
  unfold Pos; rwa [HahnSeries.orderTop_neg]

theorem pos_C (c : F) : Pos (HahnSeries.C c : HahnSeries ℚ F) := by
  unfold Pos
  by_cases hc : c = 0
  · rw [hc, map_zero, HahnSeries.orderTop_zero]; exact le_top
  rw [HahnSeries.C_apply, HahnSeries.orderTop_single hc]; exact le_rfl

theorem pos_one : Pos (1 : HahnSeries ℚ F) := by
  have := pos_C (F := F) 1; rwa [map_one] at this

theorem pos_zero : Pos (0 : HahnSeries ℚ F) := by
  unfold Pos; rw [HahnSeries.orderTop_zero]; exact le_top

/-- the ring of series of order `≥ 0` -/
def posRing (F : Type*) [Field F] : Subring (HahnSeries ℚ F) where
  carrier := {f | Pos f}
  mul_mem' := pos_mul
  one_mem' := pos_one
  add_mem' := pos_add
  zero_mem' := pos_zero
  neg_mem' := pos_neg

theorem mem_posRing {f : HahnSeries ℚ F} : f ∈ posRing F ↔ Pos f := Iff.rfl

theorem dmap_mem_pos (δ : Derivation R F F) {f : HahnSeries ℚ F} (hf : Pos f) : Pos (dmap δ f) :=
  le_trans hf (orderTop_dmap δ f)

theorem orderTop_inv {g : HahnSeries ℚ F} (hg : g ≠ 0) : g.orderTop + g⁻¹.orderTop = 0 := by
  rw [← HahnSeries.orderTop_mul, mul_inv_cancel₀ hg, HahnSeries.orderTop_one]

/-- the logarithmic derivative of a nonzero series has order `≥ 0` -/
theorem logDer_mem_pos (δ : Derivation R F F) {g : HahnSeries ℚ F} (hg : g ≠ 0) :
    Pos (dmap δ g / g) := by
  unfold Pos
  rw [div_eq_mul_inv]
  calc (0 : WithTop ℚ) = g.orderTop + g⁻¹.orderTop := (orderTop_inv hg).symm
    _ ≤ (dmap δ g).orderTop + g⁻¹.orderTop := add_le_add_left (orderTop_dmap δ g) _
    _ ≤ (dmap δ g * g⁻¹).orderTop := HahnSeries.orderTop_add_le_mul

end Circle.S45.Hahn
