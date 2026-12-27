import P.Curve.Library

/-!
# L4: derivations extend along algebraic extensions in characteristic `0`

`derivationExtension : DerivationExtension`. An algebraic extension `L/K` in characteristic `0` is separable,
hence formally étale (mathlib `Algebra.FormallyEtale.of_isSeparable`). Make the dual numbers `L[ε]` a
`K`-algebra through `x ↦ x + ε D x`; the identity `L → L[ε]/ε` lifts to a `K`-algebra map `y ↦ y + ε D' y`,
and `D'` is the extension.
-/

namespace CirclePlan.Curve

/-- the dual numbers `L[ε]`, with only their ring structure -/
def Dual (L : Type*) [Field L] : Type _ := TrivSqZeroExt L L

noncomputable instance (L : Type*) [Field L] : CommRing (Dual L) :=
  inferInstanceAs (CommRing (TrivSqZeroExt L L))

namespace DualNum

variable {L : Type*} [Field L]

/-- the underlying pair -/
def toT : Dual L → TrivSqZeroExt L L := id
/-- a pair as a dual number -/
def ofT : TrivSqZeroExt L L → Dual L := id

@[simp] theorem toT_ofT (p : TrivSqZeroExt L L) : toT (ofT p) = p := rfl
@[simp] theorem toT_add (a b : Dual L) : toT (a + b) = toT a + toT b := rfl
@[simp] theorem toT_sub (a b : Dual L) : toT (a - b) = toT a - toT b := rfl
@[simp] theorem toT_mul (a b : Dual L) : toT (a * b) = toT a * toT b := rfl
@[simp] theorem toT_zero : toT (0 : Dual L) = 0 := rfl
@[simp] theorem toT_one : toT (1 : Dual L) = 1 := rfl
theorem ext' {a b : Dual L} (h1 : (toT a).fst = (toT b).fst) (h2 : (toT a).snd = (toT b).snd) : a = b :=
  TrivSqZeroExt.ext (x := toT a) (y := toT b) h1 h2

/-- the ideal `εL` -/
def eps : Ideal (Dual L) where
  carrier := {b | (toT b).fst = 0}
  add_mem' {a b} ha hb := by
    show (toT (a + b)).fst = 0
    rw [toT_add, TrivSqZeroExt.fst_add, show (toT a).fst = 0 from ha, show (toT b).fst = 0 from hb,
      add_zero]
  zero_mem' := rfl
  smul_mem' c b hb := by
    show (toT (c * b)).fst = 0
    rw [toT_mul, TrivSqZeroExt.fst_mul, show (toT b).fst = 0 from hb, mul_zero]

theorem mem_eps {b : Dual L} : b ∈ (eps : Ideal (Dual L)) ↔ (toT b).fst = 0 := Iff.rfl

theorem eps_sq : (eps : Ideal (Dual L)) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Submodule.mul_le]
  intro a ha b hb
  rw [Ideal.mem_bot]
  apply ext'
  · rw [toT_mul, TrivSqZeroExt.fst_mul, mem_eps.mp ha, zero_mul]; rfl
  · rw [toT_mul, TrivSqZeroExt.snd_mul, mem_eps.mp ha, mem_eps.mp hb]; simp

end DualNum

open DualNum in
theorem derivationExtension : DerivationExtension.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ D
  have : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  -- `x ↦ x + ε D x`
  let ψ : K →+* Dual L :=
    { toFun := fun x => ofT ((algebraMap K L x, algebraMap K L (D x)) : TrivSqZeroExt L L)
      map_one' := by
        apply ext'
        · show algebraMap K L 1 = 1; simp
        · show algebraMap K L (D 1) = 0; simp
      map_mul' := fun x y => by
        apply ext'
        · rw [toT_mul]
          show algebraMap K L (x * y) = algebraMap K L x * algebraMap K L y
          rw [map_mul]
        · rw [toT_mul, TrivSqZeroExt.snd_mul]
          show algebraMap K L (D (x * y)) = algebraMap K L x • algebraMap K L (D y) +
            MulOpposite.op (algebraMap K L y) • algebraMap K L (D x)
          rw [D.leibniz]
          simp only [smul_eq_mul, map_add, map_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          ring
      map_zero' := by
        apply ext'
        · show algebraMap K L 0 = 0; simp
        · show algebraMap K L (D 0) = 0; simp
      map_add' := fun x y => by
        apply ext'
        · rw [toT_add]
          show algebraMap K L (x + y) = algebraMap K L x + algebraMap K L y; simp
        · rw [toT_add]
          show algebraMap K L (D (x + y)) = algebraMap K L (D x) + algebraMap K L (D y); simp }
  let _ : Algebra K (Dual L) := ψ.toAlgebra
  -- the identity `L → L[ε]/ε` as a `K`-algebra map
  let inl : L →+* Dual L :=
    { toFun := fun y => ofT (TrivSqZeroExt.inl y)
      map_one' := rfl
      map_mul' := fun y z => by
        apply ext'
        · rw [toT_mul]; simp
        · rw [toT_mul]; simp
      map_zero' := rfl
      map_add' := fun y z => by
        apply ext'
        · rw [toT_add]; simp
        · rw [toT_add]; simp }
  let g : L →ₐ[K] Dual L ⧸ (eps : Ideal (Dual L)) :=
    { toRingHom := (Ideal.Quotient.mk _).comp inl
      commutes' := fun x => by
        show Ideal.Quotient.mk eps (inl (algebraMap K L x)) = Ideal.Quotient.mk eps (ψ x)
        rw [Ideal.Quotient.eq, mem_eps, toT_sub,
          TrivSqZeroExt.fst_sub]
        show algebraMap K L x - algebraMap K L x = 0
        exact sub_self _ }
  let φ := Algebra.FormallySmooth.lift (eps : Ideal (Dual L)) ⟨2, eps_sq⟩ g
  have hfst : ∀ y, (toT (φ y)).fst = y := by
    intro y
    have h := Algebra.FormallySmooth.mk_lift (eps : Ideal (Dual L)) ⟨2, eps_sq⟩ g y
    have h2 : Ideal.Quotient.mk eps (φ y) = Ideal.Quotient.mk eps (inl y) := h
    rw [Ideal.Quotient.eq, mem_eps, toT_sub, TrivSqZeroExt.fst_sub] at h2
    exact sub_eq_zero.mp h2
  -- `D' y = ε-part of φ y`
  let D' : L → L := fun y => (toT (φ y)).snd
  have hadd : ∀ y z, D' (y + z) = D' y + D' z := fun y z => by
    show (toT (φ (y + z))).snd = _
    rw [map_add, toT_add]; exact TrivSqZeroExt.snd_add _ _
  have hmul : ∀ y z, D' (y * z) = y * D' z + z * D' y := fun y z => by
    show (toT (φ (y * z))).snd = _
    rw [map_mul, toT_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have hK : ∀ x : K, D' (algebraMap K L x) = algebraMap K L (D x) := fun x => by
    show (toT (φ (algebraMap K L x))).snd = _
    rw [φ.commutes]; rfl
  have hk : ∀ (c : k) (y : L), D' (c • y) = c • D' y := fun c y => by
    rw [Algebra.smul_def, hmul, IsScalarTower.algebraMap_apply k K L, hK, D.map_algebraMap, map_zero,
      mul_zero, add_zero, ← IsScalarTower.algebraMap_apply k K L, ← Algebra.smul_def]
  refine ⟨Derivation.mk' { toFun := D', map_add' := hadd, map_smul' := hk } (fun a b => ?_), hK⟩
  show D' (a * b) = a • D' b + b • D' a
  rw [hmul]; rfl

end CirclePlan.Curve
