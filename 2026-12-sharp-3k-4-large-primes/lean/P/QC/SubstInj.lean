import P.QC.GridDet
import P.Circle.Q24Statements
import P.S3.Principal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# QC/SubstInj — the substitution `z = T^Q`, `x = G(T)ᵗ p` is injective (for Q24)

`substLaurent T Q` (outline, `Circle/Q24Statements.lean`) sends `f(z, x)` to `f(T^Q, G(T)ᵗ p)` in
`ℂ(p)[T, T⁻¹]`. For a quarter model and an admissible `Q` it is injective (`substLaurent_injective`):
the coefficients are polynomials in `p` (`subst0`, then `mapRingHom`), and evaluating at `T = t`, `p`
gives `f(t^Q, G(t)ᵗ p)`; for all but finitely many `z₀ ≠ 0`, any `t` with `t^Q = z₀` has `G(t)` invertible
(the determinant of each list's grid matrix is `t^{ΣB} P(t)` with `P ≠ 0`, `QC/GridDetCore`), so
`f(z₀, ·)` vanishes identically; then `f = 0`.
-/

open MvPolynomial LaurentPolynomial Finset Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {m₁ m₂ m₃ : ℕ}

local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- the grid coefficient `G_{a',a}(T)` with coefficients in `ℂ` -/
def gC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : Idx m₁ m₂ m₃) (u : ℤ) : ℂ :=
  zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q (fun _ => true) (listOf a) u

/-- `G_{a',a}(T)` over `ℂ[p]` -/
def g0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : Idx m₁ m₂ m₃) : LaurentPolynomial R₀ :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q (fun _ => true) a, LaurentPolynomial.C (MvPolynomial.C (gC T Q a' a u)) *
      LaurentPolynomial.T u
  else 0

/-- the substituted coordinates over `ℂ[p]` -/
def xs0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : ZX m₁ m₂ m₃ → LaurentPolynomial R₀ := fun o =>
  Option.elim o (LaurentPolynomial.T (Q : ℤ)) fun a =>
    ∑ a', LaurentPolynomial.C (MvPolynomial.X a' : R₀) * g0 T Q a' a

/-- the substitution over `ℂ[p]` -/
def subst0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] LaurentPolynomial R₀ :=
  aeval (xs0 T Q)

/-- coefficients to `ℂ(p)` -/
def mapP : LaurentPolynomial R₀ →+* LaurentPolynomial (Fp m₁ m₂ m₃) :=
  AddMonoidAlgebra.mapRingHom ℤ (algebraMap R₀ (Fp m₁ m₂ m₃))

theorem mapP_C (r : R₀) : mapP (LaurentPolynomial.C r) =
    LaurentPolynomial.C (algebraMap R₀ (Fp m₁ m₂ m₃) r) := by
  show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 _
  rw [AddMonoidAlgebra.mapRingHom_single]

theorem mapP_T (n : ℤ) : (mapP (LaurentPolynomial.T n : LaurentPolynomial R₀)) = LaurentPolynomial.T n := by
  show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single n 1) = AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

theorem mapP_injective : Function.Injective (mapP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine LaurentPolynomial.ext fun n => ?_
  have h := congrArg (fun q : LaurentPolynomial (Fp m₁ m₂ m₃) => q.coeff n) hp
  simp only [mapP, AddMonoidAlgebra.coeff_mapRingHom] at h
  rw [AddMonoidAlgebra.coeff_zero] at h ⊢
  exact (map_eq_zero_iff _ (IsFractionRing.injective R₀ (Fp m₁ m₂ m₃))).1 h

theorem mapP_g0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : Idx m₁ m₂ m₃) :
    mapP (g0 T Q a' a) = gLaurent T Q a' a := by
  simp only [g0, gLaurent]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, mapP_C, mapP_T]
    congr 2
  · rw [map_zero]

theorem substLaurent_eq (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    substLaurent T Q f = mapP (subst0 T Q f) := by
  unfold substLaurent
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [subst0, aeval_C]
    rw [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.algebraMap_apply, mapP_C]
    congr 1
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [subst0, aeval_X]
    rcases o with _ | a
    · simp [xs0, mapP_T]
    · simp only [xs0, Option.elim_some, map_sum, map_mul, mapP_C, mapP_g0]

/-! ### evaluation at points -/

/-- evaluation at `T = t`, `p` -/
def evTP (t : ℂˣ) (p : Idx m₁ m₂ m₃ → ℂ) : LaurentPolynomial R₀ →+* ℂ :=
  LaurentPolynomial.eval₂ (MvPolynomial.eval p) t

/-- `G_{a',a}(t)` -/
def gval (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (t : ℂˣ) (a' a : Idx m₁ m₂ m₃) : ℂ :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q (fun _ => true) a, gC T Q a' a u * ((t : ℂˣ) ^ u : ℂˣ) else 0

theorem evTP_g0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (t : ℂˣ) (p : Idx m₁ m₂ m₃ → ℂ) (a' a : Idx m₁ m₂ m₃) :
    evTP t p (g0 T Q a' a) = gval T Q t a' a := by
  simp only [g0, gval]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, evTP, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, MvPolynomial.eval_C]
  · rw [map_zero]

/-- the point `(t^Q, G(t)ᵗ p)` -/
def ptTP (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (t : ℂˣ) (p : Idx m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → ℂ :=
  fun o => Option.elim o ((t : ℂ) ^ Q) fun a => ∑ a', p a' * gval T Q t a' a

theorem evTP_subst0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (t : ℂˣ) (p : Idx m₁ m₂ m₃ → ℂ)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : evTP t p (subst0 T Q f) = MvPolynomial.eval (ptTP T Q t p) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [subst0, aeval_C, MvPolynomial.eval_C]
    rw [LaurentPolynomial.algebraMap_apply, evTP, LaurentPolynomial.eval₂_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f o hf =>
    have e1 : subst0 T Q (f * X o) = subst0 T Q f * xs0 T Q o := by
      rw [map_mul, subst0, aeval_X]
    have e2 : evTP t p (xs0 T Q o) = ptTP T Q t p o := by
      rcases o with _ | a
      · show evTP t p (LaurentPolynomial.T (Q : ℤ)) = (t : ℂ) ^ Q
        rw [evTP, LaurentPolynomial.eval₂_T, zpow_natCast, Units.val_pow_eq_pow_val]
      · show evTP t p (∑ a', LaurentPolynomial.C (MvPolynomial.X a' : R₀) * g0 T Q a' a) = _
        simp only [ptTP, Option.elim_some, map_sum, map_mul, evTP_g0]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [evTP, LaurentPolynomial.eval₂_C, MvPolynomial.eval_X]
    rw [e1, map_mul, hf, MvPolynomial.eval_mul, MvPolynomial.eval_X, e2]

/-! ### injectivity -/

theorem gval_eq_gMat (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (l : Fin 3) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ)
    (hdig : ∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a))
    (hU : QM.T.digitsOfList Q (fun _ => true) l = digU B E)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) (t : ℂˣ) :
    (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gval QM.T Q t a'.1 a.1) =
      gMat (q := zeta Q) e B E (t : ℂ) := by
  ext a' a
  simp only [Matrix.of_apply, gval, gMat, gC, a'.2, a.2, if_true, hdig, hj, dPr, Trio.Dprime, hU]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  ring

theorem y_congr {β : Fin 3 → Type*} (y : ∀ l : Fin 3, ListIdx m₁ m₂ m₃ l → ℂ) {l l' : Fin 3} (h : l = l')
    (b : Idx m₁ m₂ m₃) (hb : listOf b = l) : y l ⟨b, hb⟩ = y l' ⟨b, hb.trans h⟩ := by
  subst h; rfl

/-- **the substitution is injective** (over `ℂ[p]`) -/
theorem subst0_injective (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    Function.Injective (subst0 QM.T Q) := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq := isPrimitiveRoot_zeta Q
  choose m e B E hBE hord hwrap hdig hU hj hR using hG
  set P : Fin 3 → Polynomial ℂ := fun l => (gPol (q := zeta Q) (e l) (B l) (E l)).det
  have hP : ∀ l, P l ≠ 0 := fun l h =>
    top_coeff_ne_zero (e l) hq hQ (B l) (E l) (hBE l) (hord l) (hwrap l) (by
      rw [show (gPol (q := zeta Q) (e l) (B l) (E l)).det = 0 from h, Polynomial.coeff_zero])
  set bad : Finset ℂ := Finset.univ.biUnion fun l => (P l).roots.toFinset
  -- at a good `t` every list's grid matrix is invertible, so `p ↦ G(t)ᵗ p` is onto
  have hgood : ∀ t : ℂˣ, (t : ℂ) ∉ bad → ∀ x₀ : Idx m₁ m₂ m₃ → ℂ, ∃ p : Idx m₁ m₂ m₃ → ℂ,
      ∀ a, ∑ a', p a' * gval QM.T Q t a' a = x₀ a := by
    intro t ht x₀
    have hdet : ∀ l, IsUnit (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gval QM.T Q t a'.1 a.1).det := by
      intro l
      rw [gval_eq_gMat QM Q l (e l) (B l) (E l) (hdig l) (hU l) (hj l), isUnit_iff_ne_zero,
        det_gMat (q := zeta Q) (e l) (B l) (E l) (hBE l) _ (Units.ne_zero t)]
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (Units.ne_zero t))
      intro h0
      exact ht (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Multiset.mem_toFinset.2
        ((Polynomial.mem_roots (hP l)).2 h0)⟩)
    have hsol : ∀ l, ∃ y : ListIdx m₁ m₂ m₃ l → ℂ, ∀ a : ListIdx m₁ m₂ m₃ l,
        ∑ a'' : ListIdx m₁ m₂ m₃ l, y a'' * gval QM.T Q t a''.1 a.1 = x₀ a.1 := by
      intro l
      set G := Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gval QM.T Q t a'.1 a.1
      refine ⟨Matrix.vecMul (fun a => x₀ a.1) G⁻¹, fun a => ?_⟩
      have h := congrFun (Matrix.vecMul_vecMul (fun a : ListIdx m₁ m₂ m₃ l => x₀ a.1) G⁻¹ G) a
      rw [Matrix.nonsing_inv_mul _ (hdet l), Matrix.vecMul_one] at h
      rw [← h]
      rfl
    choose y hy using hsol
    refine ⟨fun a' => y (listOf a') ⟨a', rfl⟩, fun a => ?_⟩
    rw [← hy (listOf a) ⟨a, rfl⟩]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a' => listOf a' = listOf a)]
    have h0 : ∑ a' ∈ Finset.univ.filter (fun a' => ¬ listOf a' = listOf a),
        y (listOf a') ⟨a', rfl⟩ * gval QM.T Q t a' a = 0 :=
      Finset.sum_eq_zero fun a' ha' => by
        rw [gval, if_neg (Finset.mem_filter.1 ha').2, mul_zero]
    rw [h0, add_zero, Finset.sum_subtype (Finset.univ.filter fun a' => listOf a' = listOf a)
      (p := fun a' => listOf a' = listOf a) (fun a' => by simp)]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨b, hb⟩ := x
    show y (listOf b) ⟨b, rfl⟩ * gval QM.T Q t b a = y (listOf a) ⟨b, hb⟩ * gval QM.T Q t b a
    rw [y_congr (β := fun _ => ℂ) y hb b rfl]
  -- the bad values of `z`
  set badZ : Finset ℂ := insert 0 (bad.image fun t => t ^ Q)
  have hzero : ∀ f, subst0 QM.T Q f = 0 → ∀ pt : ZX m₁ m₂ m₃ → ℂ, pt none ∉ badZ → MvPolynomial.eval pt f = 0 := by
    intro f hf pt hpt
    have hz0 : pt none ≠ 0 := fun h => hpt (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_pow_nat_eq (pt none) hQ
    have ht0 : t₀ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ht₀; exact hz0 ht₀.symm
    set t : ℂˣ := Units.mk0 t₀ ht0
    have htbad : (t : ℂ) ∉ bad := fun h => hpt (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t₀, h, ht₀⟩))
    obtain ⟨p, hp⟩ := hgood t htbad (fun a => pt (some a))
    have hpt' : pt = ptTP QM.T Q t p := by
      funext o
      rcases o with _ | a
      · simp [ptTP, t, ht₀]
      · simp only [ptTP, Option.elim_some]; exact (hp a).symm
    rw [hpt', ← evTP_subst0, hf, map_zero]
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset badZ
  set U : Set (ZX m₁ m₂ m₃ → ℂ) := ((fun pt : ZX m₁ m₂ m₃ → ℂ => pt none) ⁻¹' (badZ : Set ℂ))ᶜ
  have hUo : IsOpen U := (badZ.finite_toSet.isClosed.preimage (continuous_apply none)).isOpen_compl
  have hUne : U.Nonempty := ⟨fun o => Option.elim o z fun _ => 0, by simpa [U] using hz⟩
  obtain ⟨pt, hptU, hpt⟩ := (S3.dense_eval_ne_zero hf0).inter_open_nonempty U hUo hUne
  exact hpt (hzero f hf pt (by simpa [U] using hptU))

/-- **substitution is injective** -/
theorem substLaurent_injective (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    Function.Injective (substLaurent QM.T Q) := by
  intro f g h
  rw [substLaurent_eq, substLaurent_eq] at h
  exact subst0_injective QM Q hG (mapP_injective h)

end Circle.QC
