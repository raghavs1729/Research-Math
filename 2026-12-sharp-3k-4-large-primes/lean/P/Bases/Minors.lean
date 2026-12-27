import P.Bases.Reduced
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Maximal minors of a reduced basis (kernelvariation.md l.186–189)

For `Y` bounded by `c`, every maximal minor `det Y_K` has degree at most `∑_{v∈K} W_v + ∑ c_j`, and its
coefficient there is `det L_K`. For `Y` reduced, some `K` has `det L_K ≠ 0`, so that minor has degree
exactly `∑_{v∈K} W_v + ∑ c_j`.
-/

open Polynomial

namespace PolyBasis

variable {F : Type*} [Field F]

/-- `deg p ≤ a` for an integer `a` -/
def DegLE (p : F[X]) (a : ℤ) : Prop := ∀ n : ℕ, a < n → p.coeff n = 0

theorem DegLE.mul {p q : F[X]} {a b : ℤ} (hp : DegLE p a) (hq : DegLE q b) : DegLE (p * q) (a + b) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases ha : a < x.1
  · rw [hp _ ha, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem DegLE.icoeff_mul {p q : F[X]} {a b : ℤ} (hp : DegLE p a) (hq : DegLE q b) :
    icoeff (p * q) (a + b) = icoeff p a * icoeff q b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · simp only [icoeff, if_pos ha, if_pos hb, if_pos (add_nonneg ha hb)]
      rw [coeff_mul, Finset.sum_eq_single (a.toNat, b.toNat)]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : a < x.1
        · rw [hp _ h1, zero_mul]
        · have : b < x.2 := by
            by_contra h2
            exact hne (Prod.ext (by omega) (by omega))
          rw [hq _ this, mul_zero]
      · intro h; exfalso; apply h; rw [Finset.mem_antidiagonal]; omega
    · have hq0 : q = 0 := by ext n; rw [hq n (by omega), coeff_zero]
      simp [hq0, icoeff]
  · have hp0 : p = 0 := by ext n; rw [hp n (by omega), coeff_zero]
    simp [hp0, icoeff]

theorem DegLE.neg {p : F[X]} {a : ℤ} (hp : DegLE p a) : DegLE (-p) a := fun n hn => by
  rw [coeff_neg, hp n hn, neg_zero]

theorem DegLE.sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) {a : ℤ} (h : ∀ i ∈ s, DegLE (f i) a) :
    DegLE (∑ i ∈ s, f i) a := fun n hn => by
  rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

theorem icoeff_add (p q : F[X]) (k : ℤ) : icoeff (p + q) k = icoeff p k + icoeff q k := by
  unfold icoeff; split_ifs <;> simp

theorem icoeff_neg (p : F[X]) (k : ℤ) : icoeff (-p) k = -icoeff p k := by
  unfold icoeff; split_ifs <;> simp

theorem icoeff_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (k : ℤ) :
    icoeff (∑ i ∈ s, f i) k = ∑ i ∈ s, icoeff (f i) k := by
  unfold icoeff; split_ifs <;> simp [finsetSum_coeff]

theorem icoeff_one : icoeff (1 : F[X]) 0 = 1 := by simp [icoeff]

/-- products: degrees add, top coefficients multiply -/
theorem DegLE.prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F[X]) (a : ι → ℤ)
    (h : ∀ i ∈ s, DegLE (f i) (a i)) :
    DegLE (∏ i ∈ s, f i) (∑ i ∈ s, a i) ∧
      icoeff (∏ i ∈ s, f i) (∑ i ∈ s, a i) = ∏ i ∈ s, icoeff (f i) (a i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun n hn => ?_, by simp [icoeff_one]⟩
    simp only [Finset.prod_empty, Finset.sum_empty] at hn ⊢
    rw [coeff_one, if_neg]; omega
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact ⟨hi'.mul h1, by rw [hi'.icoeff_mul h1, h2]⟩

theorem bounded_entry {s h : ℕ} {Y : Matrix (Fin s) (Fin h) F[X]} {W : Fin s → ℤ}
    {c : Fin h → ℤ} (hY : Bounded Y W c) (v : Fin s) (j : Fin h) : DegLE (Y v j) (W v + c j) :=
  fun n hn => hY v j n hn

theorem det_degLE_and_top {s h : ℕ} {Y : Matrix (Fin s) (Fin h) F[X]} {W : Fin s → ℤ}
    {c : Fin h → ℤ} (hY : Bounded Y W c) (K : Fin h → Fin s) :
    DegLE (Y.submatrix K id).det (∑ j, W (K j) + ∑ j, c j) ∧
      icoeff (Y.submatrix K id).det (∑ j, W (K j) + ∑ j, c j) =
        ((lead Y W c).submatrix K id).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  have key : ∀ σ : Equiv.Perm (Fin h),
      DegLE (∏ i, (Y.submatrix K id) (σ i) i) (∑ j, W (K j) + ∑ j, c j) ∧
      icoeff (∏ i, (Y.submatrix K id) (σ i) i) (∑ j, W (K j) + ∑ j, c j) =
        ∏ i, (lead Y W c).submatrix K id (σ i) i := by
    intro σ
    have hs : ∑ j, W (K j) + ∑ j, c j = ∑ i, (W (K (σ i)) + c i) := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun j => W (K j))]
    rw [hs]
    exact DegLE.prod _ _ _ fun i _ => bounded_entry hY _ _
  have hsign : ∀ (σ : Equiv.Perm (Fin h)) (p : F[X]),
      Equiv.Perm.sign σ • p = p ∨ Equiv.Perm.sign σ • p = -p := by
    intro σ p
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  refine ⟨DegLE.sum _ _ fun σ _ => ?_, ?_⟩
  · rcases hsign σ (∏ i, (Y.submatrix K id) (σ i) i) with e | e <;> rw [e]
    · exact (key σ).1
    · exact (key σ).1.neg
  · rw [icoeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · rw [h1, one_smul, one_smul]; exact (key σ).2
    · rw [h1, Units.neg_smul, one_smul, Units.neg_smul, one_smul, icoeff_neg, (key σ).2]

theorem det_coeff_eq_zero {s h : ℕ} {Y : Matrix (Fin s) (Fin h) F[X]} {W : Fin s → ℤ}
    {c : Fin h → ℤ} (hY : Bounded Y W c) (K : Fin h → Fin s) :
    ∀ n : ℕ, ∑ j, W (K j) + ∑ j, c j < n → (Y.submatrix K id).det.coeff n = 0 :=
  (det_degLE_and_top hY K).1

theorem det_icoeff_top {s h : ℕ} {Y : Matrix (Fin s) (Fin h) F[X]} {W : Fin s → ℤ}
    {c : Fin h → ℤ} (hY : Bounded Y W c) (K : Fin h → Fin s) :
    icoeff (Y.submatrix K id).det (∑ j, W (K j) + ∑ j, c j) = ((lead Y W c).submatrix K id).det :=
  (det_degLE_and_top hY K).2

theorem exists_minor_lead_ne_zero {s h : ℕ} {Y : Matrix (Fin s) (Fin h) F[X]} {W : Fin s → ℤ}
    {c : Fin h → ℤ} (hY : IsReduced Y W c) :
    ∃ K : Fin h → Fin s, Function.Injective K ∧ ((lead Y W c).submatrix K id).det ≠ 0 := by
  set L := lead Y W c
  have hrank : L.rank = h := by
    rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hY.2, Fintype.card_fin]
  have hspan : Submodule.span F (Set.range L.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F L.row
  rw [hspan] at hsp
  let b := Module.Basis.mk hli (by rw [hsp])
  have : Fintype κ := Module.Basis.fintypeIndexOfRankLtAleph0 b (Module.rank_lt_aleph0 F _)
  have hcard : Fintype.card (Fin h) = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun, Fintype.card_fin]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hli' : LinearIndependent F (L.submatrix (a ∘ e) id).row := hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hli') |>.ne_zero

end PolyBasis
