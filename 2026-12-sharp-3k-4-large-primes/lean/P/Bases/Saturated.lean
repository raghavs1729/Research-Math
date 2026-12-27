import P.Bases.Minors
import Mathlib.RingTheory.AdjoinRoot

/-!
# A basis of a saturated polynomial kernel has coprime maximal minors (kernelvariation.md l.163–168)

"Their exterior product has coordinates with no nonconstant common factor. Indeed dependence at any point
gives a nontrivial constant linear combination divisible there by a linear polynomial. Dividing by that
polynomial gives another polynomial kernel vector, contradicting the basis property."

Formal version, over any field `F` (the text uses points of `ℂ`; here an irreducible `q` and the residue field
`F[X]/(q)`): if the columns of `Y` are `F[X]`-independent, lie in the kernel of `M`, and span every polynomial
kernel vector, then any common divisor of all maximal minors of `Y` is a unit. This discharges the hypothesis
`hcop` of `Matrix.compPf_eq_mul_det_poly`.
-/

open Polynomial Matrix

namespace PolyBasis

/-- a matrix over a field with independent columns has a nonzero maximal minor -/
theorem exists_det_submatrix_ne_zero {k : Type*} [Field k] {s h : ℕ} (L : Matrix (Fin s) (Fin h) k)
    (hL : LinearIndependent k L.col) :
    ∃ K : Fin h → Fin s, Function.Injective K ∧ (L.submatrix K id).det ≠ 0 := by
  have hrank : L.rank = h := by
    rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hL, Fintype.card_fin]
  have hspan : Submodule.span k (Set.range L.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' k L.row
  rw [hspan] at hsp
  let b := Module.Basis.mk hli (by rw [hsp])
  have : Fintype κ := Module.Basis.fintypeIndexOfRankLtAleph0 b (Module.rank_lt_aleph0 k _)
  have hcard : Fintype.card (Fin h) = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun, Fintype.card_fin]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hli' : LinearIndependent k (L.submatrix (a ∘ e) id).row := hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hli') |>.ne_zero

variable {F : Type*} [Field F]

theorem mulVec_eq_sum_col {s h : ℕ} (Y : Matrix (Fin s) (Fin h) F[X]) (a : Fin h → F[X]) :
    Y *ᵥ a = ∑ j, a j • Y.col j := by
  funext v; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]

theorem minors_coprime_of_saturated {m s h : ℕ} (M : Matrix (Fin m) (Fin s) F[X])
    (Y : Matrix (Fin s) (Fin h) F[X]) (hind : LinearIndependent F[X] Y.col) (hMY : M * Y = 0)
    (hsat : ∀ y, M *ᵥ y = 0 → ∃ b, y = Y *ᵥ b) (p : F[X])
    (hp : ∀ K : Fin h → Fin s, p ∣ (Y.submatrix K id).det) : IsUnit p := by
  by_contra hpu
  -- an irreducible common divisor
  obtain ⟨q, hq, hqp⟩ : ∃ q : F[X], Irreducible q ∧ q ∣ p := by
    by_cases hp0 : p = 0
    · exact ⟨X, irreducible_X, by rw [hp0]; exact dvd_zero _⟩
    · obtain ⟨q, hq, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hpu hp0
      exact ⟨q, hq, hqp⟩
  haveI := Fact.mk hq
  let π := AdjoinRoot.mk q
  have hq0 : q ≠ 0 := hq.ne_zero
  -- the reduction has all maximal minors zero, hence dependent columns
  have hdep : ¬ LinearIndependent (AdjoinRoot q) (Y.map π).col := by
    intro hli
    obtain ⟨K, -, hK⟩ := exists_det_submatrix_ne_zero _ hli
    apply hK
    rw [show (Y.map π).submatrix K id = (Y.submatrix K id).map π from rfl, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, AdjoinRoot.mk_eq_zero]
    exact hqp.trans (hp K)
  rw [Fintype.linearIndependent_iff] at hdep
  simp only [not_forall] at hdep
  obtain ⟨abar, habar, j0, hj0⟩ := hdep
  choose a ha using fun j => AdjoinRoot.mk_surjective (abar j)
  -- `Y a ≡ 0 mod q`
  have hdiv : ∀ v, q ∣ (Y *ᵥ a) v := by
    intro v
    rw [← AdjoinRoot.mk_eq_zero]
    have := congrFun habar v
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.map_apply, smul_eq_mul,
      Pi.zero_apply] at this
    rw [← this, Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ha j, mul_comm]
  choose z hz using hdiv
  have hYa : Y *ᵥ a = q • z := by funext v; rw [hz v]; rfl
  have hMz : M *ᵥ z = 0 := by
    have : q • (M *ᵥ z) = 0 := by
      rw [← mulVec_smul, ← hYa, mulVec_mulVec, hMY, zero_mulVec]
    exact (smul_eq_zero.1 this).resolve_left hq0
  obtain ⟨b, hb⟩ := hsat z hMz
  have hab : a - q • b = 0 := by
    have : Y *ᵥ (a - q • b) = 0 := by rw [mulVec_sub, mulVec_smul, ← hb, hYa, sub_self]
    rw [mulVec_eq_sum_col] at this
    funext j
    exact Fintype.linearIndependent_iff.1 hind _ this j
  apply hj0
  rw [← ha j0, AdjoinRoot.mk_eq_zero]
  have := congrFun hab j0
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at this
  rw [this]; exact dvd_mul_right _ _

end PolyBasis
