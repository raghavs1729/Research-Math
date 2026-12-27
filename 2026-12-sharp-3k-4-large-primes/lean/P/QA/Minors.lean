import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# QA/Minors — Q15 ingredient: minors of a perturbed matrix (w3-second.tex `lem:w3-minors`, first claim)

**Statement.** For a square matrix `A` over `L⟦s⟧` whose constant term has rank `≤ ρ`, `s^{κ−ρ}` divides
`det A` (`κ` the size). Applied to the `κ × κ` submatrices of `Γ(s)` this is "every minor of order `κ` of
`Γ(s)` is `O(|s|^{κ−ρ})`". (The second claim of the lemma, order `2(κ − ρ)` when `Γ₁` vanishes on the radical,
is not done here.)

Proof: change basis by a constant invertible `Q` whose last `d = dim ker A(0) ≥ κ − ρ` columns span
`ker A(0)`; those columns of `A Q` are divisible by `s`.
-/

open Matrix PowerSeries Module

noncomputable section

namespace QA

variable {L : Type*} [Field L]

/-- a basis of `L^κ` whose vectors indexed by `Sum.inl` span a given subspace -/
theorem exists_adapted (κ : ℕ) (K₀ : Submodule L (Fin κ → L)) :
    ∃ (c : ℕ) (b : Basis (Fin (finrank L K₀) ⊕ Fin c) L (Fin κ → L)), ∀ j, b (Sum.inl j) ∈ K₀ := by
  obtain ⟨C, hC⟩ := K₀.exists_isCompl
  let b₁ := Module.finBasis L K₀
  let b₂ := Module.finBasis L C
  let b := (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl K₀ C hC)
  refine ⟨finrank L C, b, fun j => ?_⟩
  simp only [b, Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
  simp [Submodule.coe_prodEquivOfIsCompl']

/-- **`lem:w3-minors`, first claim** -/
theorem X_pow_dvd_det {κ : ℕ} (A : Matrix (Fin κ) (Fin κ) L⟦X⟧) {ρ : ℕ}
    (hρ : (A.map (constantCoeff (R := L))).rank ≤ ρ) : (X : L⟦X⟧) ^ (κ - ρ) ∣ A.det := by
  classical
  set A₀ := A.map (constantCoeff (R := L))
  set K₀ := LinearMap.ker A₀.mulVecLin
  have hd : κ - ρ ≤ finrank L K₀ := by
    have h : finrank L (LinearMap.range A₀.mulVecLin) + finrank L K₀ = finrank L (Fin κ → L) :=
      LinearMap.finrank_range_add_finrank_ker _
    rw [finrank_range_mulVecLin, finrank_fin_fun] at h
    omega
  obtain ⟨c, b, hb⟩ := exists_adapted κ K₀
  -- the change of basis
  set Q : Matrix (Fin κ) (Fin (finrank L K₀) ⊕ Fin c) L := Matrix.of fun i j => b j i
  have hcard : Fintype.card (Fin (finrank L K₀) ⊕ Fin c) = κ := by
    have := (Module.finrank_eq_card_basis b).symm
    simpa using this
  let e : Fin κ ≃ (Fin (finrank L K₀) ⊕ Fin c) := (Fintype.equivFinOfCardEq hcard).symm
  set Q' : Matrix (Fin κ) (Fin κ) L := Q.submatrix id e
  have hQ' : IsUnit Q'.det := by
    have hli : LinearIndependent L fun j : Fin κ => Q'ᵀ j := by
      have : (fun j : Fin κ => Q'ᵀ j) = b ∘ e := by
        funext j; ext i; simp [Q', Q]
      rw [this]
      exact b.linearIndependent.comp e e.injective
    have := (Matrix.linearIndependent_row_iff_isUnit (A := Q'ᵀ)).mp hli
    rwa [Matrix.isUnit_iff_isUnit_det, det_transpose] at this
  set QX : Matrix (Fin κ) (Fin κ) L⟦X⟧ := Q'.map (C (R := L))
  have hQX : IsUnit QX.det := by
    have e : QX.det = C (R := L) Q'.det := (RingHom.map_det _ _).symm
    rw [e]; exact hQ'.map _
  -- columns of `A QX` in the kernel part are divisible by `X`
  set S : Finset (Fin κ) := Finset.univ.filter fun j => (e j).isLeft
  have hS : S.card = finrank L K₀ := by
    have : S = (Finset.univ.filter fun j : Fin (finrank L K₀) ⊕ Fin c => j.isLeft).map e.symm.toEmbedding := by
      ext j; simp [S]
    rw [this, Finset.card_map]
    have h2 : (Finset.univ.filter fun j : Fin (finrank L K₀) ⊕ Fin c => j.isLeft) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext j; cases j <;> simp
    rw [h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcol : ∀ i, ∀ j ∈ S, constantCoeff (R := L) ((A * QX) i j) = 0 := by
    intro i j hj
    have hj' : (e j).isLeft := (Finset.mem_filter.mp hj).2
    obtain ⟨k, hk⟩ : ∃ k, e j = Sum.inl k := by
      cases h : e j with
      | inl k => exact ⟨k, rfl⟩
      | inr k => rw [h] at hj'; simp at hj'
    have hker : A₀ *ᵥ b (Sum.inl k) = 0 := hb k
    have := congrFun hker i
    simp only [Matrix.mul_apply, map_sum, map_mul, QX, Matrix.map_apply, constantCoeff_C]
    simpa [mulVec, dotProduct, A₀, Q', Q, hk] using this
  -- factor `X` out of those columns
  set B : Matrix (Fin κ) (Fin κ) L⟦X⟧ := Matrix.of fun i j =>
    if j ∈ S then PowerSeries.mk (fun n => coeff (n + 1) ((A * QX) i j)) else (A * QX) i j
  have hB : A * QX = B * diagonal (fun j => if j ∈ S then X else 1) := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal]
    simp only [B, of_apply]
    split_ifs with hj
    · have h0 := hcol i j hj
      rw [mul_comm]
      refine PowerSeries.ext (R := L) fun n => ?_
      rcases n with _ | n
      · simp [h0]
      · rw [coeff_succ_X_mul, coeff_mk]
    · rw [mul_one]
  have hdet : (A * QX).det = B.det * X ^ finrank L K₀ := by
    rw [hB, det_mul, det_diagonal, ← hS, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h1 : (X : L⟦X⟧) ^ finrank L K₀ ∣ A.det * QX.det := by rw [← det_mul, hdet]; exact dvd_mul_left _ _
  have h2 : (X : L⟦X⟧) ^ finrank L K₀ ∣ A.det := hQX.dvd_mul_right.mp h1
  exact (pow_dvd_pow _ hd).trans h2

end QA
