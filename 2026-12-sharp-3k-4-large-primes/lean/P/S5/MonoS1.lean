import P.S5.SymTransfer
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# S5/MonoS1 — the minors `δ_s = det(E_i(y_{s j}))` and their symmetric combinations

For (S) of `MonodromyTransfer`: `piP = ∏_{s : ι ↪ Fin N} δ_s` and the coefficients of
`fP = ∏_s (X − δ_s)` are symmetric in `y` (a permutation of `Fin N` permutes the injections `s`), and
`δ_s` evaluates to the minor of the evaluation matrix at the specialized roots (`eval_deltaP`).
`exists_minor_of_rows_indep`: a matrix with independent rows has a nonzero maximal minor.
-/

open Polynomial

noncomputable section

namespace Circle.S5c

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `δ_s(y) = det(E_i(y_{s j}))` -/
def deltaP {N : ℕ} (E : ι → R[X]) (s : ι ↪ Fin N) : MvPolynomial (Fin N) R :=
  (Matrix.of fun i j : ι => (E i).eval₂ MvPolynomial.C (MvPolynomial.X (s j))).det

theorem rename_deltaP {N : ℕ} (E : ι → R[X]) (s : ι ↪ Fin N) (τ : Equiv.Perm (Fin N)) :
    MvPolynomial.rename τ (deltaP E s) = deltaP E (s.trans τ.toEmbedding) := by
  unfold deltaP
  rw [← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun r => by simp
  · simp

/-- the reindexing of injections by a permutation -/
def embPerm {N : ℕ} (τ : Equiv.Perm (Fin N)) : (ι ↪ Fin N) ≃ (ι ↪ Fin N) where
  toFun s := s.trans τ.toEmbedding
  invFun s := s.trans τ.symm.toEmbedding
  left_inv s := by ext; simp
  right_inv s := by ext; simp

/-- `∏_s δ_s` -/
def piP {N : ℕ} (E : ι → R[X]) : MvPolynomial (Fin N) R := ∏ s : ι ↪ Fin N, deltaP E s

theorem piP_symm {N : ℕ} (E : ι → R[X]) : (piP (N := N) E).IsSymmetric := fun τ => by
  unfold piP
  rw [map_prod]
  simp_rw [rename_deltaP]
  exact Fintype.prod_equiv (embPerm τ) _ _ (fun s => rfl)

/-- `∏_s (X − δ_s)` -/
def fP {N : ℕ} (E : ι → R[X]) : (MvPolynomial (Fin N) R)[X] :=
  ∏ s : ι ↪ Fin N, (X - C (deltaP E s))

theorem fP_coeff_symm {N : ℕ} (E : ι → R[X]) (j : ℕ) : ((fP (N := N) E).coeff j).IsSymmetric :=
  fun τ => by
  have h : (fP (N := N) E).map (MvPolynomial.rename τ : MvPolynomial (Fin N) R →ₐ[R] _).toRingHom =
      fP E := by
    unfold fP
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Fintype.prod_equiv (embPerm τ) _ _ (fun s => ?_)
    rw [show (MvPolynomial.rename τ : MvPolynomial (Fin N) R →ₐ[R] _).toRingHom (deltaP E s) =
      MvPolynomial.rename τ (deltaP E s) from rfl, rename_deltaP]
    rfl
  have := congrArg (fun p : (MvPolynomial (Fin N) R)[X] => p.coeff j) h
  simpa [Polynomial.coeff_map] using this

theorem eval_deltaP {F : Type*} [Field F] {N : ℕ} (ψ : R →+* F) (ρ : Fin N → F) (E : ι → R[X])
    (s : ι ↪ Fin N) : MvPolynomial.eval ρ ((deltaP E s).map ψ) =
      (Matrix.of fun i j : ι => ((E i).map ψ).eval (ρ (s j))).det := by
  rw [MvPolynomial.eval_map, deltaP, ← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [Polynomial.hom_eval₂, MvPolynomial.eval₂Hom_comp_C, MvPolynomial.eval₂Hom_X',
    Polynomial.eval_map]

theorem eval_fP {F : Type*} [Field F] {N : ℕ} (ψ : R →+* F) (ρ : Fin N → F) (E : ι → R[X]) :
    (fP (N := N) E).map ((MvPolynomial.eval ρ).comp (MvPolynomial.map ψ)) =
      ∏ s : ι ↪ Fin N, (X - C (MvPolynomial.eval ρ ((deltaP E s).map ψ))) := by
  unfold fP
  rw [Polynomial.map_prod]
  simp

theorem eval_piP {F : Type*} [Field F] {N : ℕ} (ψ : R →+* F) (ρ : Fin N → F) (E : ι → R[X]) :
    MvPolynomial.eval ρ ((piP (N := N) E).map ψ) =
      ∏ s : ι ↪ Fin N, MvPolynomial.eval ρ ((deltaP E s).map ψ) := by
  unfold piP
  rw [map_prod, map_prod]

/-- a matrix with independent rows has a nonzero maximal minor -/
theorem exists_minor_of_rows_indep {F : Type*} [Field F] {N : ℕ} (A : Matrix ι (Fin N) F)
    (h : ∀ c : ι → F, Matrix.vecMul c A = 0 → c = 0) :
    ∃ s : ι ↪ Fin N, (A.submatrix id s).det ≠ 0 := by
  classical
  let cols : Fin N → (ι → F) := fun j i => A i j
  have hspan : Submodule.span F (Set.range cols) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let c : ι → F := fun i => f (Pi.single i 1)
    have hfc : ∀ v, f v = ∑ i, c i * v i := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      simp only [c, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    have hc : Matrix.vecMul c A = 0 := by
      funext j
      have := hle (Submodule.subset_span ⟨j, rfl⟩)
      rw [LinearMap.mem_ker, hfc] at this
      simpa [Matrix.vecMul, dotProduct, cols] using this
    apply hf0
    refine LinearMap.ext fun v => ?_
    rw [hfc, h c hc]
    simp
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F cols
  haveI : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = Fintype.card ι := by
    have h1 := finrank_span_eq_card hli
    rw [hsp, hspan, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨⟨fun i => a (e i), fun i j hij => e.injective (ha hij)⟩, ?_⟩
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv0
  have hli' := (linearIndependent_equiv e).mpr hli
  have : ∑ j, v j • (cols ∘ a) (e j) = 0 := by
    funext i
    have h' := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply] at h'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, cols, Pi.zero_apply]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h'
    exact mul_comm _ _
  exact funext (Fintype.linearIndependent_iff.mp hli' v this)

end Circle.S5c
