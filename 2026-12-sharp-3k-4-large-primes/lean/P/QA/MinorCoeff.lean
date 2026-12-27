import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Coeff

/-!
# QA/MinorCoeff — the lowest coefficients of the compressed minors of `[[0, δβ], [δγ, A + δa]]`

* `det_expand`: `det (Uᵀ M W) = Σ_{f,g} Π U Π W det M_{f,g}` (Cauchy–Binet over all index functions).
* `coeff_minor_dvd` (`lem:leadminor`, in the form used for `prop:w3-bounded`): with `A t = γ` and `q = |Y| + s`, the
  coefficient of `δ^{2s}` in `det (Uᵀ ℒ(δ) W)` is a combination of the products `det A · det (−β t)_{r,c}`; so it is
  divisible by `d₁ d₂` if `d₁ ∣ det A` and `d₂` divides all `s`-minors of `β t`.
-/

open Matrix Polynomial

noncomputable section

namespace QA

theorem det_expand_left {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {q : ℕ} (U : Matrix n (Fin q) R)
    (M : Matrix n (Fin q) R) : (Uᵀ * M).det = ∑ f : Fin q → n, (∏ i, U (f i) i) * (M.submatrix f id).det := by
  have h : Uᵀ * M = fun i => ∑ k, U k i • M k := by
    ext i j; simp [Matrix.mul_apply, Finset.sum_apply]
  have h1 := (detRowAlternating (n := Fin q) (R := R)).toMultilinearMap.map_sum
    (fun i k => U k i • M k)
  have h2 : (Uᵀ * M).det = (detRowAlternating (n := Fin q) (R := R)).toMultilinearMap fun i => ∑ k, U k i • M k := by
    rw [h]; rfl
  rw [h2, h1]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- **Cauchy–Binet over all index functions** -/
theorem det_expand {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {q : ℕ} (U W : Matrix n (Fin q) R)
    (M : Matrix n n R) : (Uᵀ * M * W).det =
      ∑ f : Fin q → n, ∑ g : Fin q → n, (∏ i, U (f i) i) * ((∏ i, W (g i) i) * (M.submatrix f g).det) := by
  rw [Matrix.mul_assoc, det_expand_left]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have h1 : (M * W).submatrix f id = (Wᵀ * (M.submatrix f id)ᵀ)ᵀ := by
    rw [transpose_mul, transpose_transpose, transpose_transpose]; rfl
  rw [h1, det_transpose, det_expand_left]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  rw [← det_transpose]; rfl

/-- an injective index function hitting `s` indices of `R'` and as many of `Y'` as there are, sorted -/
theorem exists_sort {R' Y' : Type*} [Fintype Y'] [DecidableEq Y'] {q s : ℕ} (f : Fin q → R' ⊕ Y')
    (hf : Function.Injective f) (hq : q = Fintype.card Y' + s)
    (hs : (Finset.univ.filter fun i => (f i).isLeft).card = s) :
    ∃ (e : Fin s ⊕ Y' ≃ Fin q) (r : Fin s → R'), ∀ x, f (e x) = Sum.map r id x := by
  classical
  let SL := {i : Fin q // (f i).isLeft}
  let SR := {i : Fin q // ¬ (f i).isLeft}
  have cL : Fintype.card SL = s := by rw [Fintype.card_subtype]; exact hs
  have cR : Fintype.card SR = Fintype.card Y' := by
    have := Fintype.card_subtype_compl (fun i : Fin q => (f i).isLeft)
    rw [Fintype.card_fin] at this
    change Fintype.card {i : Fin q // ¬ (f i).isLeft} = _
    rw [this]
    change q - Fintype.card SL = _
    omega
  have hR : ∀ i : SR, ∃ y, f i.1 = Sum.inr y := fun i => by
    have := i.2
    rcases h : f i.1 with a | y
    · rw [h] at this; simp at this
    · exact ⟨y, rfl⟩
  have hL : ∀ i : SL, ∃ a, f i.1 = Sum.inl a := fun i => by
    have := i.2
    rcases h : f i.1 with a | y
    · exact ⟨a, rfl⟩
    · rw [h] at this; simp at this
  choose y hy using hR
  choose a ha using hL
  have hinj : Function.Injective y := fun i j h => Subtype.ext (hf (by rw [hy, hy, h]))
  have hbij : Function.Bijective y := (Fintype.bijective_iff_injective_and_card y).mpr ⟨hinj, cR⟩
  let eR := Equiv.ofBijective y hbij
  let eL : Fin s ≃ SL := (Fintype.equivFinOfCardEq cL).symm
  refine ⟨(Equiv.sumCongr eL eR.symm).trans (Equiv.sumCompl fun i => ((f i).isLeft : Prop)), fun i => a (eL i),
    fun x => ?_⟩
  rcases x with i | z
  · exact ha (eL i)
  · have := hy (eR.symm z)
    have h2 : y (eR.symm z) = z := eR.apply_symm_apply z
    rw [h2] at this
    exact this

theorem det_submatrix_equiv_two {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e e' : n ≃ m) (M : Matrix m m R) {d : R} (h : d ∣ (M.submatrix e e').det) : d ∣ M.det := by
  have h1 : M.submatrix e e' = (M.submatrix e e).submatrix id (e'.trans e.symm) := by
    ext i j; simp
  rw [h1, det_permute', det_submatrix_equiv_self] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e'.trans e.symm)) with hs | hs <;> rw [hs] at h <;> simpa using h

section main

variable {O : Type*} [CommRing O] {R' Y' : Type*} [Fintype R'] [DecidableEq R'] [Fintype Y'] [DecidableEq Y']

/-- `ℒ(δ) = [[0, δβ], [δγ, A + δa]]` -/
def Lbl (β : Matrix R' Y' O) (γ : Matrix Y' R' O) (A a : Matrix Y' Y' O) : Matrix (R' ⊕ Y') (R' ⊕ Y') O[X] :=
  fromBlocks 0 ((X : O[X]) • β.map C) ((X : O[X]) • γ.map C) (A.map C + (X : O[X]) • a.map C)

/-- `[[0, β], [γ, A + δa]]` -/
def Nbl (β : Matrix R' Y' O) (γ : Matrix Y' R' O) (A a : Matrix Y' Y' O) : Matrix (R' ⊕ Y') (R' ⊕ Y') O[X] :=
  fromBlocks 0 (β.map C) (γ.map C) (A.map C + (X : O[X]) • a.map C)

/-- the weight of an index -/
def wt (x : R' ⊕ Y') : O[X] := if x.isLeft then X else 1

theorem Lbl_apply (β : Matrix R' Y' O) (γ : Matrix Y' R' O) (A a : Matrix Y' Y' O) (x y : R' ⊕ Y') :
    Lbl β γ A a x y = wt x * Nbl β γ A a x y * wt y := by
  rcases x with x | x <;> rcases y with y | y <;> simp [Lbl, Nbl, wt] <;> ring

/-- the determinant at `δ = 0` through `t` -/
theorem det_block_t {s : ℕ} (β : Matrix R' Y' O) (γ : Matrix Y' R' O) (A : Matrix Y' Y' O) (t : Matrix Y' R' O)
    (ht : A * t = γ) (r c : Fin s → R') :
    ((fromBlocks 0 β γ A).submatrix (Sum.map r id) (Sum.map c id)).det =
      (-((β * t).submatrix r c)).det * A.det := by
  have h1 : (fromBlocks 0 β γ A).submatrix (Sum.map r id) (Sum.map c id) =
      fromBlocks 0 (β.submatrix r id) (γ.submatrix id c) A := by
    ext x y; rcases x with x | x <;> rcases y with y | y <;> rfl
  have h2 : (fromBlocks (1 : Matrix (Fin s) (Fin s) O) 0 (-(t.submatrix id c)) (1 : Matrix Y' Y' O)).det = 1 := by
    rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
  rw [h1, ← mul_one (det _), ← h2, ← det_mul, fromBlocks_multiply]
  have h3 : γ.submatrix id c * (1 : Matrix (Fin s) (Fin s) O) + A * -(t.submatrix id c) = 0 := by
    rw [Matrix.mul_one, Matrix.mul_neg, ← ht]
    ext i j; simp [Matrix.mul_apply]
  rw [h3, det_fromBlocks_zero₂₁]
  congr 2
  · ext i j; simp [Matrix.mul_apply]
  · simp

/-- one minor -/
theorem coeff_minor_dvd_aux {q s : ℕ} (hq : q = Fintype.card Y' + s) (β : Matrix R' Y' O) (γ : Matrix Y' R' O)
    (A a : Matrix Y' Y' O) (t : Matrix Y' R' O) (ht : A * t = γ) {d₁ d₂ : O} (h₁ : d₁ ∣ A.det)
    (h₂ : ∀ r c : Fin s → R', d₂ ∣ ((β * t).submatrix r c).det) (f g : Fin q → R' ⊕ Y') :
    d₁ * d₂ ∣ ((Lbl β γ A a).submatrix f g).det.coeff (2 * s) := by
  classical
  by_cases hf : Function.Injective f
  swap
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hf
      obtain ⟨i, j, h, h'⟩ := hf; exact ⟨i, j, h, h'⟩
    rw [det_zero_of_row_eq hne (by funext k; simp [hij])]; simp
  by_cases hg : Function.Injective g
  swap
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, g i = g j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hg
      obtain ⟨i, j, h, h'⟩ := hg; exact ⟨i, j, h, h'⟩
    rw [det_zero_of_column_eq hne (by intro k; simp [hij])]; simp
  have hcount : ∀ f : Fin q → R' ⊕ Y', Function.Injective f →
      s ≤ (Finset.univ.filter fun i => (f i).isLeft).card := by
    intro f hf
    have h1 : (Finset.univ.filter fun i => ¬ (f i).isLeft).card ≤ Fintype.card Y' := by
      rw [← Finset.card_univ, ← Finset.card_map (Function.Embedding.inr (α := R') (β := Y')),
        ← Finset.card_map ⟨f, hf⟩]
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rcases h : f i with a | y
      · rw [h] at hi; simp at hi
      · simp
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) fun i => ((f i).isLeft : Prop)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hprod : ∀ f : Fin q → R' ⊕ Y', ∏ i, (wt (f i) : O[X]) = X ^ (Finset.univ.filter fun i => (f i).isLeft).card := by
    intro f
    simp only [wt]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hdet : ((Lbl β γ A a).submatrix f g).det =
      X ^ (Finset.univ.filter fun i => (f i).isLeft).card *
        (X ^ (Finset.univ.filter fun i => (g i).isLeft).card * ((Nbl β γ A a).submatrix f g).det) := by
    have e : (Lbl β γ A a).submatrix f g = Matrix.of fun i j => wt (f i) *
        (Matrix.of fun i j => wt (g j) * (Nbl β γ A a).submatrix f g i j) i j := by
      ext1 i j
      simp only [of_apply, submatrix_apply, Lbl_apply]; ring
    rw [e, det_mul_column, det_mul_row, hprod, hprod]
  rw [hdet, ← mul_assoc, ← pow_add, coeff_X_pow_mul']
  split_ifs with hle
  swap
  · exact dvd_zero _
  have c1 := hcount f hf
  have c2 := hcount g hg
  have c3 : 2 * s - ((Finset.univ.filter fun i => (f i).isLeft).card +
    (Finset.univ.filter fun i => (g i).isLeft).card) = 0 := by omega
  rw [c3, coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
  have h0 : (evalRingHom (0 : O)).mapMatrix ((Nbl β γ A a).submatrix f g) = (fromBlocks 0 β γ A).submatrix f g := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, submatrix_apply, Nbl]
    rcases f i with x | x <;> rcases g j with y | y <;> simp
  rw [h0]
  obtain ⟨e, r, he⟩ := exists_sort f hf hq (by omega)
  obtain ⟨e', c, he'⟩ := exists_sort g hg hq (by omega)
  refine det_submatrix_equiv_two e e' _ ?_
  have h3 : ((fromBlocks 0 β γ A).submatrix f g).submatrix e e' =
      (fromBlocks 0 β γ A).submatrix (Sum.map r id) (Sum.map c id) := by
    ext i j; simp only [submatrix_apply, he, he']
  rw [h3, det_block_t β γ A t ht, det_neg, mul_comm d₁]
  exact mul_dvd_mul (Dvd.dvd.mul_left (h₂ r c) _) h₁

/-- **the `δ^{2s}` coefficient of a compressed minor** -/
theorem coeff_minor_dvd {q s : ℕ} (hq : q = Fintype.card Y' + s) (β : Matrix R' Y' O) (γ : Matrix Y' R' O)
    (A a : Matrix Y' Y' O) (t : Matrix Y' R' O) (ht : A * t = γ) {d₁ d₂ : O} (h₁ : d₁ ∣ A.det)
    (h₂ : ∀ r c : Fin s → R', d₂ ∣ ((β * t).submatrix r c).det) (U W : Matrix (R' ⊕ Y') (Fin q) O) :
    d₁ * d₂ ∣ ((U.map C)ᵀ * Lbl β γ A a * W.map C).det.coeff (2 * s) := by
  rw [det_expand, finsetSum_coeff]
  refine Finset.dvd_sum fun f _ => ?_
  rw [finsetSum_coeff]
  refine Finset.dvd_sum fun g _ => ?_
  have e1 : ∏ i, (U.map C) (f i) i = C (∏ i, U (f i) i) := by simp [map_prod]
  have e2 : ∏ i, (W.map C) (g i) i = C (∏ i, W (g i) i) := by simp [map_prod]
  rw [e1, e2, coeff_C_mul, coeff_C_mul]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (coeff_minor_dvd_aux hq β γ A a t ht h₁ h₂ f g) _) _

end main

end QA
