import P.QC.LaurentDeg
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# QC/QBCore — the bundle step of `lem:w3-response`, abstract core (Mathlib only)

Source: `w3-orbit.tex`, proof of `lem:w3-response`, l.270–277: "`G^{-t}` is an injective map of `𝒰_Q` into the
trivial bundle; each line summand has degree `≤ 0`; by `lem:w3-degU` all have degree `0`; so `𝒰_Q` is spanned by
global sections whose images are constant vectors".

With the degree of `𝒰_Q` encoded by Plücker coordinates (`DegNonneg`), no splitting theorem is needed:
if `W = N·G` with `N` regular on `𝔾_m`, the frames of `G` at `0`, `∞` bound the Plücker coordinates of `N` by those of
`W`; degree `≥ 0` then forces every Plücker coordinate of `N` to be `c_f T^α` with `c_f` constant
(`plucker_const`), and Cramer's rule (`cramer_rows`) writes the rows of `N` through constant vectors.
-/

open LaurentPolynomial Circle.QC

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace QBun

variable {K : Type*} [Field K]

/-- all exponents of `f` are `≥ a` -/
def Lo (a : ℤ) (f : K[T;T⁻¹]) : Prop := ∀ k ∈ f.coeff.support, a ≤ k

/-- all exponents of `f` are `≤ b` -/
def Hi (b : ℤ) (f : K[T;T⁻¹]) : Prop := ∀ k ∈ f.coeff.support, k ≤ b

theorem Lo.zero (a : ℤ) : Lo a (0 : K[T;T⁻¹]) := by intro k hk; simp at hk
theorem Hi.zero (a : ℤ) : Hi a (0 : K[T;T⁻¹]) := by intro k hk; simp at hk

theorem Lo.add {a : ℤ} {f g : K[T;T⁻¹]} (hf : Lo a f) (hg : Lo a g) : Lo a (f + g) := by
  intro k hk
  rcases Finset.mem_union.1 (Finsupp.support_add hk) with h | h
  · exact hf k h
  · exact hg k h

theorem Hi.add {a : ℤ} {f g : K[T;T⁻¹]} (hf : Hi a f) (hg : Hi a g) : Hi a (f + g) := by
  intro k hk
  rcases Finset.mem_union.1 (Finsupp.support_add hk) with h | h
  · exact hf k h
  · exact hg k h

theorem Lo.sum {ι : Type*} (s : Finset ι) {a : ℤ} (f : ι → K[T;T⁻¹]) (h : ∀ i ∈ s, Lo a (f i)) :
    Lo a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lo.zero a
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Hi.sum {ι : Type*} (s : Finset ι) {a : ℤ} (f : ι → K[T;T⁻¹]) (h : ∀ i ∈ s, Hi a (f i)) :
    Hi a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Hi.zero a
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Lo.mul {a c : ℤ} {f g : K[T;T⁻¹]} (hf : Lo a f) (hg : Lo c g) : Lo (a + c) (f * g) := by
  classical
  intro k hk
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hk)
  have h1 := hf i hi
  have h3 := hg j hj
  omega

theorem Hi.mul {a c : ℤ} {f g : K[T;T⁻¹]} (hf : Hi a f) (hg : Hi c g) : Hi (a + c) (f * g) := by
  classical
  intro k hk
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hk)
  have h1 := hf i hi
  have h3 := hg j hj
  omega

theorem Lo.one : Lo 0 (1 : K[T;T⁻¹]) := by
  intro k hk
  rw [← T_zero, Finsupp.mem_support_iff, LaurentPolynomial.T_apply] at hk
  by_contra hne
  exact hk (if_neg (by omega))

theorem Hi.one : Hi 0 (1 : K[T;T⁻¹]) := by
  intro k hk
  rw [← T_zero, Finsupp.mem_support_iff, LaurentPolynomial.T_apply] at hk
  by_contra hne
  exact hk (if_neg (by omega))

theorem Lo.prod {ι : Type*} (s : Finset ι) (f : ι → K[T;T⁻¹]) (h : ∀ i ∈ s, Lo 0 (f i)) :
    Lo 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lo.one (K := K)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    simpa using (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Hi.prod {ι : Type*} (s : Finset ι) (f : ι → K[T;T⁻¹]) (h : ∀ i ∈ s, Hi 0 (f i)) :
    Hi 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Hi.one (K := K)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    simpa using (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem lo_pow_zero {d : K[T;T⁻¹]} (hd : d ≠ 0) (h0 : lo d = 0) (n : ℕ) : lo (d ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← T_zero]
    have := lo_mul_T (K := K) (f := 1) one_ne_zero 0
    have h1 : lo (1 : K[T;T⁻¹]) = 0 := by
      apply le_antisymm
      · have hs := support_nonempty (K := K) (f := 1) one_ne_zero
        simp only [lo, dif_pos hs]
        refine Finset.min'_le _ _ ?_
        rw [Finsupp.mem_support_iff, ← T_zero, LaurentPolynomial.T_apply]; simp
      · exact le_lo one_ne_zero Lo.one
    rw [T_zero]; exact h1
  | succ n ih => rw [pow_succ, lo_mul (pow_ne_zero _ hd) hd, ih, h0, add_zero]

theorem hi_pow_zero {d : K[T;T⁻¹]} (hd : d ≠ 0) (h0 : hi d = 0) (n : ℕ) : hi (d ^ n) = 0 := by
  induction n with
  | zero =>
    have h1 : hi (1 : K[T;T⁻¹]) = 0 := by
      apply le_antisymm
      · exact hi_le one_ne_zero Hi.one
      · have hs := support_nonempty (K := K) (f := 1) one_ne_zero
        simp only [hi, dif_pos hs]
        refine Finset.le_max' _ _ ?_
        rw [Finsupp.mem_support_iff, ← T_zero, LaurentPolynomial.T_apply]; simp
    rw [pow_zero]; exact h1
  | succ n ih => rw [pow_succ, hi_mul (pow_ne_zero _ hd) hd, ih, h0, add_zero]

theorem prod_T {ι : Type*} (s : Finset ι) (c : ι → ℤ) : ∏ i ∈ s, (T (c i) : K[T;T⁻¹]) = T (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, T_add]

/-- a nonzero Laurent polynomial with `lo = hi = α` is `c T^α` -/
theorem eq_C_mul_T {x : K[T;T⁻¹]} (hx : x ≠ 0) {α : ℤ} (h1 : α ≤ lo x) (h2 : hi x ≤ α) :
    x = C (x.coeff α) * T α := by
  have hs := support_nonempty hx
  ext k
  rw [coeff_mul_T]
  by_cases hk : k = α
  · subst hk; rw [sub_self, LaurentPolynomial.C_apply, if_pos rfl]
  · rw [LaurentPolynomial.C_apply, if_neg (by omega)]
    by_contra hne
    have hm : k ∈ x.coeff.support := Finsupp.mem_support_iff.2 hne
    have e1 : lo x ≤ k := by simp only [lo, dif_pos hs]; exact Finset.min'_le _ _ hm
    have e2 : k ≤ hi x := by simp only [hi, dif_pos hs]; exact Finset.le_max' _ _ hm
    omega

/-! ## multilinear expansion -/

section Expand

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem det_mul_sub (W : Matrix (Fin r) ι R) (Z : Matrix ι ι R) (f : Fin r → ι) :
    ((W * Z).submatrix id f).det = ∑ g : Fin r → ι, (∏ k, Z (g k) (f k)) * (W.submatrix id g).det := by
  simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Finset.prod_univ_sum,
    Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- **Cramer**: the rows of `N` are combinations, with an invertible coefficient matrix, of the rows
`(det N_{f₀[j ↦ a]} / det N_{f₀})_a` -/
theorem cramer_rows {F : Type*} [Field F] (N : Matrix (Fin r) ι F) (f₀ : Fin r → ι)
    (hdet : (N.submatrix id f₀).det ≠ 0) (i : Fin r) (a : ι) :
    N i a = ∑ j, N i (f₀ j) * ((N.submatrix id (Function.update f₀ j a)).det / (N.submatrix id f₀).det) := by
  set A := N.submatrix id f₀ with hA
  have h := Matrix.mulVec_cramer A (fun i => N i a)
  have hc : ∀ j, Matrix.cramer A (fun i => N i a) j = (N.submatrix id (Function.update f₀ j a)).det := by
    intro j
    rw [Matrix.cramer_apply]
    congr 1
    ext i' k
    simp only [Matrix.updateCol_apply, Matrix.submatrix_apply, id_eq, hA, Function.update_apply]
    split_ifs <;> rfl
  have h2 := congrFun h i
  simp only [Matrix.mulVec, dotProduct, hc, Pi.smul_apply, smul_eq_mul] at h2
  rw [eq_comm, ← mul_right_inj' hdet, ← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd' : (N.submatrix id f₀).det ≠ 0 := hdet
  simp only [hA, Matrix.submatrix_apply, id_eq]
  field_simp

end Expand

/-! ## the Plücker coordinates of `N` are monomials -/

section Plucker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- the identity behind both frames -/
theorem frame_id (N W : Matrix (Fin r) ι K[T;T⁻¹]) (G A : Matrix ι ι K[T;T⁻¹]) (B : ι → ℤ) (d : K[T;T⁻¹])
    (hW : W = N * G) (hGA : G * (Matrix.of fun a b => T (-B a) * A a b) = d • (1 : Matrix ι ι K[T;T⁻¹]))
    (f : Fin r → ι) :
    d ^ r * (N.submatrix id f).det =
      ∑ g : Fin r → ι, (∏ k, A (g k) (f k)) * (T (-∑ k, B (g k)) * (W.submatrix id g).det) := by
  have h1 : W * (Matrix.of fun a b => T (-B a) * A a b) = d • N := by
    rw [hW, Matrix.mul_assoc, hGA, Matrix.mul_smul, Matrix.mul_one]
  have h2 : ((d • N).submatrix id f).det = d ^ r * (N.submatrix id f).det := by
    have : (d • N).submatrix id f = d • N.submatrix id f := rfl
    rw [this, Matrix.det_smul, Fintype.card_fin]
  rw [← h2, ← h1, det_mul_sub]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, prod_T, Finset.sum_neg_distrib]
  ring

theorem lo_bound (N W : Matrix (Fin r) ι K[T;T⁻¹]) (G A : Matrix ι ι K[T;T⁻¹]) (B : ι → ℤ) (d : K[T;T⁻¹])
    (α : ℤ) (hW : W = N * G)
    (hGA : G * (Matrix.of fun a b => T (-B a) * A a b) = d • (1 : Matrix ι ι K[T;T⁻¹]))
    (hA : ∀ a b, Lo 0 (A a b)) (hd : d ≠ 0) (hd0 : lo d = 0)
    (hα : ∀ g : Fin r → ι, Lo α (T (-∑ k, B (g k)) * (W.submatrix id g).det))
    (f : Fin r → ι) (hf : (N.submatrix id f).det ≠ 0) : α ≤ lo (N.submatrix id f).det := by
  have hid := frame_id N W G A B d hW hGA f
  have hL : Lo α (d ^ r * (N.submatrix id f).det) := by
    rw [hid]
    refine Lo.sum _ _ fun g _ => ?_
    simpa using (Lo.prod Finset.univ (fun k => A (g k) (f k)) fun k _ => hA _ _).mul (hα g)
  have hne : d ^ r * (N.submatrix id f).det ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) hf
  have := le_lo hne hL
  rwa [lo_mul (pow_ne_zero _ hd) hf, lo_pow_zero hd hd0, zero_add] at this

theorem hi_bound (N W : Matrix (Fin r) ι K[T;T⁻¹]) (G A : Matrix ι ι K[T;T⁻¹]) (E : ι → ℤ) (d : K[T;T⁻¹])
    (β : ℤ) (hW : W = N * G)
    (hGA : G * (Matrix.of fun a b => T (-E a) * A a b) = d • (1 : Matrix ι ι K[T;T⁻¹]))
    (hA : ∀ a b, Hi 0 (A a b)) (hd : d ≠ 0) (hd0 : hi d = 0)
    (hβ : ∀ g : Fin r → ι, Hi β (T (-∑ k, E (g k)) * (W.submatrix id g).det))
    (f : Fin r → ι) (hf : (N.submatrix id f).det ≠ 0) : hi (N.submatrix id f).det ≤ β := by
  have hid := frame_id N W G A E d hW hGA f
  have hL : Hi β (d ^ r * (N.submatrix id f).det) := by
    rw [hid]
    refine Hi.sum _ _ fun g _ => ?_
    simpa using (Hi.prod Finset.univ (fun k => A (g k) (f k)) fun k _ => hA _ _).mul (hβ g)
  have hne : d ^ r * (N.submatrix id f).det ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) hf
  have := hi_le hne hL
  rwa [hi_mul (pow_ne_zero _ hd) hf, hi_pow_zero hd hd0, zero_add] at this

/-- **degree `≥ 0` ⇒ constant Plücker vector**: with frames at `0` (`A⁰`, `d⁰`, exponents `B`) and at `∞`
(`A^∞`, `d^∞`, exponents `E`), if the Plücker coordinates of `W = N·G` have orders `≥ α + Σ B` at `0` and
degrees `≤ β + Σ E` with `β ≤ α`, every Plücker coordinate of `N` is `c T^α` -/
theorem plucker_const (N W : Matrix (Fin r) ι K[T;T⁻¹]) (G A0 Ai : Matrix ι ι K[T;T⁻¹]) (B E : ι → ℤ)
    (d0 di : K[T;T⁻¹]) (α β : ℤ) (hαβ : β ≤ α) (hW : W = N * G)
    (hGA0 : G * (Matrix.of fun a b => T (-B a) * A0 a b) = d0 • (1 : Matrix ι ι K[T;T⁻¹]))
    (hA0 : ∀ a b, Lo 0 (A0 a b)) (hd0 : d0 ≠ 0) (hd00 : lo d0 = 0)
    (hGAi : G * (Matrix.of fun a b => T (-E a) * Ai a b) = di • (1 : Matrix ι ι K[T;T⁻¹]))
    (hAi : ∀ a b, Hi 0 (Ai a b)) (hdi : di ≠ 0) (hdi0 : hi di = 0)
    (hα : ∀ g : Fin r → ι, Lo α (T (-∑ k, B (g k)) * (W.submatrix id g).det))
    (hβ : ∀ g : Fin r → ι, Hi β (T (-∑ k, E (g k)) * (W.submatrix id g).det))
    (f : Fin r → ι) : ∃ c : K, (N.submatrix id f).det = C c * T α := by
  by_cases hf : (N.submatrix id f).det = 0
  · exact ⟨0, by rw [hf, map_zero, zero_mul]⟩
  · have h1 := lo_bound N W G A0 B d0 α hW hGA0 hA0 hd0 hd00 hα f hf
    have h2 := hi_bound N W G Ai E di β hW hGAi hAi hdi hdi0 hβ f hf
    exact ⟨_, eq_C_mul_T hf h1 (h2.trans hαβ)⟩

end Plucker

end QBun
