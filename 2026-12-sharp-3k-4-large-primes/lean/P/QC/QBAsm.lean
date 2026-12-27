import P.QC.QBLat
import P.LibBundle.Minor

/-!
# QC/QBAsm — the bundle step, abstract assembly (Mathlib only)

* `const_span`: if `W = N·G` over `K[T,T⁻¹]`, the rows of `W` are independent over the fraction field and every
  Plücker coordinate of `N` is `c_f T^α`, then the row space of `W` is spanned by vectors `u_j·G` with `u_j` constant
  (and these lie in the row space) — the last sentence of the bundle step of `lem:w3-response` (l.276–277).
* `block_frame`, `block_lattice`: gluing the frames and the lattices of the three lists (`G = ⊕ G_i`).
-/

open LaurentPolynomial Circle.QC

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace QBun

section Const

variable {K : Type*} [Field K] {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem const_span (φ : K[T;T⁻¹] →+* F) (hφ : Function.Injective φ)
    (N W : Matrix (Fin r) ι K[T;T⁻¹]) (G : Matrix ι ι K[T;T⁻¹]) (hW : W = N * G)
    (α : ℤ) (c : (Fin r → ι) → K) (hc : ∀ f, (N.submatrix id f).det = C (c f) * T α)
    (hind : LinearIndependent F (fun (j : Fin r) (a : ι) => φ (W j a))) :
    ∃ u : Fin r → ι → K,
      (∀ j, (fun a => φ (∑ a', C (u j a') * G a' a)) ∈
        Submodule.span F (Set.range fun (j : Fin r) (a : ι) => φ (W j a))) ∧
      ∀ i, (fun a => φ (W i a)) ∈
        Submodule.span F (Set.range fun (j : Fin r) (a : ι) => φ (∑ a', C (u j a') * G a' a)) := by
  classical
  -- a nonzero Plücker coordinate of `N`
  obtain ⟨f₀, hf₀⟩ : ∃ f₀, (N.submatrix id f₀).det ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hWz : ∀ g : Fin r → ι, (W.submatrix id g).det = 0 := by
      intro g
      rw [hW, det_mul_sub]
      exact Finset.sum_eq_zero fun f _ => by rw [hall f, mul_zero]
    obtain ⟨σ, -, hσ⟩ := LibBundle.exists_minor_ne_zero (K := F) (Matrix.of fun (a : ι) (j : Fin r) => φ (W j a))
      (by
        intro l hl
        rw [Fintype.linearIndependent_iff] at hind
        refine funext fun j => hind l ?_ j
        funext a
        have := congrFun hl a
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← this]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _)
    apply hσ
    have e : (Matrix.of fun (a : ι) (j : Fin r) => φ (W j a)).submatrix σ id =
        (φ.mapMatrix (W.submatrix id σ)).transpose := by
      ext i j; rfl
    rw [e, Matrix.det_transpose, ← RingHom.map_det, hWz, map_zero]
  have hc0 : c f₀ ≠ 0 := by
    intro h0; apply hf₀; rw [hc, h0, map_zero, zero_mul]
  have hTα : φ (T α) ≠ 0 := fun h => T_ne_zero (K := K) α (hφ (by rw [h, map_zero]))
  have hCc : φ (C (c f₀)) ≠ 0 := by
    intro h
    have h1 : C (c f₀) = (0 : K[T;T⁻¹]) := hφ (h.trans (map_zero φ).symm)
    have : (1 : K[T;T⁻¹]) = 0 := by
      rw [← map_one (C : K →+* K[T;T⁻¹]), ← mul_inv_cancel₀ hc0, map_mul, h1, zero_mul]
    exact one_ne_zero this
  set u : Fin r → ι → K := fun j a => c (Function.update f₀ j a) / c f₀ with hu
  set NF : Matrix (Fin r) ι F := N.map φ with hNF
  have hdetF : ∀ f, (NF.submatrix id f).det = φ (C (c f)) * φ (T α) := by
    intro f
    have : NF.submatrix id f = φ.mapMatrix (N.submatrix id f) := by ext i j; rfl
    rw [this, ← RingHom.map_det, hc, map_mul]
  set A : Matrix (Fin r) (Fin r) F := NF.submatrix id f₀ with hA
  have hAdet : A.det ≠ 0 := by rw [hA, hdetF]; exact mul_ne_zero hCc hTα
  have hN : ∀ i a, φ (N i a) = ∑ j, A i j * φ (C (u j a)) := by
    intro i a
    have h1 := cramer_rows NF f₀ hAdet i a
    have h2 : NF i a = φ (N i a) := rfl
    rw [← h2, h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [hdetF, hdetF, hu]
    have : φ (C (c (Function.update f₀ j a))) = φ (C (c (Function.update f₀ j a) / c f₀)) * φ (C (c f₀)) := by
      rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hc0]
    rw [this]
    field_simp
  set Y : Fin r → ι → F := fun j a => φ (∑ a', C (u j a') * G a' a) with hY
  have hWY : ∀ i a, φ (W i a) = ∑ j, A i j * Y j a := by
    intro i a
    rw [hW, Matrix.mul_apply, map_sum]
    simp only [hY, map_sum, map_mul, hN, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a' _ => by ring
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hAdet)
  refine ⟨u, fun j => ?_, fun i => ?_⟩
  · have e : (fun a => Y j a) = ∑ i, A⁻¹ j i • (fun a => φ (W i a)) := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hWY, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ j', ∑ i, A⁻¹ j i * (A i j' * Y j' a) = (A⁻¹ * A) j j' * Y j' a := by
        intro j'; rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [this, hinv, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    change (fun a => Y j a) ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have e : (fun a => φ (W i a)) = ∑ j, A i j • (fun a => Y j a) := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hWY]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Const

/-! ## gluing blocks -/

section Block

variable {R : Type*} [CommRing R] {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  (lam : ι → J)

theorem sum_block (b : ι) (F : ι → R) (hF : ∀ a, lam a ≠ lam b → F a = 0) :
    ∑ a, F a = ∑ a : {a // lam a = lam b}, F a.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun a => lam a = lam b) (by simp) F]
  symm
  apply Finset.sum_filter_of_ne
  intro a _ hne
  by_contra h
  exact hne (hF a h)

theorem block_frame (G : Matrix ι ι R) (hG : ∀ a' a, lam a' ≠ lam a → G a' a = 0) (c : ι → R)
    (A : ∀ l : J, Matrix {a // lam a = l} {a // lam a = l} R) (d : J → R)
    (h : ∀ l, (Matrix.of fun a' a : {a // lam a = l} => G a'.1 a.1) *
      (Matrix.of fun a b : {a // lam a = l} => c a.1 * A l a b) = d l • (1 : Matrix _ _ R)) :
    G * (Matrix.of fun a b => c a * (if h : lam a = lam b then
        A (lam b) ⟨a, h⟩ ⟨b, rfl⟩ * ∏ l' ∈ Finset.univ.erase (lam b), d l' else 0)) =
      (∏ l, d l) • (1 : Matrix ι ι R) := by
  ext a' b
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hl : lam a' = lam b
  · have key := congrFun (congrFun (h (lam b)) ⟨a', hl⟩) ⟨b, rfl⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at key
    rw [sum_block lam b _ (fun a ha => by rw [dif_neg ha, mul_zero, mul_zero])]
    have e : ∀ a : {a // lam a = lam b}, G a' a.1 * (c a.1 * (if h : lam a.1 = lam b then
        A (lam b) ⟨a.1, h⟩ ⟨b, rfl⟩ * ∏ l' ∈ Finset.univ.erase (lam b), d l' else 0)) =
        (G a' a.1 * (c a.1 * A (lam b) a ⟨b, rfl⟩)) * ∏ l' ∈ Finset.univ.erase (lam b), d l' := by
      intro a; rw [dif_pos a.2]; ring
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul, key]
    by_cases hab : a' = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, mul_one, mul_one, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    · rw [if_neg hab, if_neg (fun h => hab (congrArg Subtype.val h)), mul_zero, mul_zero, zero_mul]
  · have hab : a' ≠ b := fun h => hl (by rw [h])
    rw [if_neg hab, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : lam a = lam b
    · rw [hG a' a (fun h => hl (h.trans ha)), zero_mul]
    · rw [dif_neg ha, mul_zero, mul_zero]

theorem block_lattice (G : Matrix ι ι R) (hG : ∀ a' a, lam a' ≠ lam a → G a' a = 0) (y : ι → R)
    (h : ∀ l, ∃ n : {a // lam a = l} → R, ∀ a : {a // lam a = l}, y a.1 = ∑ a', n a' * G a'.1 a.1) :
    ∃ n : ι → R, ∀ a, y a = ∑ a', n a' * G a' a := by
  choose n hn using h
  have hcast : ∀ l (a' : {a // lam a = l}), n (lam a'.1) ⟨a'.1, rfl⟩ = n l a' := by
    rintro l ⟨a', rfl⟩; rfl
  refine ⟨fun a => n (lam a) ⟨a, rfl⟩, fun a => ?_⟩
  rw [sum_block lam a _ (fun a' ha' => by rw [hG a' a ha', mul_zero])]
  rw [hn (lam a) ⟨a, rfl⟩]
  refine Finset.sum_congr rfl fun a' _ => ?_
  show n (lam a) a' * G a'.1 a = n (lam a'.1) ⟨a'.1, rfl⟩ * G a'.1 a
  rw [hcast]

end Block

end QBun
