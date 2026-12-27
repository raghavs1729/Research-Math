import P.QC.QBLat
import P.QC.GridDetCore

/-!
# S45/PIntGridAbs — abstract pieces of `PInt.gridData` (Mathlib only)

* `sum_block`, `block_frame` (as in the quarter's `QC/QBAsm.lean`), `block_glue`: gluing the blocks of `G = ⊕ G_l`.
* `LGrid.det_factor`: `det G_l = c T^k ∏_{ξ ∈ S} (T − ξ)`, `c ≠ 0`.
* `simple_glue`: if `det G_l = u_l ∏_{n < r_l} x_n`, `r_l ≤ N`, then for every `n₀` there is `A` with
  `G A = π (∏ u_l) ∏_{n < N, n ≠ n₀} x_n^{e_n}`, `π = 1` or `π = x_{n₀}` (`n₀ < N`).
* `coeff_lo_ne_zero`, `coeff_hi_ne_zero`, `Lo_of_lo`, `Hi_of_hi`.
-/

open LaurentPolynomial Circle.QC QBun

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Circle

namespace S45

namespace PInt

section Deg

variable {K : Type*} [Field K]

theorem Lo_of_lo (f : K[T;T⁻¹]) : Lo (lo f) f := by
  intro k hk
  have hs : f.coeff.support.Nonempty := ⟨k, hk⟩
  simp only [lo, dif_pos hs]
  exact Finset.min'_le _ _ hk

theorem Hi_of_hi (f : K[T;T⁻¹]) : Hi (hi f) f := by
  intro k hk
  have hs : f.coeff.support.Nonempty := ⟨k, hk⟩
  simp only [hi, dif_pos hs]
  exact Finset.le_max' _ _ hk

theorem coeff_lo_ne_zero {f : K[T;T⁻¹]} (hf : f ≠ 0) : f.coeff (lo f) ≠ 0 := by
  have hs := support_nonempty hf
  simp only [lo, dif_pos hs]
  exact Finsupp.mem_support_iff.1 (Finset.min'_mem _ _)

theorem coeff_hi_ne_zero {f : K[T;T⁻¹]} (hf : f ≠ 0) : f.coeff (hi f) ≠ 0 := by
  have hs := support_nonempty hf
  simp only [hi, dif_pos hs]
  exact Finsupp.mem_support_iff.1 (Finset.max'_mem _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det G = c T^k ∏_{ξ ∈ S} (T − ξ)` with `c ≠ 0` -/
theorem det_factor {G : Matrix ι ι K[T;T⁻¹]} {B E : ι → ℤ} {S : Finset Kˣ} (h : LGrid G B E S) :
    ∃ (c : K) (k : ℤ), c ≠ 0 ∧ G.det = C c * T k * piS S := by
  obtain ⟨v, hv, hv0, hv1, hv2⟩ := h.det_eq
  have hvC : v = C (v.coeff 0) * T 0 := eq_C_mul_T hv0 (α := 0) (by omega) (by omega)
  have hc : v.coeff 0 ≠ 0 := fun h0 => hv0 (by rw [hvC, h0, map_zero, zero_mul])
  refine ⟨v.coeff 0, ∑ a, B a, hc, ?_⟩
  have h1 : (LGrid.shift G B).det = G.det * T (-∑ a, B a) := LGrid.det_shift B
  have h2 : G.det = (LGrid.shift G B).det * T (∑ a, B a) := by
    rw [h1, mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one]
  rw [h2, hv]
  conv_lhs => rw [hvC]
  rw [T_zero, mul_one]
  ring

end Deg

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

/-- gluing right inverses up to scalars: `G_l A_l = D_l`, `D_l M_l = tot` for all `l` -/
theorem block_glue (G : Matrix ι ι R) (hG : ∀ a' a, lam a' ≠ lam a → G a' a = 0)
    (A : ∀ l : J, Matrix {a // lam a = l} {a // lam a = l} R) (D M : J → R) (tot : R)
    (h : ∀ l, (Matrix.of fun a' a : {a // lam a = l} => G a'.1 a.1) * A l = D l • (1 : Matrix _ _ R))
    (hM : ∀ l, D l * M l = tot) :
    G * (Matrix.of fun a b => if h : lam a = lam b then A (lam b) ⟨a, h⟩ ⟨b, rfl⟩ * M (lam b) else 0) =
      tot • (1 : Matrix ι ι R) := by
  ext a' b
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hl : lam a' = lam b
  · have key := congrFun (congrFun (h (lam b)) ⟨a', hl⟩) ⟨b, rfl⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at key
    rw [sum_block lam b _ (fun a ha => by rw [dif_neg ha, mul_zero])]
    have e : ∀ a : {a // lam a = lam b}, G a' a.1 * (if h : lam a.1 = lam b then
        A (lam b) ⟨a.1, h⟩ ⟨b, rfl⟩ * M (lam b) else 0) =
        (G a' a.1 * A (lam b) a ⟨b, rfl⟩) * M (lam b) := by
      intro a; rw [dif_pos a.2]; ring
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul, key]
    by_cases hab : a' = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, mul_one, mul_one, hM]
    · rw [if_neg hab, if_neg (fun h => hab (congrArg Subtype.val h)), mul_zero, mul_zero, zero_mul]
  · have hab : a' ≠ b := fun h => hl (by rw [h])
    rw [if_neg hab, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : lam a = lam b
    · rw [hG a' a (fun h => hl (h.trans ha)), zero_mul]
    · rw [dif_neg ha, mul_zero]

/-- simple zeros: removing one factor `x_{n₀}` from all block determinants at once -/
theorem simple_glue (G : Matrix ι ι R) (hG : ∀ a' a, lam a' ≠ lam a → G a' a = 0) (u : J → R) (x : ℕ → R)
    (r : J → ℕ) (N : ℕ) (hr : ∀ l, r l ≤ N)
    (hdet : ∀ l, (Matrix.of fun a' a : {a // lam a = l} => G a'.1 a.1).det =
      u l * ∏ n ∈ Finset.range (r l), x n) (n₀ : ℕ) :
    ∃ (A : Matrix ι ι R) (π : R) (e : ℕ → ℕ),
      G * A = (π * ((∏ l, u l) * ∏ n ∈ (Finset.range N).erase n₀, x n ^ e n)) • (1 : Matrix ι ι R) ∧
      (π = 1 ∨ (n₀ < N ∧ π = x n₀)) := by
  classical
  set d' : J → R := fun l => u l * ∏ n ∈ (Finset.range (r l)).erase n₀, x n with hd'
  set π : R := if ∃ l, n₀ < r l then x n₀ else 1 with hπ
  set ρ : J → R := fun l => if n₀ < r l then 1 else π with hρ
  have hdet' : ∀ l, (Matrix.of fun a' a : {a // lam a = l} => G a'.1 a.1).det * ρ l = π * d' l := by
    intro l
    rw [hdet l]
    by_cases hn : n₀ < r l
    · have hπ' : π = x n₀ := if_pos ⟨l, hn⟩
      simp only [hρ, if_pos hn, hd']
      rw [hπ', ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hn)]
      ring
    · simp only [hρ, if_neg hn, hd']
      rw [Finset.erase_eq_of_notMem (by simpa using hn)]
      ring
  have he : ∀ l, ∏ n ∈ (Finset.range (r l)).erase n₀, x n =
      ∏ n ∈ (Finset.range N).erase n₀, x n ^ (if n < r l then 1 else 0) := by
    intro l
    have hs : (Finset.range (r l)).erase n₀ = ((Finset.range N).erase n₀).filter (fun n => n < r l) := by
      ext n
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]
      have := hr l
      omega
    rw [hs, Finset.prod_filter]
    refine Finset.prod_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hprod : ∏ l, d' l =
      (∏ l, u l) * ∏ n ∈ (Finset.range N).erase n₀, x n ^ (∑ l : J, if n < r l then 1 else 0) := by
    simp only [hd']
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_congr rfl fun l _ => he l, Finset.prod_comm]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have key := block_glue lam G hG
      (fun l => ρ l • (Matrix.of fun a' a : {a // lam a = l} => G a'.1 a.1).adjugate)
      (fun l => π * d' l) (fun l => ∏ l' ∈ Finset.univ.erase l, d' l') (π * ∏ l, d' l)
      (fun l => by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm (ρ l), hdet'])
      (fun l => by rw [mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ l)])
  rw [hprod] at key
  refine ⟨_, π, fun n => ∑ l : J, if n < r l then 1 else 0, key, ?_⟩
  · by_cases hex : ∃ l, n₀ < r l
    · obtain ⟨l, hl⟩ := hex
      exact Or.inr ⟨lt_of_lt_of_le hl (hr l), if_pos ⟨l, hl⟩⟩
    · exact Or.inl (if_neg hex)

end Block

end PInt

end S45

end Circle
