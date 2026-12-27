import P.QC.GridDetCore

/-!
# QD/QD3Run — the run identity behind `lem:w2-inputs` (c)

Source: `w2-a6.tex` l.700–733 (`lem:w2-inputs` (c) and its proof). On the abstract one-list grid (`QC.GridDetCore`:
runs `[B_a, E_a]`, digits `U`, `q` a primitive `Q`-th root of unity, `d_u = 1/D'(u)`), with
`𝓑(Z) = ∏_a (Z − q^{B_a})`, `𝓔(Z) = ∏_a (Z − q^{E_a})`, `N = |U|`:

* `prod_shift_digU`: `∏_{w∈U} f(w−1) · ∏_a f(E_a) = ∏_{w∈U} f(w) · ∏_a f(B_a − 1)` (telescoping along each run);
* **`dPr_succ`**: for `u, u+1 ∈ U`, `q D'(u+1) 𝓔(q^u) = q^N D'(u) ∏_a (q^u − q^{B_a−1})` (the source's
  `q D_i'(q^{u+1}) = q^N D_i'(q^u) R(q^u)`);
* **`run_identity`**: for every run `a` and `T ≠ 0`,
  `Σ_{u∈[B_a,E_a]} 𝓑(q^u) d_u T^u = q^{m+1−N} T Σ_{u∈[B_a,E_a]} 𝓔(q^u) d_u T^u`
  (the source's displayed identity, l.722–724). With the rows `g_{Z^j}` of the grid matrix this is
  `G(qT) = M(T) G(T)`, `M` the companion matrix of `(𝓑(Z) − q^{m+1−N} T 𝓔(Z))/(1 − q^{m+1−N} T)` in the tree's row
  convention (checked numerically).
-/

open Polynomial Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QD3

open QC

theorem prod_run_shift {R : Type*} [CommMonoid R] (f : ℤ → R) (b c : ℤ) (h : b ≤ c) :
    (∏ w ∈ Icc b c, f (w - 1)) * f c = f (b - 1) * ∏ w ∈ Icc b c, f w := by
  have h1 : ∏ w ∈ Icc b c, f (w - 1) = ∏ v ∈ Icc (b - 1) (c - 1), f v := by
    have : Icc b c = (Icc (b - 1) (c - 1)).map (addRightEmbedding 1) := by
      rw [map_add_right_Icc]; simp
    rw [this, prod_map]
    simp
  have h2 : Icc (b - 1) c = insert c (Icc (b - 1) (c - 1)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have h3 : Icc (b - 1) c = insert (b - 1) (Icc b c) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have h4 : ∏ v ∈ Icc (b - 1) c, f v = (∏ v ∈ Icc (b - 1) (c - 1), f v) * f c := by
    rw [h2, prod_insert (by simp only [mem_Icc]; omega), mul_comm]
  have h5 : ∏ v ∈ Icc (b - 1) c, f v = f (b - 1) * ∏ v ∈ Icc b c, f v := by
    rw [h3, prod_insert (by simp only [mem_Icc]; omega)]
  rw [h1, ← h4, h5]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m Q : ℕ} (e : ι ≃ Fin m) {q : ℂ}
  (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q) (B E : ι → ℤ) (hBE : ∀ a, B a ≤ E a)
  (hord : ∀ a a', e a < e a' → E a < B a') (hwrap : ∀ a a', E a' < B a + Q)

include hQ hBE hord hwrap in
theorem prod_shift_digU {R : Type*} [CommMonoid R] (f : ℤ → R) :
    (∏ w ∈ digU B E, f (w - 1)) * ∏ a, f (E a) = (∏ w ∈ digU B E, f w) * ∏ a, f (B a - 1) := by
  have hd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint fun a => Icc (B a) (E a) :=
    fun a _ a' _ h => icc_disjoint e hQ B E hBE hord hwrap h
  rw [digU, prod_biUnion hd, prod_biUnion hd, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_run_shift f _ _ (hBE a), mul_comm]

include hq hQ hBE hord hwrap in
/-- **`q D'(u+1) 𝓔(q^u) = q^N D'(u) ∏_a (q^u − q^{B_a−1})`** for `u, u + 1` digits -/
theorem dPr_succ {u : ℤ} (hu : u ∈ digU B E) (hu1 : u + 1 ∈ digU B E) :
    q * dPr (q := q) B E (u + 1) * ∏ a, (q ^ u - q ^ E a) =
      q ^ (digU B E).card * dPr (q := q) B E u * ∏ a, (q ^ u - q ^ (B a - 1)) := by
  classical
  set S := digU B E
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  -- the polynomial identity, then cancel `X − q^u` and evaluate at `q^u`
  let f : ℤ → ℂ[X] := fun v => X - C (q ^ v)
  have hP := prod_shift_digU e hQ B E hBE hord hwrap f
  rw [← mul_prod_erase S (fun w => f (w - 1)) hu1, ← mul_prod_erase S f hu,
    show (u + 1 - 1 : ℤ) = u by ring, mul_assoc, mul_assoc] at hP
  have hP' := mul_left_cancel₀ (X_sub_C_ne_zero (q ^ u)) hP
  have hev := congrArg (Polynomial.eval (q ^ u)) hP'
  simp only [f, eval_mul, eval_prod, eval_sub, eval_X, eval_C] at hev
  -- `D'(u+1) = q^{N−1} ∏_{w ≠ u+1} (q^u − q^{w−1})`
  have hD1 : dPr (q := q) B E (u + 1) = q ^ (S.card - 1) * ∏ w ∈ S.erase (u + 1), (q ^ u - q ^ (w - 1)) := by
    rw [dPr, ← card_erase_of_mem hu1, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun w _ => ?_
    rw [mul_sub, ← zpow_one_add₀ hq0, ← zpow_one_add₀ hq0]
    congr 2 <;> ring
  have hD : dPr (q := q) B E u = ∏ w ∈ S.erase u, (q ^ u - q ^ w) := rfl
  have hcard : S.card = (S.card - 1) + 1 := by
    have := card_pos.2 ⟨u, hu⟩; omega
  rw [hD1, hD, hcard, pow_succ]
  calc q * (q ^ (S.card - 1) * ∏ w ∈ S.erase (u + 1), (q ^ u - q ^ (w - 1))) * ∏ a, (q ^ u - q ^ E a)
      = q ^ (S.card - 1) * q * ((∏ w ∈ S.erase (u + 1), (q ^ u - q ^ (w - 1))) * ∏ a, (q ^ u - q ^ E a)) := by
        ring
    _ = _ := by rw [hev]; ring

include hq hQ hBE hord hwrap in
/-- **the run identity** (`w2-a6.tex` l.722–724) -/
theorem run_identity {K : Type*} [Field K] [Algebra ℂ K] (T : K) (hT : T ≠ 0) (a : ι) :
    ∑ u ∈ Icc (B a) (E a), algebraMap ℂ K ((∏ a', (q ^ u - q ^ B a')) / dPr (q := q) B E u) * T ^ u =
      algebraMap ℂ K (q ^ ((m : ℤ) + 1 - (digU B E).card)) * T *
        ∑ u ∈ Icc (B a) (E a), algebraMap ℂ K ((∏ a', (q ^ u - q ^ E a')) / dPr (q := q) B E u) * T ^ u := by
  classical
  set S := digU B E with hSdef
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hmemS : ∀ v ∈ Icc (B a) (E a), v ∈ S := fun v hv =>
    mem_biUnion.2 ⟨a, mem_univ _, hv⟩
  -- split off `B_a` on the left and `E_a` on the right
  have hL : Icc (B a) (E a) = insert (B a) ((Icc (B a) (E a - 1)).map (addRightEmbedding 1)) := by
    rw [map_add_right_Icc]; ext x; simp only [mem_Icc, mem_insert]; have := hBE a; omega
  have hR : Icc (B a) (E a) = insert (E a) (Icc (B a) (E a - 1)) := by
    ext x; simp only [mem_Icc, mem_insert]; have := hBE a; omega
  have hB0 : ∏ a', (q ^ B a - q ^ B a') = 0 := prod_eq_zero (mem_univ a) (sub_self _)
  have hE0 : ∏ a', (q ^ E a - q ^ E a') = 0 := prod_eq_zero (mem_univ a) (sub_self _)
  conv_lhs => rw [hL, sum_insert (by simp only [mem_map, mem_Icc, addRightEmbedding_apply]; omega), hB0,
    zero_div, map_zero, zero_mul, zero_add, sum_map]
  conv_rhs => rw [hR, sum_insert (by simp only [mem_Icc]; omega), hE0, zero_div, map_zero, zero_mul, zero_add,
    mul_sum]
  refine sum_congr rfl fun u hu => ?_
  simp only [addRightEmbedding_apply]
  have hu' : u ∈ Icc (B a) (E a) := by simp only [mem_Icc] at hu ⊢; omega
  have hu1 : u + 1 ∈ Icc (B a) (E a) := by simp only [mem_Icc] at hu ⊢; omega
  have hK := dPr_succ e hq hQ B E hBE hord hwrap (hmemS u hu') (hmemS (u + 1) hu1)
  have hd0 := dPr_ne_zero hq hQ B E hwrap (hmemS u hu')
  have hd1 := dPr_ne_zero hq hQ B E hwrap (hmemS (u + 1) hu1)
  -- `𝓑(q^{u+1}) = q^m ∏_a (q^u − q^{B_a−1})`
  have hBshift : ∏ a', (q ^ (u + 1) - q ^ B a') = q ^ m * ∏ a', (q ^ u - q ^ (B a' - 1)) := by
    rw [show (q ^ m : ℂ) = ∏ _a' : ι, q by rw [prod_const, card_univ, Fintype.card_congr e, Fintype.card_fin],
      ← prod_mul_distrib]
    refine prod_congr rfl fun a' _ => ?_
    rw [mul_sub, ← zpow_one_add₀ hq0, ← zpow_one_add₀ hq0]
    congr 2 <;> ring
  -- the scalar identity
  have key : (∏ a', (q ^ (u + 1) - q ^ B a')) / dPr (q := q) B E (u + 1) =
      q ^ ((m : ℤ) + 1 - S.card) * ((∏ a', (q ^ u - q ^ E a')) / dPr (q := q) B E u) := by
    rw [hBshift, zpow_sub₀ hq0, zpow_add_one₀ hq0, zpow_natCast, zpow_natCast]
    have hqN : q ^ S.card ≠ 0 := pow_ne_zero _ hq0
    field_simp
    rw [← hSdef] at hK
    linear_combination (-1 : ℂ) * hK
  rw [key, map_mul, zpow_add_one₀ hT]
  ring

end Circle.QD3
