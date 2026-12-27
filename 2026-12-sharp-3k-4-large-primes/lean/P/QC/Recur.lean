import P.QC.GridDetCore

/-!
# QC/Recur — the telescoping identity of the closed grid (`w2-a6.tex` lem:w2-inputs(c))

Setting of `QC/GridDetCore` (runs `[B_a, E_a]`, digits `U`, `q` primitive of order `Q`, `D'(u)`), with gaps
of at least two between runs (and around the circle). With `𝓑(Z) = ∏_a (Z − q^{B_a})`, `𝓔(Z) = ∏_a (Z − q^{E_a})`
and `c = q^{m+1−N}` (`N = #U`):

* `dPr_shift` — `𝓑(q^w) D'(w−1) = c 𝓔(q^{w−1}) D'(w)` for `w, w−1 ∈ U`;
* `telescope` — `Σ_u 𝓑(q^u) T^u / D'(u) = c T Σ_u 𝓔(q^u) T^u / D'(u)` for `T ≠ 0`.
-/

open Polynomial Finset
open scoped Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m Q : ℕ} (e : ι ≃ Fin m) {q : ℂ}
  (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q) (B E : ι → ℤ) (hBE : ∀ a, B a ≤ E a)
  (hgap : ∀ a a', e a < e a' → E a + 1 < B a') (hwrap : ∀ a a', E a' + 1 < B a + Q)

/-- `𝓑(Z) = ∏_a (Z − q^{B_a})` -/
def polB : ℂ[X] := ∏ a, (X - C (q ^ B a))
/-- `𝓔(Z) = ∏_a (Z − q^{E_a})` -/
def polE : ℂ[X] := ∏ a, (X - C (q ^ E a))

include hgap in
theorem hord_of_gap : ∀ a a', e a < e a' → E a < B a' := fun a a' h => by
  have := hgap a a' h; omega

include hwrap in
theorem hwrap_of : ∀ a a', E a' < B a + Q := fun a a' => by have := hwrap a a'; omega

theorem mem_digU {u : ℤ} : u ∈ digU B E ↔ ∃ a, B a ≤ u ∧ u ≤ E a := by
  simp [digU, Finset.mem_Icc]

include hgap hBE in
/-- `u − 1 ∈ U` for `u ∈ U` unless `u` starts a run -/
theorem pred_mem {u : ℤ} (hu : u ∈ digU B E) (hs : ∀ a, u ≠ B a) : u - 1 ∈ digU B E := by
  rw [mem_digU] at hu ⊢
  obtain ⟨a, h1, h2⟩ := hu
  exact ⟨a, by have := hs a; omega, by omega⟩

include hgap hwrap hBE in
/-- a run start minus one is not a digit -/
theorem start_pred_not_mem (a : ι) : B a - 1 ∉ digU B E := by
  rw [mem_digU]
  rintro ⟨a', h1, h2⟩
  have ha := hBE a
  have ha' := hBE a'
  rcases lt_trichotomy (e a') (e a) with h | h | h
  · have := hgap a' a h; omega
  · rw [e.injective h] at h1; omega
  · have := hgap a a' h; omega

include hgap hBE in
/-- a run end is not a run start minus one -/
theorem end_ne_start_pred (a a' : ι) : E a ≠ B a' - 1 := by
  intro h
  rcases lt_trichotomy (e a) (e a') with h' | h' | h'
  · have := hgap a a' h'; omega
  · rw [e.injective h'] at h; have := hBE a'; omega
  · have := hgap a' a h'; have := hBE a; have := hBE a'; omega

include hgap hBE in
theorem B_injective : Function.Injective B := by
  intro a a' h
  by_contra hne
  rcases lt_trichotomy (e a) (e a') with h' | h' | h'
  · have := hgap a a' h'; have := hBE a; omega
  · exact hne (e.injective h')
  · have := hgap a' a h'; have := hBE a'; omega

include hgap hBE in
theorem E_injective : Function.Injective E := by
  intro a a' h
  by_contra hne
  rcases lt_trichotomy (e a) (e a') with h' | h' | h'
  · have := hgap a a' h'; have := hBE a'; omega
  · exact hne (e.injective h')
  · have := hgap a' a h'; have := hBE a; omega

include hgap hBE in
/-- the digits one below the digits: the non-ends and the starts minus one -/
theorem shift_digU (x : ℤ) :
    x + 1 ∈ digU B E ↔ (x ∈ digU B E ∧ ∀ a, x ≠ E a) ∨ ∃ a, x = B a - 1 := by
  rw [mem_digU, mem_digU]
  constructor
  · rintro ⟨a, h1, h2⟩
    by_cases hx : x + 1 = B a
    · exact Or.inr ⟨a, by omega⟩
    · refine Or.inl ⟨⟨a, by omega, by omega⟩, fun a' hx' => ?_⟩
      -- `x` lies in run `a` below its end, so it is not the end of another run
      rcases lt_trichotomy (e a) (e a') with h | h | h
      · have := hgap a a' h; have := hBE a'; omega
      · rw [e.injective h] at h2; omega
      · have := hgap a' a h; omega
  · rintro (⟨⟨a, h1, h2⟩, hne⟩ | ⟨a, rfl⟩)
    · exact ⟨a, by omega, by have := hne a; omega⟩
    · exact ⟨a, by omega, by have := hBE a; omega⟩

include hgap hBE hwrap in
/-- **`𝓑(q^w) D'(w−1) = c 𝓔(q^{w−1}) D'(w)`** -/
theorem dPr_shift (hq0 : q ≠ 0) {w : ℤ} (hw : w ∈ digU B E) (hw1 : w - 1 ∈ digU B E) :
    (polB (q := q) B).eval (q ^ w) * dPr (q := q) B E (w - 1) =
      q ^ ((m : ℤ) + 1 - (digU B E).card) * (polE (q := q) E).eval (q ^ (w - 1)) * dPr (q := q) B E w := by
  classical
  set U := digU B E
  set Ends := Finset.univ.image E
  set St1 := Finset.univ.image fun a => B a - 1
  have hEnds : Ends ⊆ U := fun x hx => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact (mem_digU B E).2 ⟨a, hBE a, le_rfl⟩
  have hw1E : w - 1 ∉ Ends := fun h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    have := (shift_digU e B E hBE hgap (w - 1)).1 (by simpa using hw)
    rcases this with ⟨-, h2⟩ | ⟨a', h2⟩
    · exact h2 a ha.symm
    · exact start_pred_not_mem e B E hBE hgap hwrap a' (h2 ▸ hw1)
  -- `D'(w) = q^{N−1} ∏_{x ∈ (U−1) \ {w−1}} (q^{w−1} − q^x)`
  set V := U.image fun v => v - 1
  have hV : V = (U \ Ends) ∪ St1 := by
    ext x
    simp only [V, Finset.mem_image, Finset.mem_union, Finset.mem_sdiff, St1, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have := (shift_digU e B E hBE hgap (v - 1)).1 (by simpa using hv)
      rcases this with ⟨h1, h2⟩ | ⟨a, h2⟩
      · exact Or.inl ⟨h1, fun h => by
          obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h; exact h2 a ha.symm⟩
      · exact Or.inr ⟨a, h2.symm⟩
    · intro h
      refine ⟨x + 1, (shift_digU e B E hBE hgap x).2 ?_, by ring⟩
      rcases h with ⟨h1, h2⟩ | ⟨a, ha⟩
      · exact Or.inl ⟨h1, fun a ha => h2 (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha.symm⟩)⟩
      · exact Or.inr ⟨a, ha.symm⟩
  have hdisj : Disjoint (U \ Ends) St1 := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx'
    exact start_pred_not_mem e B E hBE hgap hwrap a (Finset.mem_sdiff.1 hx).1
  have hDw : dPr (q := q) B E w = q ^ ((U.card : ℤ) - 1) *
      ∏ x ∈ V.erase (w - 1), (q ^ (w - 1) - q ^ x) := by
    rw [dPr]
    have himg : V.erase (w - 1) = (U.erase w).image fun v => v - 1 := by
      ext x
      simp only [V, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hx, v, hv, rfl⟩
        exact ⟨v, ⟨fun h => hx (by rw [h]), hv⟩, rfl⟩
      · rintro ⟨v, ⟨hvw, hv⟩, rfl⟩
        exact ⟨fun h => hvw (by linarith), v, hv, rfl⟩
    rw [himg, Finset.prod_image (fun a _ b _ h => by simpa using h)]
    have hsh : ∀ x : ℤ, q ^ x = q * q ^ (x - 1) := fun x => by
      rw [← zpow_one_add₀ hq0]; ring_nf
    have e1 : ∀ v : ℤ, q ^ w - q ^ v = q * (q ^ (w - 1) - q ^ (v - 1)) := fun v => by
      rw [hsh w, hsh v]; ring
    rw [Finset.prod_congr rfl fun v _ => e1 v, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem hw]
    rw [← zpow_natCast, Nat.cast_sub (Finset.card_pos.2 ⟨w, hw⟩)]
    push_cast; ring
  -- split the products
  have hVe : V.erase (w - 1) = ((U \ Ends).erase (w - 1)) ∪ St1 := by
    rw [hV, Finset.erase_union_distrib, Finset.erase_eq_of_notMem (s := St1)]
    intro h
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    exact start_pred_not_mem e B E hBE hgap hwrap a (ha ▸ hw1)
  have hUe : U.erase (w - 1) = ((U \ Ends).erase (w - 1)) ∪ Ends := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x ∈ Ends
      · exact Or.inr hx
      · exact Or.inl ⟨h1, h2, hx⟩
    · rintro (⟨h1, h2, -⟩ | h)
      · exact ⟨h1, h2⟩
      · exact ⟨fun h' => hw1E (h' ▸ h), hEnds h⟩
  have hdisj2 : Disjoint ((U \ Ends).erase (w - 1)) Ends := by
    rw [Finset.disjoint_left]; intro x hx hx'
    exact (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hx)).2 hx'
  have hdisj1 : Disjoint ((U \ Ends).erase (w - 1)) St1 :=
    Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj
  have hEval : (polE (q := q) E).eval (q ^ (w - 1)) = ∏ x ∈ Ends, (q ^ (w - 1) - q ^ x) := by
    rw [polE, eval_prod, Finset.prod_image (fun a _ b _ h => E_injective e B E hBE hgap h)]
    simp
  have hBval : ∏ x ∈ St1, (q ^ (w - 1) - q ^ x) = q ^ (-(m : ℤ)) * (polB (q := q) B).eval (q ^ w) := by
    rw [Finset.prod_image (fun a _ b _ h => B_injective e B E hBE hgap (by simpa using h)), polB,
      eval_prod]
    have e1 : ∀ a, q ^ (w - 1) - q ^ (B a - 1) = q ^ (-1 : ℤ) * (q ^ w - q ^ B a) := fun a => by
      rw [mul_sub, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; ring_nf
    simp_rw [e1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_congr e,
      Fintype.card_fin]
    rw [← zpow_natCast, ← zpow_mul, neg_one_mul]
    simp only [eval_sub, eval_X, eval_C]
  have hD1 : dPr (q := q) B E (w - 1) = (∏ x ∈ ((U \ Ends).erase (w - 1)), (q ^ (w - 1) - q ^ x)) *
      ∏ x ∈ Ends, (q ^ (w - 1) - q ^ x) := by
    rw [dPr, hUe, Finset.prod_union hdisj2]
  rw [hDw, hVe, Finset.prod_union hdisj1, hBval, hD1, ← hEval]
  have hqN : q ^ ((m : ℤ) + 1 - U.card) * q ^ ((U.card : ℤ) - 1) * q ^ (-(m : ℤ)) = 1 := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; ring_nf; simp
  linear_combination -((∏ x ∈ ((U \ Ends).erase (w - 1)), (q ^ (w - 1) - q ^ x)) *
    (polE (q := q) E).eval (q ^ (w - 1)) * (polB (q := q) B).eval (q ^ w)) * hqN

theorem polB_eval_B (a : ι) : (polB (q := q) B).eval (q ^ B a) = 0 := by
  rw [polB, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem polE_eval_E (a : ι) : (polE (q := q) E).eval (q ^ E a) = 0 := by
  rw [polE, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

include hq hQ hgap hwrap hBE in
/-- **the telescoping identity** -/
theorem telescope {T : ℂ} (hT : T ≠ 0) :
    ∑ u ∈ digU B E, (polB (q := q) B).eval (q ^ u) * T ^ u / dPr (q := q) B E u =
      q ^ ((m : ℤ) + 1 - (digU B E).card) * T *
        ∑ u ∈ digU B E, (polE (q := q) E).eval (q ^ u) * T ^ u / dPr (q := q) B E u := by
  classical
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  set U := digU B E
  have hD : ∀ u ∈ U, dPr (q := q) B E u ≠ 0 := fun u hu =>
    dPr_ne_zero hq hQ B E (hwrap_of B E hwrap) hu
  rw [Finset.mul_sum]
  conv_lhs => rw [← Finset.sum_filter_of_ne (p := fun w => ∀ a, w ≠ B a) (fun w _ hne a hwa => hne (by
    rw [hwa, polB_eval_B]; simp))]
  conv_rhs => rw [← Finset.sum_filter_of_ne (p := fun u => ∀ a, u ≠ E a) (fun u _ hne a hua => hne (by
    rw [hua, polE_eval_E]; simp))]
  refine Finset.sum_nbij' (fun w => w - 1) (fun u => u + 1) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw ⊢
    refine ⟨pred_mem e B E hBE hgap hw.1 hw.2, fun a ha => ?_⟩
    have := (shift_digU e B E hBE hgap (E a)).1 (by rw [← ha]; simpa using hw.1)
    rcases this with ⟨-, h⟩ | ⟨a', h⟩
    · exact h a rfl
    · exact end_ne_start_pred e B E hBE hgap a a' h
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter] at hu ⊢
    refine ⟨(shift_digU e B E hBE hgap u).2 (Or.inl hu), fun a ha => ?_⟩
    exact start_pred_not_mem e B E hBE hgap hwrap a (by rw [← ha]; simpa using hu.1)
  · intro w _; simp
  · intro u _; simp
  · intro w hw
    simp only [Finset.mem_filter] at hw
    have hw1 := pred_mem e B E hBE hgap hw.1 hw.2
    have hsh := dPr_shift e B E hBE hgap hwrap hq0 hw.1 hw1
    have h1 := hD w hw.1
    have h2 := hD (w - 1) hw1
    have hTw : T ^ w = T * T ^ (w - 1) := by rw [← zpow_one_add₀ hT]; ring_nf
    rw [hTw]
    field_simp
    linear_combination hsh

/-- `H(j, T) = Σ_u q^{ju} T^u / D'(u)` -/
def Hval (j : ℤ) (T : ℂ) : ℂ := ∑ u ∈ digU B E, q ^ (j * u) * T ^ u / dPr (q := q) B E u

theorem Hval_shift (j : ℤ) (T : ℂ) (hq0 : q ≠ 0) : Hval (q := q) B E j (q * T) = Hval (q := q) B E (j + 1) T := by
  simp only [Hval]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_zpow, add_mul, one_mul, zpow_add₀ hq0]
  ring

theorem sum_coeff_Hval (f : ℂ[X]) (T : ℂ) :
    ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * Hval (q := q) B E k T =
      ∑ u ∈ digU B E, f.eval (q ^ u) * T ^ u / dPr (q := q) B E u := by
  simp only [Hval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_eq_sum_range]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm (u : ℤ)]
  ring

theorem polB_monic : (polB (q := q) B).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
theorem polE_monic : (polE (q := q) E).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _

include e in
theorem polB_natDegree : (polB (q := q) B).natDegree = m := by
  rw [polB, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C _]
  simp [Fintype.card_congr e]

include e in
theorem polE_natDegree : (polE (q := q) E).natDegree = m := by
  rw [polE, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C _]
  simp [Fintype.card_congr e]

/-- the constant of the recurrence, `c = q^{m+1−N}` -/
def cR (m : ℕ) : ℂ := q ^ ((m : ℤ) + 1 - (digU B E).card)

/-- `(1 − cT) M(T)`: shift rows, last row from `T 𝓔 − 𝓑` -/
def Mt (T : ℂ) : Matrix (Fin m) (Fin m) ℂ := fun j k =>
  if j.val + 1 < m then (if k.val = j.val + 1 then 1 - cR (q := q) B E m * T else 0)
  else cR (q := q) B E m * T * (polE (q := q) E).coeff k - (polB (q := q) B).coeff k

/-- `h(T) = (H(j, T))_j` -/
def hv (T : ℂ) : Fin m → ℂ := fun j => Hval (q := q) B E (j : ℕ) T

include hq hQ hgap hwrap hBE in
/-- the last row of the recurrence: `(1 − cT) H(m, T) = Σ_{k<m} (c T 𝓔_k − 𝓑_k) H(k, T)` -/
theorem last_row {T : ℂ} (hT : T ≠ 0) :
    (1 - cR (q := q) B E m * T) * Hval (q := q) B E m T =
      ∑ k ∈ Finset.range m, (cR (q := q) B E m * T * (polE (q := q) E).coeff k - (polB (q := q) B).coeff k) *
        Hval (q := q) B E k T := by
  have h := telescope e hq hQ B E hBE hgap hwrap hT
  rw [← sum_coeff_Hval, ← sum_coeff_Hval, polB_natDegree e, polE_natDegree e,
    Finset.sum_range_succ, Finset.sum_range_succ] at h
  have hB := polB_monic (q := q) B
  have hE := polE_monic (q := q) E
  rw [Monic, leadingCoeff, polB_natDegree e] at hB
  rw [Monic, leadingCoeff, polE_natDegree e] at hE
  rw [hB, hE] at h
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  unfold cR
  linear_combination h

include hq hQ hgap hwrap hBE in
/-- **the recurrence** `M̃(T) h(T) = (1 − cT) h(qT)` -/
theorem Mt_mulVec_hv {T : ℂ} (hT : T ≠ 0) (hm : 1 ≤ m) :
    Mt (q := q) (m := m) B E T *ᵥ hv (q := q) B E T = (1 - cR (q := q) B E m * T) • hv (q := q) B E (q * T) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  funext j
  simp only [Matrix.mulVec, dotProduct, Mt, hv, Pi.smul_apply, smul_eq_mul, Hval_shift B E _ T hq0]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · simp
    · intro k _ hk
      rw [if_neg (fun h => hk (Fin.ext h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hjm : (j : ℕ) + 1 = m := by have := j.2; omega
    have := last_row e hq hQ B E hBE hgap hwrap hT
    have hs := Fin.sum_univ_eq_sum_range (fun k : ℕ => (cR (q := q) B E m * T * (polE (q := q) E).coeff k -
      (polB (q := q) B).coeff k) * Hval (q := q) B E (k : ℕ) T) m
    rw [hs]
    have hjm' : ((j : ℕ) : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hjm
    rw [hjm']
    exact this.symm

end Circle.QC
