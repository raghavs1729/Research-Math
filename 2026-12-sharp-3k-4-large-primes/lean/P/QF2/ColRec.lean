import P.QC.ShortApp1

/-!
# QF2/ColRec — the recurrence of the grid, column by column

`w3-roots.tex` l.47 ("Since `G_i(qT) = M_i(T) G_i(T)`"): `QC/Recur` proves the recurrence for the column sum
`h = G 𝟙` (`Mt_mulVec_hv`); the telescoping there is a sum over the runs, and it holds on each run
`[B_a, E_a]` separately (`𝓑(q^{B_a}) = 0`, `𝓔(q^{E_a}) = 0`). So, with
`HvalC a j T = Σ_{u ∈ [B_a, E_a]} q^{ju} T^u / D'(u)` (the entry `(j, a)` of the grid matrix):

* `telescopeC` — `Σ_{u ∈ [B_a,E_a]} 𝓑(q^u) T^u / D'(u) = c T Σ_{u ∈ [B_a,E_a]} 𝓔(q^u) T^u / D'(u)`;
* `Mt_mulVec_hvC` — `M̃(T) G(T)_{·,a} = (1 − cT) G(qT)_{·,a}` (`M̃ = (1 − cT) M` of `QC/Recur`).
-/

open Polynomial Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF2

open Circle.QC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m Q : ℕ} (e : ι ≃ Fin m) {q : ℂ}
  (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q) (B E : ι → ℤ) (hBE : ∀ a, B a ≤ E a)
  (hgap : ∀ a a', e a < e a' → E a + 1 < B a') (hwrap : ∀ a a', E a' + 1 < B a + Q)

/-- the entry `(j, a)` of the grid matrix -/
def HvalC (a : ι) (j : ℤ) (T : ℂ) : ℂ :=
  ∑ u ∈ Finset.Icc (B a) (E a), q ^ (j * u) * T ^ u / dPr (q := q) B E u

include hq hQ hgap hwrap hBE in
/-- **the telescoping identity on one run** -/
theorem telescopeC (a : ι) {T : ℂ} (hT : T ≠ 0) :
    ∑ u ∈ Icc (B a) (E a), (polB (q := q) B).eval (q ^ u) * T ^ u / dPr (q := q) B E u =
      q ^ ((m : ℤ) + 1 - (digU B E).card) * T *
        ∑ u ∈ Icc (B a) (E a), (polE (q := q) E).eval (q ^ u) * T ^ u / dPr (q := q) B E u := by
  classical
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hmem : ∀ u ∈ Icc (B a) (E a), u ∈ digU B E := fun u hu =>
    (mem_digU B E).2 ⟨a, (mem_Icc.1 hu).1, (mem_Icc.1 hu).2⟩
  have hD : ∀ u ∈ digU B E, dPr (q := q) B E u ≠ 0 := fun u hu =>
    dPr_ne_zero hq hQ B E (hwrap_of B E hwrap) hu
  rw [Finset.mul_sum]
  conv_lhs => rw [← Finset.sum_filter_of_ne (p := fun w => w ≠ B a) (fun w _ hne hwa => hne (by
    rw [hwa, polB_eval_B]; simp))]
  conv_rhs => rw [← Finset.sum_filter_of_ne (p := fun u => u ≠ E a) (fun u _ hne hua => hne (by
    rw [hua, polE_eval_E]; simp))]
  refine Finset.sum_nbij' (fun w => w - 1) (fun u => u + 1) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hw ⊢
    omega
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    omega
  · intro w _; simp
  · intro u _; simp
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_Icc] at hw
    have hw0 : w ∈ digU B E := hmem w (Finset.mem_Icc.2 hw.1)
    have hw1 : w - 1 ∈ digU B E := hmem (w - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hsh := dPr_shift e B E hBE hgap hwrap hq0 hw0 hw1
    have h1 := hD w hw0
    have h2 := hD (w - 1) hw1
    have hTw : T ^ w = T * T ^ (w - 1) := by rw [← zpow_one_add₀ hT]; ring_nf
    rw [hTw]
    field_simp
    linear_combination hsh

theorem HvalC_shift (a : ι) (j : ℤ) (T : ℂ) (hq0 : q ≠ 0) :
    HvalC (q := q) B E a j (q * T) = HvalC (q := q) B E a (j + 1) T := by
  simp only [HvalC]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_zpow, add_mul, one_mul, zpow_add₀ hq0]
  ring

theorem sum_coeff_HvalC (a : ι) (f : ℂ[X]) (T : ℂ) :
    ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * HvalC (q := q) B E a k T =
      ∑ u ∈ Icc (B a) (E a), f.eval (q ^ u) * T ^ u / dPr (q := q) B E u := by
  simp only [HvalC, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_eq_sum_range]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm (u : ℤ)]
  ring

include hq hQ hgap hwrap hBE in
/-- the last row of the recurrence on one column -/
theorem last_rowC (a : ι) {T : ℂ} (hT : T ≠ 0) :
    (1 - cR (q := q) B E m * T) * HvalC (q := q) B E a m T =
      ∑ k ∈ Finset.range m, (cR (q := q) B E m * T * (polE (q := q) E).coeff k - (polB (q := q) B).coeff k) *
        HvalC (q := q) B E a k T := by
  have h := telescopeC e hq hQ B E hBE hgap hwrap a hT
  rw [← sum_coeff_HvalC, ← sum_coeff_HvalC, polB_natDegree e, polE_natDegree e,
    Finset.sum_range_succ, Finset.sum_range_succ] at h
  have hB := polB_monic (q := q) B
  have hE := polE_monic (q := q) E
  rw [Monic, leadingCoeff, polB_natDegree e] at hB
  rw [Monic, leadingCoeff, polE_natDegree e] at hE
  rw [hB, hE] at h
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  unfold cR
  linear_combination h

/-- column `a` of the grid matrix -/
def hvC (a : ι) (T : ℂ) : Fin m → ℂ := fun j => HvalC (q := q) B E a (j : ℕ) T

include hq hQ hgap hwrap hBE in
/-- **the recurrence on one column** `M̃(T) G(T)_{·,a} = (1 − cT) G(qT)_{·,a}` -/
theorem Mt_mulVec_hvC (a : ι) {T : ℂ} (hT : T ≠ 0) (hm : 1 ≤ m) :
    Matrix.mulVec (Mt (q := q) (m := m) B E T) (hvC (q := q) (m := m) B E a T) =
      (1 - cR (q := q) B E m * T) • hvC (q := q) (m := m) B E a (q * T) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  funext j
  simp only [Matrix.mulVec, dotProduct, Mt, hvC, Pi.smul_apply, smul_eq_mul, HvalC_shift B E a _ T hq0]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · simp
    · intro k _ hk
      rw [if_neg (fun h => hk (Fin.ext h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hjm : (j : ℕ) + 1 = m := by have := j.2; omega
    have := last_rowC e hq hQ B E hBE hgap hwrap a hT
    have hs := Fin.sum_univ_eq_sum_range (fun k : ℕ => (cR (q := q) B E m * T * (polE (q := q) E).coeff k -
      (polB (q := q) B).coeff k) * HvalC (q := q) B E a (k : ℕ) T) m
    rw [hs]
    have hjm' : ((j : ℕ) : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hjm
    rw [hjm']
    exact this.symm

/-- the grid matrix in terms of `HvalC` -/
theorem gMat_eq_HvalC (T : ℂ) (a' a : ι) :
    gMat (q := q) e B E T a' a = HvalC (q := q) B E a ((e a' : ℕ) : ℤ) T := rfl

end Circle.QF2
