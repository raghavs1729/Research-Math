import P.QC.QC2CPStep2h

/-!
# QC/QC2CPStep3A — step 3 of `lem:w3-cp`: the recurrence `T ↦ qT` for one arc

Setting of `QC/Recur` (runs `[B_a, E_a]`, gaps of at least two). `tauL q` is the automorphism `T ↦ qT` of
`ℂ[T, T⁻¹]`; `arcL j a = Σ_{u ∈ [B_a, E_a]} q^{ju} T^u / D'(u)` is the entry of row `j` and arc `a` of `G(T)`.

* `tauL_arcL` — `G(qT)`: row `j` becomes row `j + 1`;
* `arc_telescope` — the telescoping identity restricted to one arc;
* `arc_rec` — `(1 − cT) G(qT)_{j,a} = Σ_k (C_𝓑 − c T C_𝓔)_{jk} G(T)_{k,a}` (companion matrices `compan`).
-/

open Polynomial Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC2.CP

open Circle.QC

local notation "Λ" => LaurentPolynomial ℂ

/-! ## the automorphism `T ↦ qT` -/

/-- `n ↦ q^n T^n` -/
def tauMon (q : ℂ) (hq : q ≠ 0) : Multiplicative ℤ →* Λ where
  toFun n := LaurentPolynomial.C (q ^ (Multiplicative.toAdd n)) * LaurentPolynomial.T (Multiplicative.toAdd n)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, zpow_add₀ hq, map_mul, LaurentPolynomial.T_add]
    ring

/-- `T ↦ qT` on `ℂ[T, T⁻¹]` -/
def tauL (q : ℂ) (hq : q ≠ 0) : Λ →+* Λ :=
  AddMonoidAlgebra.liftNCRingHom LaurentPolynomial.C (tauMon q hq) (fun _ _ => Commute.all _ _)

theorem tauL_CT (q : ℂ) (hq : q ≠ 0) (r : ℂ) (n : ℤ) :
    tauL q hq (LaurentPolynomial.C r * LaurentPolynomial.T n) =
      LaurentPolynomial.C (r * q ^ n) * LaurentPolynomial.T n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, tauL, AddMonoidAlgebra.liftNCRingHom_single]
  simp only [tauMon, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_mul, mul_assoc]

theorem tauL_C (q : ℂ) (hq : q ≠ 0) (r : ℂ) : tauL q hq (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  have := tauL_CT q hq r 0
  simpa using this

theorem tauL_T (q : ℂ) (hq : q ≠ 0) (n : ℤ) :
    tauL q hq (LaurentPolynomial.T n) = LaurentPolynomial.C (q ^ n) * LaurentPolynomial.T n := by
  have := tauL_CT q hq 1 n
  simpa using this

theorem tauL_inv (q : ℂ) (hq : q ≠ 0) (p : Λ) : tauL q⁻¹ (inv_ne_zero hq) (tauL q hq p) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [tauL_CT, tauL_CT, mul_assoc, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ hq), mul_one]

theorem tauL_injective (q : ℂ) (hq : q ≠ 0) : Function.Injective (tauL q hq) := fun a b h => by
  have := congrArg (tauL q⁻¹ (inv_ne_zero hq)) h
  rwa [tauL_inv, tauL_inv] at this

/-! ## one arc -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m Q : ℕ} (e : ι ≃ Fin m) {q : ℂ}
  (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q) (B E : ι → ℤ) (hBE : ∀ a, B a ≤ E a)
  (hgap : ∀ a a', e a < e a' → E a + 1 < B a') (hwrap : ∀ a a', E a' + 1 < B a + Q)

/-- the entry of row `j` and arc `a` of `G(T)` -/
def arcL (j : ℤ) (a : ι) : Λ :=
  ∑ u ∈ Finset.Icc (B a) (E a),
    LaurentPolynomial.C (q ^ (j * u) / dPr (q := q) B E u) * LaurentPolynomial.T u

theorem tauL_arcL (hq0 : q ≠ 0) (j : ℤ) (a : ι) :
    tauL q hq0 (arcL (q := q) B E j a) = arcL (q := q) B E (j + 1) a := by
  simp only [arcL, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tauL_CT]
  congr 2
  rw [add_mul, one_mul, zpow_add₀ hq0]
  ring

include hq hQ hgap hwrap hBE in
/-- **the telescoping identity on one arc** -/
theorem arc_telescope (a : ι) :
    ∑ u ∈ Finset.Icc (B a) (E a),
        LaurentPolynomial.C ((polB (q := q) B).eval (q ^ u) / dPr (q := q) B E u) * LaurentPolynomial.T u =
      LaurentPolynomial.C (cR (q := q) B E m) * LaurentPolynomial.T 1 *
        ∑ u ∈ Finset.Icc (B a) (E a),
          LaurentPolynomial.C ((polE (q := q) E).eval (q ^ u) / dPr (q := q) B E u) * LaurentPolynomial.T u := by
  classical
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hsub : ∀ u ∈ Finset.Icc (B a) (E a), u ∈ digU B E := fun u hu => by
    rw [Finset.mem_Icc] at hu
    exact (mem_digU B E).2 ⟨a, hu.1, hu.2⟩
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
    have hw0 : w ∈ digU B E := hsub w (Finset.mem_Icc.2 hw.1)
    have hw1 : w - 1 ∈ digU B E := hsub (w - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hsh := dPr_shift e B E hBE hgap hwrap hq0 hw0 hw1
    have h1 := hD w hw0
    have h2 := hD (w - 1) hw1
    have hval : (polB (q := q) B).eval (q ^ w) / dPr (q := q) B E w =
        cR (q := q) B E m * ((polE (q := q) E).eval (q ^ (w - 1)) / dPr (q := q) B E (w - 1)) := by
      unfold cR
      field_simp
      linear_combination hsh
    have hT : (LaurentPolynomial.T w : Λ) = LaurentPolynomial.T 1 * LaurentPolynomial.T (w - 1) := by
      rw [← LaurentPolynomial.T_add]; congr 1; ring
    rw [hval, map_mul, hT]
    ring

theorem arc_sum_coeff (f : ℂ[X]) (a : ι) :
    ∑ k ∈ Finset.range (f.natDegree + 1), LaurentPolynomial.C (f.coeff k) * arcL (q := q) B E (k : ℕ) a =
      ∑ u ∈ Finset.Icc (B a) (E a),
        LaurentPolynomial.C (f.eval (q ^ u) / dPr (q := q) B E u) * LaurentPolynomial.T u := by
  simp only [arcL, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_eq_sum_range, Finset.sum_div, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← map_mul]
  congr 2
  rw [mul_comm (k : ℤ) u, zpow_mul, zpow_natCast]
  ring

include hq hQ hgap hwrap hBE in
/-- the last row of the recurrence, on one arc -/
theorem arc_last (a : ι) :
    (1 - LaurentPolynomial.C (cR (q := q) B E m) * LaurentPolynomial.T 1) * arcL (q := q) B E (m : ℕ) a =
      ∑ k ∈ Finset.range m,
        (LaurentPolynomial.C (cR (q := q) B E m) * LaurentPolynomial.T 1 *
            LaurentPolynomial.C ((polE (q := q) E).coeff k) -
          LaurentPolynomial.C ((polB (q := q) B).coeff k)) * arcL (q := q) B E (k : ℕ) a := by
  have h := arc_telescope e hq hQ B E hBE hgap hwrap a
  rw [← arc_sum_coeff, ← arc_sum_coeff, polB_natDegree e, polE_natDegree e,
    Finset.sum_range_succ, Finset.sum_range_succ] at h
  have hB := polB_monic (q := q) B
  have hE := polE_monic (q := q) E
  rw [Monic, leadingCoeff, polB_natDegree e] at hB
  rw [Monic, leadingCoeff, polE_natDegree e] at hE
  rw [hB, hE, map_one, one_mul] at h
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  linear_combination h

include hq hQ hgap hwrap hBE in
/-- **the recurrence on one arc**: `(1 − cT) G(qT)_{j,a} = Σ_k (C_𝓑 − c T C_𝓔)_{jk} G(T)_{k,a}` -/
theorem arc_rec (j : Fin m) (a : ι) :
    (1 - LaurentPolynomial.C (cR (q := q) B E m) * LaurentPolynomial.T 1) *
        arcL (q := q) B E (((j : ℕ) : ℤ) + 1) a =
      ∑ k : Fin m, (LaurentPolynomial.C (compan m (polB (q := q) B) j k) -
          LaurentPolynomial.C (cR (q := q) B E m) * LaurentPolynomial.C (compan m (polE (q := q) E) j k) *
            LaurentPolynomial.T 1) * arcL (q := q) B E ((k : ℕ) : ℤ) a := by
  simp only [compan]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · simp
    · intro k _ hk
      rw [if_neg (fun h => hk (Fin.ext h))]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hjm : (j : ℕ) + 1 = m := by have := j.2; omega
    have := arc_last e hq hQ B E hBE hgap hwrap a
    have hs := Fin.sum_univ_eq_sum_range (fun k : ℕ => (LaurentPolynomial.C (-(polB (q := q) B).coeff k) -
          LaurentPolynomial.C (cR (q := q) B E m) * LaurentPolynomial.C (-(polE (q := q) E).coeff k) *
            LaurentPolynomial.T 1) * arcL (q := q) B E ((k : ℕ) : ℤ) a) m
    rw [hs]
    have hjm' : ((j : ℕ) : ℤ) + 1 = ((m : ℕ) : ℤ) := by exact_mod_cast hjm
    rw [hjm', this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_neg, map_neg]
    ring

end Circle.QC2.CP
