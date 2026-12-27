import P.Bases.Minors
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Counting polynomial vectors from a reduced basis (kernelvariation.md l.199–205; graphroots.md l.203–206)

* `shifts_linearIndependent`: the vectors `T^k Y_j`, `0 ≤ k ≤ -c_j`, lie in the `F[T]`-span of the
  columns, satisfy `deg ≤ W_v`, and are `F`-linearly independent; there are `∑ (1 - c_j)_+` of them.
* `exists_low_vector`: if some nonzero polynomial multiple of the vector of maximal minors has every
  coordinate `K` of degree at most `∑_{v∈K} W_v - 1` (positive degree of the saturated subbundle), then
  some column has `deg (Y_j)_v ≤ W_v - 1` for all `v`.
-/

open Polynomial

namespace PolyBasis

variable {F : Type*} [Field F]

/-- the index set `{(j, k) : 0 ≤ k ≤ -c_j}`, of size `∑ (1 - c_j)_+` -/
abbrev ShiftIdx {h : ℕ} (c : Fin h → ℤ) := Σ j : Fin h, Fin (1 - c j).toNat

/-- the shifted vectors `T^k Y_j` -/
noncomputable def shiftVec {s h : ℕ} (Y : Matrix (Fin s) (Fin h) F[X]) (c : Fin h → ℤ) :
    ShiftIdx c → Fin s → F[X] :=
  fun p v => (X : F[X]) ^ (p.2 : ℕ) * Y v p.1

theorem card_shiftIdx {h : ℕ} (c : Fin h → ℤ) :
    Fintype.card (ShiftIdx c) = ∑ j, (1 - c j).toNat := by
  simp

theorem shiftVec_mem_span {s h : ℕ} (Y : Matrix (Fin s) (Fin h) F[X]) (c : Fin h → ℤ)
    (p : ShiftIdx c) : shiftVec Y c p ∈ Submodule.span F[X] (Set.range Y.col) := by
  have : shiftVec Y c p = (X : F[X]) ^ (p.2 : ℕ) • Y.col p.1 := by
    funext v; simp [shiftVec, Matrix.col]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, rfl⟩)

theorem shiftVec_deg {s h : ℕ} {Y : Matrix (Fin s) (Fin h) F[X]} {W : Fin s → ℤ} {c : Fin h → ℤ}
    (hY : Bounded Y W c) (p : ShiftIdx c) (v : Fin s) :
    ∀ n : ℕ, W v < n → (shiftVec Y c p v).coeff n = 0 := by
  intro n hn
  have hk : ((p.2 : ℕ) : ℤ) ≤ -c p.1 := by have := p.2.2; omega
  simp only [shiftVec]
  rw [coeff_X_pow_mul']
  split_ifs with hkn
  · exact hY v p.1 _ (by push_cast [Nat.cast_sub hkn]; omega)
  · rfl

theorem shifts_linearIndependent {s h : ℕ} {Y : Matrix (Fin s) (Fin h) F[X]} (c : Fin h → ℤ)
    (hY : LinearIndependent F[X] Y.col) : LinearIndependent F (shiftVec Y c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let P : Fin h → F[X] := fun j => ∑ k : Fin (1 - c j).toNat, C (g ⟨j, k⟩) * X ^ (k : ℕ)
  have hP : ∑ j, P j • Y.col j = 0 := by
    rw [← hg, Fintype.sum_sigma]
    funext v
    simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Matrix.col_apply,
      shiftVec, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.smul_eq_C_mul]; ring
  have hP0 := Fintype.linearIndependent_iff.1 hY P hP
  rintro ⟨j, k⟩
  have := congrArg (fun q => q.coeff (k : ℕ)) (hP0 j)
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single k] at this
  · simpa using this
  · intro b _ hb
    rw [if_neg]
    exact fun e => hb (Fin.ext e.symm)
  · simp

/-- positive degree gives a column of degree `≤ W_v - 1` -/
theorem exists_low_vector {s h : ℕ} {Y : Matrix (Fin s) (Fin h) F[X]} {W : Fin s → ℤ}
    {c : Fin h → ℤ} (hY : IsReduced Y W c) (q : F[X]) (hq0 : q ≠ 0)
    (hdeg : ∀ K : Fin h → Fin s, ∀ n : ℕ, ∑ j, W (K j) - 1 < n →
      (q * (Y.submatrix K id).det).coeff n = 0) :
    ∃ j, ∀ v (n : ℕ), W v - 1 < n → (Y v j).coeff n = 0 := by
  obtain ⟨K, -, hK⟩ := exists_minor_lead_ne_zero hY
  obtain ⟨hdeg1, htop⟩ := det_degLE_and_top hY.1 K
  have hq : DegLE q (q.natDegree : ℤ) := fun n hn => coeff_eq_zero_of_natDegree_lt (by omega)
  have hqtop : icoeff q (q.natDegree : ℤ) ≠ 0 := by
    simp [icoeff, leadingCoeff_ne_zero.2 hq0]
  have hprod := hq.icoeff_mul hdeg1
  rw [htop] at hprod
  have hne : icoeff (q * (Y.submatrix K id).det) (q.natDegree + (∑ j, W (K j) + ∑ j, c j)) ≠ 0 := by
    rw [hprod]; exact mul_ne_zero hqtop hK
  have hle : (q.natDegree : ℤ) + (∑ j, W (K j) + ∑ j, c j) ≤ ∑ j, W (K j) - 1 := by
    by_contra hlt
    push_neg at hlt
    apply hne
    unfold icoeff
    split_ifs with h0
    · exact hdeg K _ (by rw [Int.toNat_of_nonneg h0]; exact hlt)
    · rfl
  have hsum : ∑ j, c j < 0 := by omega
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, c j < 0 := by
    by_contra hall
    push_neg at hall
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hall j (Finset.mem_univ j))
    omega
  exact ⟨j, fun v n hn => hY.1 v j n (by omega)⟩

end PolyBasis
