import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The order of vanishing of a determinant near a low-rank matrix (for B2.3, l.151–158)

unitarytest.md l.151–158 uses a covariant `P` with `deg_λ P(U + λJ) ≤ q`, `q = 1`, and concludes
`P(F) = O(|t|^{a − qε})`. With the covariant "all `p × p` minors of compressions of `ι_x F`",
`p = 2k + 4`, the degree in `λ` is `2`, not `1`; the order is recovered from the ranks instead:

* `norm_det_add_le`: if `rank M₀ ≤ p − 4` and `rank N ≤ 2`, then
  `|det(M₀ + R + N)| ≤ 3^p p! μ^p ρ² (1 + ν)²` when all entries of `M₀, R, N` are bounded by
  `μ ≥ 1`, `ρ ≤ 1`, `ν` respectively.

Proof: expand the determinant multilinearly in the rows (each row of `M₀ + R + N` is a sum of three
rows); a term with more than `p − 4` rows from `M₀`, or more than `2` rows from `N`, has linearly
dependent rows; every other term has at least `4 − j` rows from `R`, where `j ≤ 2` is the number
of rows from `N`, so it is at most `p! μ^p ρ^{4−j} ν^j ≤ p! μ^p ρ² (1 + ν)²`.
With `R = O(|t|^a)` and `N = t^{−ε} J`, this gives `O(|t|^{2a − 2ε}) → 0` exactly when `4a > 1`.
-/

open Matrix

namespace Fuchs

/-- crude bound: `|det X| ≤ p! ∏ᵢ bᵢ` when the entries of row `i` are bounded by `bᵢ` -/
theorem norm_det_le_of_rows {p : ℕ} (X : Matrix (Fin p) (Fin p) ℂ) (b : Fin p → ℝ)
    (hb : ∀ i j, ‖X i j‖ ≤ b i) : ‖X.det‖ ≤ p.factorial * ∏ i, b i := by
  have hb0 : ∀ i, 0 ≤ b i := fun i => (norm_nonneg _).trans (hb i i)
  rw [det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i, X (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin p), ‖Equiv.Perm.sign σ • ∏ i, X (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), ∏ i, b i := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 : ‖Equiv.Perm.sign σ • ∏ i, X (σ i) i‖ = ‖∏ i, X (σ i) i‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [h1, norm_prod]
        calc ∏ i, ‖X (σ i) i‖ ≤ ∏ i, b (σ i) := by
              gcongr with i; exact hb _ _
          _ = ∏ i, b i := Equiv.prod_comp σ b
    _ = p.factorial * ∏ i, b i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The determinant near a matrix of rank `≤ p − 4`, perturbed by a matrix of rank `≤ 2`. -/
theorem norm_det_add_le {p : ℕ} (M₀ R N : Matrix (Fin p) (Fin p) ℂ) (hM₀ : M₀.rank + 4 ≤ p)
    (hN : N.rank ≤ 2) {μ ρ ν : ℝ} (hμ : 1 ≤ μ) (hρ1 : ρ ≤ 1)
    (hM : ∀ i j, ‖M₀ i j‖ ≤ μ) (hR : ∀ i j, ‖R i j‖ ≤ ρ) (hNb : ∀ i j, ‖N i j‖ ≤ ν) :
    ‖(M₀ + R + N).det‖ ≤ 3 ^ p * p.factorial * μ ^ p * ρ ^ 2 * (1 + ν) ^ 2 := by
  classical
  have hp : 0 < p := by omega
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hR ⟨0, hp⟩ ⟨0, hp⟩)
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans (hNb ⟨0, hp⟩ ⟨0, hp⟩)
  set g : Fin p → Fin 3 → (Fin p → ℂ) := fun i c => ![M₀ i, R i, N i] c
  set bnd : Fin 3 → ℝ := ![μ, ρ, ν]
  have hsum : M₀ + R + N = Matrix.of (fun i => ∑ c, g i c) := by
    ext i j; simp [g, Fin.sum_univ_three, add_assoc]
  have hexp : (M₀ + R + N).det = ∑ r : Fin p → Fin 3, detRowAlternating (fun i => g i (r i)) := by
    rw [hsum, det]
    exact (detRowAlternating (n := Fin p) (R := ℂ)).toMultilinearMap.map_sum g
  -- dependent rows
  have hdep : ∀ (A : Matrix (Fin p) (Fin p) ℂ) (r : Fin p → Fin 3) (c : Fin 3),
      (∀ i, r i = c → g i (r i) = A i) →
      A.rank < (Finset.univ.filter fun i => r i = c).card →
      detRowAlternating (fun i => g i (r i)) = 0 := by
    intro A r c hA hlt
    show (Matrix.of fun i => g i (r i)).det = 0
    refine det_eq_zero_of_not_linearIndependent_rows fun hli => ?_
    have hli' : LinearIndependent ℂ (fun s : {i // r i = c} => A s.1) := by
      have := hli.comp (Subtype.val : {i // r i = c} → Fin p) Subtype.val_injective
      convert this using 1
      ext s j
      exact congrFun (hA s.1 s.2).symm j
    have h1 := finrank_span_eq_card hli'
    have h2 : Submodule.span ℂ (Set.range fun s : {i // r i = c} => A s.1) ≤
        Submodule.span ℂ (Set.range A.row) :=
      Submodule.span_mono (Set.range_subset_iff.mpr fun s => ⟨s.1, rfl⟩)
    have h3 := Submodule.finrank_mono h2
    rw [h1, Matrix.finrank_span_range_row, Fintype.card_subtype] at h3
    omega
  -- the bound for one term
  have hterm : ∀ r : Fin p → Fin 3,
      ‖detRowAlternating (fun i => g i (r i))‖ ≤ p.factorial * μ ^ p * ρ ^ 2 * (1 + ν) ^ 2 := by
    intro r
    set n : Fin 3 → ℕ := fun c => (Finset.univ.filter fun i => r i = c).card
    by_cases h0 : M₀.rank < n 0
    · rw [hdep M₀ r 0 (fun i hi => by simp [g, hi]) h0, norm_zero]; positivity
    by_cases h2 : N.rank < n 2
    · rw [hdep N r 2 (fun i hi => by simp [g, hi]) h2, norm_zero]; positivity
    · have h2' : n 2 ≤ 2 := by
        by_contra hc
        exact h2 (lt_of_le_of_lt hN (by omega))
      have hn : n 0 + n 1 + n 2 = p := by
        have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
          (f := r) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at this
        simp only [n]; omega
      have hrow : ∀ i j, ‖(Matrix.of fun i => g i (r i)) i j‖ ≤ bnd (r i) := by
        intro i j
        simp only [Matrix.of_apply, g, bnd]
        generalize r i = c
        fin_cases c <;> simp [hM, hR, hNb]
      have hdet := norm_det_le_of_rows (Matrix.of fun i => g i (r i)) (fun i => bnd (r i)) hrow
      have hprod : ∏ i, bnd (r i) = μ ^ n 0 * ρ ^ n 1 * ν ^ n 2 := by
        rw [Finset.prod_comp, Finset.prod_subset (Finset.subset_univ _)]
        · rw [Fin.prod_univ_three]; simp [bnd, n]
        · intro c _ hc
          have : n c = 0 := by
            simp only [n, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hi
            exact hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          simp only [n] at this
          rw [this, pow_zero]
      have b1 : μ ^ n 0 ≤ μ ^ p := pow_le_pow_right₀ hμ (by omega)
      have b2 : ρ ^ n 1 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 (by omega)
      have b3 : ν ^ n 2 ≤ (1 + ν) ^ 2 :=
        (pow_le_pow_left₀ hν0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) h2')
      calc ‖detRowAlternating (fun i => g i (r i))‖
          = ‖(Matrix.of fun i => g i (r i)).det‖ := rfl
        _ ≤ p.factorial * ∏ i, bnd (r i) := hdet
        _ = p.factorial * (μ ^ n 0 * ρ ^ n 1 * ν ^ n 2) := by rw [hprod]
        _ ≤ p.factorial * (μ ^ p * ρ ^ 2 * (1 + ν) ^ 2) := by
            gcongr
        _ = p.factorial * μ ^ p * ρ ^ 2 * (1 + ν) ^ 2 := by ring
  rw [hexp]
  calc ‖∑ r : Fin p → Fin 3, detRowAlternating (fun i => g i (r i))‖
      ≤ ∑ r : Fin p → Fin 3, ‖detRowAlternating (fun i => g i (r i))‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Fin p → Fin 3, (p.factorial * μ ^ p * ρ ^ 2 * (1 + ν) ^ 2 : ℝ) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = 3 ^ p * p.factorial * μ ^ p * ρ ^ 2 * (1 + ν) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end Fuchs
