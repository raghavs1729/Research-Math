import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# QA/Companion — the algebra of `lem:w3-companion` (w3-mono.tex l.116–140)

**Statement** (`companion_conj`). Let `D = diag(α)` with `α` injective and nonzero. Let `A_k = P_k D P_k⁻¹`
(`k = 1, 2`) and `A'_k = (1 + p_k q_kᵀ) A_k`, and suppose `det(α_l − A'_1) = det(α_l − A'_2) ≠ 0` for every `l`
(the two `A'_k` have the same characteristic polynomial `E`, and no `α_l` is a root of `E`). Then one invertible
`S` conjugates `A_1` to `A_2` and `A'_1` to `A'_2`. For the source: `(A, A') = (C_B, C_E)` or `(U, V)`; both are
conjugate to the same normal form, so to each other.

Key computation (`det_diag_sub_vecMulVec_zero`): if `d_l = 0` and `d_n ≠ 0` for `n ≠ l`, then
`det(diag d − p rᵀ) = −p_l r_l ∏_{n ≠ l} d_n`; it gives `det(α_l − (1 + pqᵀ)D) = −α_l p_l q_l ∏_{n≠l}(α_l − α_n)`,
so `p_l q_l` is determined (the residue computation of the source).
-/

open Matrix

namespace QA

variable {m : ℕ}

theorem det_diag_sub_vecMulVec (d p r : Fin m → ℂ) (hd : ∀ i, d i ≠ 0) :
    (diagonal d - vecMulVec p r).det =
      ∏ i, d i - ∑ l, p l * r l * ∏ n ∈ Finset.univ.erase l, d n := by
  set u : Fin m → ℂ := fun i => p i / d i
  have e : diagonal d - vecMulVec p r = diagonal d * (1 - vecMulVec u r) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, diagonal_mul, vecMulVec_apply, u]
    field_simp [hd i]
  have h1 : (1 - vecMulVec u r).det = 1 - ∑ l, r l * u l := by
    rw [vecMulVec_eq (Fin 1), det_one_sub_mul_comm, det_unique]
    simp [Matrix.mul_apply, replicateRow, replicateCol]
  rw [e, det_mul, det_diagonal, h1, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ l)]
  simp only [u]
  field_simp [hd l]

/-- the products over a set, as functions of one updated coordinate, are affine -/
theorem prod_update_affine (d : Fin m → ℂ) (l : Fin m) (s : Finset (Fin m)) :
    ∃ c : ℂ, ∀ t : ℂ, ∏ n ∈ s, Function.update d l t n = ∏ n ∈ s, Function.update d l 0 n + t * c := by
  classical
  by_cases hl : l ∈ s
  · refine ⟨∏ n ∈ s \ {l}, d n, fun t => ?_⟩
    rw [Finset.prod_update_of_mem hl, Finset.prod_update_of_mem hl]; ring
  · exact ⟨0, fun t => by rw [Finset.prod_update_of_notMem hl, Finset.prod_update_of_notMem hl]; ring⟩

/-- **the key computation** -/
theorem det_diag_sub_vecMulVec_zero (d p r : Fin m → ℂ) (l : Fin m) (hl : d l = 0)
    (hd : ∀ n, n ≠ l → d n ≠ 0) :
    (diagonal d - vecMulVec p r).det = -(p l * r l * ∏ n ∈ Finset.univ.erase l, d n) := by
  classical
  set u : ℂ → Fin m → ℂ := fun t => Function.update d l t
  have hu0 : u 0 = d := by
    funext n; by_cases h : n = l
    · subst h; simp [u, hl]
    · simp [u, h]
  set g : ℂ → ℂ := fun t => (diagonal (u t) - vecMulVec p r).det
  set F : ℂ → ℂ := fun t =>
    ∏ i, u t i - ∑ k, p k * r k * ∏ n ∈ Finset.univ.erase k, u t n
  -- `g` is affine: row `l` is affine in `t`
  obtain ⟨c, hc⟩ : ∃ c, ∀ t, g t = g 0 + t * c := by
    refine ⟨(updateRow (diagonal d - vecMulVec p r) l (Pi.single l 1)).det, fun t => ?_⟩
    have hrow : diagonal (u t) - vecMulVec p r =
        updateRow (diagonal d - vecMulVec p r) l ((diagonal d - vecMulVec p r) l + t • Pi.single l 1) := by
      ext i j
      by_cases hi : i = l
      · subst hi
        simp only [updateRow_self, Matrix.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          diagonal_apply, u, Function.update_self]
        by_cases hj : i = j
        · subst hj; simp [hl]; ring
        · simp [hj, Ne.symm hj]
      · simp only [updateRow_ne hi, Matrix.sub_apply, diagonal_apply, u, Function.update_of_ne hi]
    simp only [g]
    rw [hrow, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, hu0]
  -- so is `F`
  obtain ⟨c', hc'⟩ : ∃ c', ∀ t, F t = F 0 + t * c' := by
    obtain ⟨a, ha⟩ := prod_update_affine d l Finset.univ
    choose b hb using fun k => prod_update_affine d l (Finset.univ.erase k)
    refine ⟨a - ∑ k, p k * r k * b k, fun t => ?_⟩
    have hFt : F t = (∏ i, Function.update d l 0 i + t * a) -
        ∑ k, p k * r k * (∏ n ∈ Finset.univ.erase k, Function.update d l 0 n + t * b k) := by
      simp only [F, u]; rw [ha t]; congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [hb k t]
    have hF0 : F 0 = ∏ i, Function.update d l 0 i -
        ∑ k, p k * r k * ∏ n ∈ Finset.univ.erase k, Function.update d l 0 n := rfl
    have hs : ∑ k, p k * r k * (∏ n ∈ Finset.univ.erase k, Function.update d l 0 n + t * b k) =
        ∑ k, p k * r k * ∏ n ∈ Finset.univ.erase k, Function.update d l 0 n +
          t * ∑ k, p k * r k * b k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hFt, hF0, hs]; ring
  -- they agree off `0`
  have hagree : ∀ t, t ≠ 0 → g t = F t := by
    intro t ht
    apply det_diag_sub_vecMulVec
    intro n
    by_cases h : n = l
    · subst h; simpa [u] using ht
    · simpa [u, h] using hd n h
  have h1 := hagree 1 one_ne_zero
  have h2 := hagree 2 two_ne_zero
  rw [hc, hc'] at h1 h2
  have hg0 : g 0 = F 0 := by linear_combination 2 * h1 - h2
  have : (diagonal d - vecMulVec p r).det = g 0 := by simp only [g, hu0]
  rw [this, hg0]
  simp only [F, hu0]
  rw [Finset.prod_eq_zero (Finset.mem_univ l) hl, zero_sub]
  congr 1
  rw [Finset.sum_eq_single l]
  · intro k _ hk
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ l⟩) hl, mul_zero]
  · simp

/-- `det(α_l − (1 + p qᵀ) D) = −α_l p_l q_l ∏_{n ≠ l} (α_l − α_n)` -/
theorem det_alpha {α : Fin m → ℂ} (hα : Function.Injective α) (p q : Fin m → ℂ) (l : Fin m) :
    (α l • (1 : Matrix (Fin m) (Fin m) ℂ) - (1 + vecMulVec p q) * diagonal α).det =
      -(α l * p l * q l * ∏ n ∈ Finset.univ.erase l, (α l - α n)) := by
  have e : α l • (1 : Matrix (Fin m) (Fin m) ℂ) - (1 + vecMulVec p q) * diagonal α =
      diagonal (fun n => α l - α n) - vecMulVec p (fun n => q n * α n) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, mul_diagonal, Matrix.add_apply, vecMulVec_apply,
      diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h <;> (try subst h) <;> ring
  rw [e, det_diag_sub_vecMulVec_zero _ _ _ l (sub_self _)
    (fun n hn => sub_ne_zero.mpr fun h => hn (hα h).symm)]
  ring

/-- **the normal form**: two rank-one perturbations of `D` with the same values `det(α_l − ·)`, all nonzero,
are conjugate by an invertible diagonal matrix -/
theorem diag_conj {α : Fin m → ℂ} (hα : Function.Injective α) (hα0 : ∀ l, α l ≠ 0)
    (p q p' q' : Fin m → ℂ)
    (hE : ∀ l, (α l • (1 : Matrix (Fin m) (Fin m) ℂ) - (1 + vecMulVec p q) * diagonal α).det =
      (α l • (1 : Matrix (Fin m) (Fin m) ℂ) - (1 + vecMulVec p' q') * diagonal α).det)
    (hne : ∀ l, (α l • (1 : Matrix (Fin m) (Fin m) ℂ) - (1 + vecMulVec p q) * diagonal α).det ≠ 0) :
    ∃ Δ : Fin m → ℂ, (∀ l, Δ l ≠ 0) ∧
      diagonal Δ * ((1 + vecMulVec p q) * diagonal α) = ((1 + vecMulVec p' q') * diagonal α) * diagonal Δ := by
  have hP : ∀ l, ∏ n ∈ Finset.univ.erase l, (α l - α n) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mpr fun n hn => sub_ne_zero.mpr fun h =>
      (Finset.mem_erase.mp hn).1 (hα h).symm
  have hpq : ∀ l, p l * q l = p' l * q' l := by
    intro l
    have := hE l
    rw [det_alpha hα, det_alpha hα, neg_inj] at this
    have h1 : α l * ∏ n ∈ Finset.univ.erase l, (α l - α n) ≠ 0 := mul_ne_zero (hα0 l) (hP l)
    apply mul_left_cancel₀ h1
    linear_combination this
  have hpq0 : ∀ l, p l * q l ≠ 0 := by
    intro l h
    apply hne l
    rw [det_alpha hα]
    linear_combination (-(α l * ∏ n ∈ Finset.univ.erase l, (α l - α n))) * h
  have hp : ∀ l, p l ≠ 0 := fun l h => hpq0 l (by rw [h, zero_mul])
  have hp' : ∀ l, p' l ≠ 0 := fun l h => hpq0 l (by rw [hpq l, h, zero_mul])
  refine ⟨fun l => p' l / p l, fun l => div_ne_zero (hp' l) (hp l), ?_⟩
  ext i j
  simp only [diagonal_mul, mul_diagonal, Matrix.add_apply, vecMulVec_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [hpq i]; ring
  · simp only [hij, ite_false, zero_add]
    have := hpq j
    rw [div_mul_eq_mul_div, mul_div_assoc', eq_div_iff (hp j), div_mul_eq_mul_div, div_eq_iff (hp i)]
    linear_combination (p' i * p i * α j) * this

/-- **`lem:w3-companion`, algebraic core** -/
theorem companion_conj {α : Fin m → ℂ} (hα : Function.Injective α) (hα0 : ∀ l, α l ≠ 0)
    {A₁ A₂ A₁' A₂' P₁ P₂ : Matrix (Fin m) (Fin m) ℂ} (hP₁ : IsUnit P₁.det) (hP₂ : IsUnit P₂.det)
    (hA₁ : A₁ * P₁ = P₁ * diagonal α) (hA₂ : A₂ * P₂ = P₂ * diagonal α) {p₁ q₁ p₂ q₂ : Fin m → ℂ}
    (hA₁' : A₁' = (1 + vecMulVec p₁ q₁) * A₁) (hA₂' : A₂' = (1 + vecMulVec p₂ q₂) * A₂)
    (hE : ∀ l, (α l • (1 : Matrix (Fin m) (Fin m) ℂ) - A₁').det = (α l • 1 - A₂').det)
    (hne : ∀ l, (α l • (1 : Matrix (Fin m) (Fin m) ℂ) - A₁').det ≠ 0) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ, IsUnit S.det ∧ A₁ * S = S * A₂ ∧ A₁' * S = S * A₂' := by
  -- eigen-coordinates
  have conj : ∀ {A A' P : Matrix (Fin m) (Fin m) ℂ} {p q : Fin m → ℂ}, IsUnit P.det →
      A * P = P * diagonal α → A' = (1 + vecMulVec p q) * A →
      P⁻¹ * A' * P = (1 + vecMulVec (P⁻¹ *ᵥ p) (q ᵥ* P)) * diagonal α := by
    intro A A' P p q hP hA hA'
    have hPi : P⁻¹ * P = 1 := nonsing_inv_mul P hP
    have hv : vecMulVec (P⁻¹ *ᵥ p) (q ᵥ* P) = P⁻¹ * vecMulVec p q * P := by
      ext i j
      simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, vecMul, dotProduct, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    calc P⁻¹ * A' * P = P⁻¹ * (1 + vecMulVec p q) * (A * P) := by rw [hA']; simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (1 + vecMulVec p q) * P * diagonal α := by rw [hA]; simp only [Matrix.mul_assoc]
      _ = (1 + P⁻¹ * vecMulVec p q * P) * diagonal α := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPi]
      _ = _ := by rw [hv]
  have hdet : ∀ {A' P : Matrix (Fin m) (Fin m) ℂ}, IsUnit P.det → ∀ c : ℂ,
      (c • (1 : Matrix (Fin m) (Fin m) ℂ) - P⁻¹ * A' * P).det = (c • 1 - A').det := by
    intro A' P hP c
    have hPi : P⁻¹ * P = 1 := nonsing_inv_mul P hP
    have : c • (1 : Matrix (Fin m) (Fin m) ℂ) - P⁻¹ * A' * P = P⁻¹ * (c • 1 - A') * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPi]
    rw [this, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, mul_nonsing_inv P hP, det_one, one_mul]
  have c₁ := conj hP₁ hA₁ hA₁'
  have c₂ := conj hP₂ hA₂ hA₂'
  obtain ⟨Δ, hΔ0, hΔ⟩ := diag_conj hα hα0 (P₁⁻¹ *ᵥ p₁) (q₁ ᵥ* P₁) (P₂⁻¹ *ᵥ p₂) (q₂ ᵥ* P₂)
    (fun l => by rw [← c₁, ← c₂, hdet hP₁, hdet hP₂]; exact hE l)
    (fun l => by rw [← c₁, hdet hP₁]; exact hne l)
  -- `S = P₁ Δ⁻¹ P₂⁻¹`
  set Di : Matrix (Fin m) (Fin m) ℂ := diagonal fun l => (Δ l)⁻¹
  have hDi : Di * diagonal Δ = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one with l; exact inv_mul_cancel₀ (hΔ0 l)
  have hDi' : diagonal Δ * Di = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one with l; exact mul_inv_cancel₀ (hΔ0 l)
  refine ⟨P₁ * Di * P₂⁻¹, ?_, ?_, ?_⟩
  · rw [det_mul, det_mul]
    refine (hP₁.mul ?_).mul ?_
    · rw [det_diagonal]; exact (Finset.prod_ne_zero_iff.mpr fun l _ => inv_ne_zero (hΔ0 l)).isUnit
    · rw [det_nonsing_inv]; exact hP₂.ringInverse
  · -- `A₁ S = S A₂`
    have h1 : A₁ = P₁ * diagonal α * P₁⁻¹ := by
      rw [← hA₁, Matrix.mul_assoc, mul_nonsing_inv P₁ hP₁, Matrix.mul_one]
    have h2 : A₂ = P₂ * diagonal α * P₂⁻¹ := by
      rw [← hA₂, Matrix.mul_assoc, mul_nonsing_inv P₂ hP₂, Matrix.mul_one]
    rw [h1, h2]
    have hc : diagonal α * Di = Di * diagonal α := by
      simp only [Di, diagonal_mul_diagonal, mul_comm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P₁⁻¹ P₁, nonsing_inv_mul P₁ hP₁, Matrix.one_mul,
      ← Matrix.mul_assoc P₂⁻¹ P₂, nonsing_inv_mul P₂ hP₂, Matrix.one_mul, ← Matrix.mul_assoc (diagonal α),
      hc, Matrix.mul_assoc]
  · -- `A₁' S = S A₂'`
    have h1 : A₁' = P₁ * (P₁⁻¹ * A₁' * P₁) * P₁⁻¹ := by
      simp only [← Matrix.mul_assoc, mul_nonsing_inv P₁ hP₁, Matrix.one_mul]
      rw [Matrix.mul_assoc, mul_nonsing_inv P₁ hP₁, Matrix.mul_one]
    have h2 : A₂' = P₂ * (P₂⁻¹ * A₂' * P₂) * P₂⁻¹ := by
      simp only [← Matrix.mul_assoc, mul_nonsing_inv P₂ hP₂, Matrix.one_mul]
      rw [Matrix.mul_assoc, mul_nonsing_inv P₂ hP₂, Matrix.mul_one]
    set B₁ := P₁⁻¹ * A₁' * P₁
    set B₂ := P₂⁻¹ * A₂' * P₂
    clear_value B₁ B₂
    have key : diagonal Δ * B₁ = B₂ * diagonal Δ := by rw [c₁, c₂]; exact hΔ
    have hB : B₁ * Di = Di * B₂ := by
      calc B₁ * Di = (Di * diagonal Δ) * B₁ * Di := by rw [hDi, Matrix.one_mul]
        _ = Di * (diagonal Δ * B₁) * Di := by simp only [Matrix.mul_assoc]
        _ = Di * (B₂ * diagonal Δ) * Di := by rw [key]
        _ = Di * B₂ * (diagonal Δ * Di) := by simp only [Matrix.mul_assoc]
        _ = Di * B₂ := by rw [hDi', Matrix.mul_one]
    rw [h1, h2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P₁⁻¹ P₁, nonsing_inv_mul P₁ hP₁, Matrix.one_mul,
      ← Matrix.mul_assoc P₂⁻¹ P₂, nonsing_inv_mul P₂ hP₂, Matrix.one_mul, ← Matrix.mul_assoc B₁, hB,
      Matrix.mul_assoc]

end QA
