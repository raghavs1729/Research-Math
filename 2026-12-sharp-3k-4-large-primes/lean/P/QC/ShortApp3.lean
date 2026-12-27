import P.QC.ShortApp2

/-!
# QC/ShortApp3 — two lists: the relation `c_i ⊗ p_j = p_i ⊗ c_j` (Q22)

`pair_rel`: the proof of prop:w3-short for one pair of lists, with the group input in the exact tensor form
it is used (`GroupHyp`) and the genericity of `p` (`hgen`) as hypotheses.
-/

open Polynomial Finset Matrix
open scoped Kronecker

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] [Algebra ℂ k]

/-- the group input for one pair of lists, in the form used: a subspace of `k^{ι₁ × ι₂}` invariant under
`C_B ⊗ C_B'` and `C_E ⊗ C_E'` that contains a nonzero pure tensor is everything, or contains `a ⊗ φ a`
for all `a`, for one invertible `φ` (`w3-mono.tex` thm:w3-blocks(a), cor:w3-joint-companion; see
`QuarterGroupInput` in `QC/ShortTest` for the derivation) -/
def GroupHyp (k : Type*) [Field k] [Algebra ℂ k] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (CB CE : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) : Prop :=
  ∀ L : Submodule k (ι₁ × ι₂ → k), (∀ y ∈ L, CB.map (algebraMap ℂ k) *ᵥ y ∈ L) →
    (∀ y ∈ L, CE.map (algebraMap ℂ k) *ᵥ y ∈ L) →
    (∃ (u : ι₁ → k) (v : ι₂ → k), u ≠ 0 ∧ v ≠ 0 ∧ (fun c => u c.1 * v c.2) ∈ L) →
    L = ⊤ ∨ ∃ (φm : Matrix ι₂ ι₁ ℂ) (ψm : Matrix ι₁ ι₂ ℂ), ψm * φm = 1 ∧ φm * ψm = 1 ∧
      ∀ a : ι₁ → k, (fun c => a c.1 * ((φm.map (algebraMap ℂ k)) *ᵥ a) c.2) ∈ L

/-- the arithmetic of the eigenvalues: `q^{4 q₀ j} = 1` forces `j = 0` -/
theorem roots_arith {Q R q₀ : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q Q) (hQR : Q = 4 * R) (hq₀ : 0 < q₀)
    (a b j n : ℕ) (hab : a + b = 2 * n) (hj : 4 * q₀ * j < Q)
    (h : ((q ^ (1 - (R : ℤ)) * q ^ (1 - (R : ℤ))) ^ q₀) ^ n * q ^ (j * q₀) *
      ((-q ^ (-1 : ℤ)) ^ a * (-q ^ ((R : ℤ) - 1)) ^ b) ^ q₀ = 1) : j = 0 := by
  have hQ : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · omega
    · exact h0
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hsign : ((-q ^ (-1 : ℤ)) ^ a * (-q ^ ((R : ℤ) - 1)) ^ b) =
      (q ^ (-1 : ℤ)) ^ a * (q ^ ((R : ℤ) - 1)) ^ b := by
    rw [neg_pow, neg_pow (q ^ ((R : ℤ) - 1))]
    have : ((-1 : ℂ)) ^ a * (-1) ^ b = 1 := by rw [← pow_add, hab, pow_mul]; simp
    linear_combination ((q ^ (-1 : ℤ)) ^ a * (q ^ ((R : ℤ) - 1)) ^ b) * this
  rw [hsign] at h
  simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hq0, ← mul_zpow] at h
  have hE : q ^ ((q₀ : ℤ) * ((j : ℤ) - R * a)) = 1 := by
    rw [← h]
    congr 1
    have hb : (b : ℤ) = 2 * n - a := by omega
    push_cast
    rw [hb]; ring
  have hdvd := (hq.zpow_eq_one_iff_dvd _).1 hE
  have h4 : (Q : ℤ) ∣ 4 * q₀ * j := by
    have : (4 : ℤ) * q₀ * j = 4 * ((q₀ : ℤ) * ((j : ℤ) - R * a)) + (Q : ℤ) * (q₀ * a) := by
      rw [hQR]; push_cast; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hdvd 4) (dvd_mul_right _ _)
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) (by exact_mod_cast hj) h4
  rcases mul_eq_zero.1 this with h | h
  · omega
  · exact_mod_cast h

variable {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] {m₁ : ℕ} (e₁ : ι₁ ≃ Fin m₁)
  {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] {m₂ : ℕ} (e₂ : ι₂ ≃ Fin m₂)
  {Q : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q)
  (B₁ E₁ : ι₁ → ℤ) (hBE₁ : ∀ a, B₁ a ≤ E₁ a) (hgap₁ : ∀ a a', e₁ a < e₁ a' → E₁ a + 1 < B₁ a')
  (hwrap₁ : ∀ a a', E₁ a' + 1 < B₁ a + Q)
  (B₂ E₂ : ι₂ → ℤ) (hBE₂ : ∀ a, B₂ a ≤ E₂ a) (hgap₂ : ∀ a a', e₂ a < e₂ a' → E₂ a + 1 < B₂ a')
  (hwrap₂ : ∀ a a', E₂ a' + 1 < B₂ a + Q)

/-- `C_B` of a run on its own index type -/
def CBr {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (e : ι ≃ Fin m) (q : ℂ) (B : ι → ℤ) :
    Matrix ι ι ℂ := (compan m (polB (q := q) B)).submatrix e e

/-- `C_E` of a run on its own index type -/
def CEr {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (e : ι ≃ Fin m) (q : ℂ) (E : ι → ℤ) :
    Matrix ι ι ℂ := (compan m (polE (q := q) E)).submatrix e e

theorem NL_coeff0 : (NL (k := k) e₁ q B₁ E₁).map (fun p => p.coeff 0) = (CBr e₁ q B₁).map (algebraMap ℂ k) := by
  ext a a'
  simp only [Matrix.map_apply, NL, submatrix_apply, coeff_map, CBr]
  rw [← Mtp_coeff0 (q := q) (m := m₁) B₁ E₁]; rfl

theorem NL_coeff1 : (NL (k := k) e₁ q B₁ E₁).map (fun p => p.coeff 1) =
    algebraMap ℂ k (-cR (q := q) B₁ E₁ m₁) • (CEr e₁ q E₁).map (algebraMap ℂ k) := by
  ext a a'
  simp only [Matrix.map_apply, NL, submatrix_apply, coeff_map, CEr, Matrix.smul_apply, smul_eq_mul]
  rw [← map_mul, ← smul_eq_mul, ← Matrix.smul_apply, ← Mtp_coeff1 (q := q) (m := m₁) B₁ E₁]; rfl

theorem NL_coeff0' (a a' : ι₁) : ((NL (k := k) e₁ q B₁ E₁) a a').coeff 0 =
    algebraMap ℂ k (CBr e₁ q B₁ a a') := by
  have := congrFun (congrFun (NL_coeff0 (k := k) e₁ B₁ E₁ (q := q)) a) a'
  simpa only [Matrix.map_apply] using this

theorem NL_coeff1' (a a' : ι₁) : ((NL (k := k) e₁ q B₁ E₁) a a').coeff 1 =
    algebraMap ℂ k (-cR (q := q) B₁ E₁ m₁) * algebraMap ℂ k (CEr e₁ q E₁ a a') := by
  have := congrFun (congrFun (NL_coeff1 (k := k) e₁ B₁ E₁ (q := q)) a) a'
  simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using this

theorem NL_natDegree (a a' : ι₁) : ((NL (k := k) e₁ q B₁ E₁) a a').natDegree ≤ 1 :=
  (natDegree_map_le).trans (Mtp_natDegree B₁ E₁ _ _)

theorem Nk_coeff0 : (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂).map (evalRingHom 0) =
    (CBr e₁ q B₁ ⊗ₖ CBr e₂ q B₂).map (algebraMap ℂ k) := by
  rw [kron_map]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.map_apply, Nk, kronecker_apply, coe_evalRingHom, eval_mul, ← coeff_zero_eq_eval_zero,
    NL_coeff0']

theorem Nk_coeff2 : (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂).map (fun p => p.coeff 2) =
    algebraMap ℂ k (cR (q := q) B₁ E₁ m₁ * cR (q := q) B₂ E₂ m₂) •
      (CEr e₁ q E₁ ⊗ₖ CEr e₂ q E₂).map (algebraMap ℂ k) := by
  rw [kron_map]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.map_apply, Nk, kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_mul_of_natDegree_le_g (NL_natDegree e₁ B₁ E₁ a a')
    (NL_natDegree e₂ B₂ E₂ b b')]
  rw [NL_coeff1', NL_coeff1']
  simp only [map_mul, map_neg]
  ring

include hgap₁ hBE₁ in
theorem compan_pow_B (hq0 : q ≠ 0) (hQ' : 0 < Q) (hq' : IsPrimitiveRoot q Q)
    (hwrap' : ∀ a a', E₁ a' + 1 < B₁ a + Q) {q₀ : ℕ} (hBq : ∀ a, (q ^ B₁ a) ^ q₀ = 1) :
    CBr e₁ q B₁ ^ q₀ = 1 := by
  rw [CBr, submatrix_pow_equiv, polB, compan_pow e₁ (fun a => q ^ B₁ a) ?_ hBq]
  · simp
  · intro a a' h
    apply B_injective e₁ B₁ E₁ hBE₁ hgap₁
    exact injOn_pow hq' hQ' B₁ E₁ (hwrap_of B₁ E₁ hwrap')
      ((mem_digU B₁ E₁).2 ⟨a, le_rfl, hBE₁ a⟩) ((mem_digU B₁ E₁).2 ⟨a', le_rfl, hBE₁ a'⟩) h

include hgap₁ hBE₁ in
theorem compan_pow_E (hq0 : q ≠ 0) (hQ' : 0 < Q) (hq' : IsPrimitiveRoot q Q)
    (hwrap' : ∀ a a', E₁ a' + 1 < B₁ a + Q) {q₀ : ℕ} (hEq : ∀ a, (q ^ E₁ a) ^ q₀ = 1) :
    CEr e₁ q E₁ ^ q₀ = 1 := by
  rw [CEr, submatrix_pow_equiv, polE, compan_pow e₁ (fun a => q ^ E₁ a) ?_ hEq]
  · simp
  · intro a a' h
    apply E_injective e₁ B₁ E₁ hBE₁ hgap₁
    exact injOn_pow hq' hQ' B₁ E₁ (hwrap_of B₁ E₁ hwrap')
      ((mem_digU B₁ E₁).2 ⟨a, hBE₁ a, le_rfl⟩) ((mem_digU B₁ E₁).2 ⟨a', hBE₁ a', le_rfl⟩) h

end Circle.QC
