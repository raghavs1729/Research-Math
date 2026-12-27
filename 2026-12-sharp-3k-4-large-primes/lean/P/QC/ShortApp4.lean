import P.QC.ShortApp3

/-!
# QC/ShortApp4 — two lists: `c_i ⊗ p_j = p_i ⊗ c_j` (Q22)

`pair_rel`: prop:w3-short for one pair of lists, from `short_core`, the group input `GroupHyp` and the
genericity of `p` (`hgen`).
-/

open Polynomial Finset Matrix
open scoped Kronecker

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] [Algebra ℂ k]

variable {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] {m₁ : ℕ} (e₁ : ι₁ ≃ Fin m₁)
  {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] {m₂ : ℕ} (e₂ : ι₂ ≃ Fin m₂)
  {Q : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q)
  (B₁ E₁ : ι₁ → ℤ) (hBE₁ : ∀ a, B₁ a ≤ E₁ a) (hgap₁ : ∀ a a', e₁ a < e₁ a' → E₁ a + 1 < B₁ a')
  (hwrap₁ : ∀ a a', E₁ a' + 1 < B₁ a + Q)
  (B₂ E₂ : ι₂ → ℤ) (hBE₂ : ∀ a, B₂ a ≤ E₂ a) (hgap₂ : ∀ a a', e₂ a < e₂ a' → E₂ a + 1 < B₂ a')
  (hwrap₂ : ∀ a a', E₂ a' + 1 < B₂ a + Q)

theorem det_NL : (NL (k := k) e₁ q B₁ E₁).det = (Mtp (q := q) (m := m₁) B₁ E₁).det.map (algebraMap ℂ k) := by
  rw [NL, det_submatrix_equiv_self]
  exact (RingHom.map_det (mapRingHom (algebraMap ℂ k)) _).symm

include hq hQ hBE₁ hgap₁ hwrap₁ hBE₂ hgap₂ hwrap₂ in
theorem det_Nk (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {R : ℕ} (hR₁ : ∑ a, (E₁ a - B₁ a).toNat = R)
    (hR₂ : ∑ a, (E₂ a - B₂ a).toNat = R) :
    ∃ κd : k, κd ≠ 0 ∧ (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂).det =
      C κd * (X - C (algebraMap ℂ k (q ^ (-1 : ℤ)))) ^ (m₂ + m₁) *
        (X - C (algebraMap ℂ k (q ^ ((R : ℤ) - 1)))) ^ ((m₁ - 1) * m₂ + (m₂ - 1) * m₁) := by
  obtain ⟨κ₁, hκ₁, h₁⟩ := det_Mtp_roots e₁ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ hm₁
  obtain ⟨κ₂, hκ₂, h₂⟩ := det_Mtp_roots e₂ hq hQ B₂ E₂ hBE₂ hgap₂ hwrap₂ hm₂
  rw [hR₁] at h₁
  rw [hR₂] at h₂
  refine ⟨algebraMap ℂ k κ₁ ^ m₂ * algebraMap ℂ k κ₂ ^ m₁,
    mul_ne_zero (pow_ne_zero _ ((_root_.map_ne_zero _).2 hκ₁)) (pow_ne_zero _ ((_root_.map_ne_zero _).2 hκ₂)), ?_⟩
  rw [Nk, det_kronecker, det_NL, det_NL, h₁, h₂, Fintype.card_congr e₁, Fintype.card_congr e₂,
    Fintype.card_fin, Fintype.card_fin]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, C_mul, C_pow]
  generalize X - C (algebraMap ℂ k (q ^ (-1 : ℤ))) = A
  generalize X - C (algebraMap ℂ k (q ^ ((R : ℤ) - 1))) = B
  ring

/-- an extension of `n ↦ Hf n` to `k`, through the powers of `q` -/
def Hk (s0 : ℕ → ι₁ × ι₂ → k) (q' : k) (Q : ℕ) : k → ι₁ × ι₂ → k := fun t =>
  if h : ∃ s, s < Q ∧ q' ^ s = t then s0 (Nat.find h) else 0

theorem Hk_pow (s0 : ℕ → ι₁ × ι₂ → k) {q' : k} (hq' : IsPrimitiveRoot q' Q) {s : ℕ} (hs : s < Q) :
    Hk s0 q' Q (q' ^ s) = s0 s := by
  have h : ∃ s', s' < Q ∧ q' ^ s' = q' ^ s := ⟨s, hs, rfl⟩
  simp only [Hk, dif_pos h]
  congr 1
  obtain ⟨h1, h2⟩ := Nat.find_spec h
  exact hq'.pow_inj h1 hs h2

include hq hQ hBE₁ hgap₁ hwrap₁ hBE₂ hgap₂ hwrap₂ in
theorem Nk_pow0 {q₀ : ℕ} (hB₁q : ∀ a, (q ^ B₁ a) ^ q₀ = 1) (hB₂q : ∀ a, (q ^ B₂ a) ^ q₀ = 1) :
    ((Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂).map (evalRingHom 0)) ^ q₀ = 1 := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  rw [Nk_coeff0, ← Matrix.map_pow, kron_pow,
    compan_pow_B e₁ B₁ E₁ hBE₁ hgap₁ hq0 hQ hq hwrap₁ hB₁q,
    compan_pow_B e₂ B₂ E₂ hBE₂ hgap₂ hq0 hQ hq hwrap₂ hB₂q, one_kronecker_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

include hq hQ hBE₁ hgap₁ hwrap₁ hBE₂ hgap₂ hwrap₂ in
theorem Nk_pow2 {q₀ : ℕ} (hE₁q : ∀ a, (q ^ E₁ a) ^ q₀ = 1) (hE₂q : ∀ a, (q ^ E₂ a) ^ q₀ = 1) :
    ((Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂).map fun p => p.coeff 2) ^ q₀ =
      (algebraMap ℂ k (cR (q := q) B₁ E₁ m₁ * cR (q := q) B₂ E₂ m₂)) ^ q₀ • 1 := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  rw [Nk_coeff2, _root_.smul_pow, ← Matrix.map_pow, kron_pow,
    compan_pow_E e₁ B₁ E₁ hBE₁ hgap₁ hq0 hQ hq hwrap₁ hE₁q,
    compan_pow_E e₂ B₂ E₂ hBE₂ hgap₂ hq0 hQ hq hwrap₂ hE₂q, one_kronecker_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

include hq hQ hBE₁ hgap₁ hwrap₁ hBE₂ hgap₂ hwrap₂ in
theorem roots_k {R : ℕ} (hR₁ : ∑ a, (E₁ a - B₁ a).toNat = R) (hR₂ : ∑ a, (E₂ a - B₂ a).toNat = R)
    (hQR : Q = 4 * R) {q₀ J : ℕ} (hq₀ : 0 < q₀) (hJ4 : 4 * q₀ * J < Q) :
    ∀ a b j n : ℕ, a + b = 2 * n → j ≤ J →
      ((algebraMap ℂ k (cR (q := q) B₁ E₁ m₁ * cR (q := q) B₂ E₂ m₂)) ^ q₀) ^ n *
        (algebraMap ℂ k q) ^ (j * q₀) *
        ((-algebraMap ℂ k (q ^ (-1 : ℤ))) ^ a * (-algebraMap ℂ k (q ^ ((R : ℤ) - 1))) ^ b) ^ q₀ = 1 →
      j = 0 := by
  intro a b j n hab hj h
  apply roots_arith hq hQR hq₀ a b j n hab (by nlinarith)
  apply (algebraMap ℂ k).injective
  rw [map_one, ← h]
  have e1 := cR_eq (q := q) e₁ hQ B₁ E₁ hBE₁ hgap₁ hwrap₁
  have e2 := cR_eq (q := q) e₂ hQ B₂ E₂ hBE₂ hgap₂ hwrap₂
  rw [hR₁] at e1; rw [hR₂] at e2
  simp only [map_mul, map_pow, map_neg, e1, e2]

end Circle.QC
