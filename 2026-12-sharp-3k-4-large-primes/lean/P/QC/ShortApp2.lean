import P.QC.ShortApp1
import P.QC.Rank2

/-!
# QC/ShortApp2 — two lists: the recurrence of `h_i ⊗ h_j` (Q22)

Two runs of digits (lists `i ≠ j`) on the same grid, over a field `k ⊇ ℂ`. `Nk = Mtp_i ⊗ Mtp_j` (mapped to
`k[T]`), `Hf s = h_i(q^s) ⊗ h_j(q^s)`; `Nk(q^s) Hf s = κ(s) Hf (s+1)` (`Nk_mulVec`), so the rows of the core
kill `Hf s` once `P₀` kills `Hf (s+l)` (`rws_Hf`).
-/

open Polynomial Finset Matrix
open scoped Kronecker

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

theorem kron_pow {α : Type*} [CommRing α] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m α) (B : Matrix n n α) (j : ℕ) : (A ⊗ₖ B) ^ j = (A ^ j) ⊗ₖ (B ^ j) := by
  induction j with
  | zero => simp [one_kronecker_one]
  | succ j ih => rw [pow_succ, ih, ← mul_kronecker_mul, pow_succ, pow_succ]

theorem submatrix_pow_equiv {α : Type*} [CommRing α] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m m α) (e : n ≃ m) (j : ℕ) : (M.submatrix e e) ^ j = (M ^ j).submatrix e e := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, submatrix_mul_equiv, pow_succ]

theorem kron_map {α β : Type*} [CommRing α] [CommRing β] (f : α →+* β) {m n : Type*} (A : Matrix m m α)
    (B : Matrix n n α) : (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [kronecker_apply]

variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] [Algebra ℂ k]

/-- the recurrence matrix of a run, over `k`, on the run's own index type -/
def NL {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (e : ι ≃ Fin m) (q : ℂ) (B E : ι → ℤ) :
    Matrix ι ι k[X] :=
  ((Mtp (q := q) (m := m) B E).map (Polynomial.map (algebraMap ℂ k))).submatrix e e

/-- `h(q^s)` of a run, over `k` -/
def hk {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (e : ι ≃ Fin m) (q : ℂ) (B E : ι → ℤ) (s : ℕ) :
    ι → k := fun x => algebraMap ℂ k (hv (q := q) (m := m) B E (q ^ (s : ℤ)) (e x))

variable {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] {m₁ : ℕ} (e₁ : ι₁ ≃ Fin m₁)
  {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] {m₂ : ℕ} (e₂ : ι₂ ≃ Fin m₂)
  {Q : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q)
  (B₁ E₁ : ι₁ → ℤ) (hBE₁ : ∀ a, B₁ a ≤ E₁ a) (hgap₁ : ∀ a a', e₁ a < e₁ a' → E₁ a + 1 < B₁ a')
  (hwrap₁ : ∀ a a', E₁ a' + 1 < B₁ a + Q)
  (B₂ E₂ : ι₂ → ℤ) (hBE₂ : ∀ a, B₂ a ≤ E₂ a) (hgap₂ : ∀ a a', e₂ a < e₂ a' → E₂ a + 1 < B₂ a')
  (hwrap₂ : ∀ a a', E₂ a' + 1 < B₂ a + Q)

/-- `N = Mtp_i ⊗ Mtp_j` -/
def Nk : Matrix (ι₁ × ι₂) (ι₁ × ι₂) k[X] := NL (k := k) e₁ q B₁ E₁ ⊗ₖ NL (k := k) e₂ q B₂ E₂

/-- `h_i(q^s) ⊗ h_j(q^s)` -/
def Hf (s : ℕ) : ι₁ × ι₂ → k := fun c => hk (k := k) e₁ q B₁ E₁ s c.1 * hk (k := k) e₂ q B₂ E₂ s c.2

/-- the scalar of the recurrence -/
def kap (s : ℕ) : k := algebraMap ℂ k ((1 - cR (q := q) B₁ E₁ m₁ * q ^ (s : ℤ)) *
  (1 - cR (q := q) B₂ E₂ m₂ * q ^ (s : ℤ)))

theorem eval_map_alg (p : ℂ[X]) (t : ℂ) : (p.map (algebraMap ℂ k)).eval (algebraMap ℂ k t) =
    algebraMap ℂ k (p.eval t) := by
  rw [eval_map, eval₂_at_apply]

include hq hQ hBE₁ hgap₁ hwrap₁ hBE₂ hgap₂ hwrap₂ in
theorem Nk_mulVec (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (s : ℕ) :
    (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂).map (eval (algebraMap ℂ k q ^ s)) *ᵥ Hf e₁ e₂ (q := q) B₁ E₁ B₂ E₂ s =
      kap (k := k) (q := q) B₁ E₁ B₂ E₂ (m₁ := m₁) (m₂ := m₂) s • Hf e₁ e₂ (q := q) B₁ E₁ B₂ E₂ (s + 1) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hT : q ^ (s : ℤ) ≠ 0 := zpow_ne_zero _ hq0
  have ht : algebraMap ℂ k q ^ s = algebraMap ℂ k (q ^ (s : ℤ)) := by rw [zpow_natCast, map_pow]
  have h1 := Mt_mulVec_hv e₁ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ hT hm₁
  have h2 := Mt_mulVec_hv e₂ hq hQ B₂ E₂ hBE₂ hgap₂ hwrap₂ hT hm₂
  have hqs : q * q ^ (s : ℤ) = q ^ ((s + 1 : ℕ) : ℤ) := by push_cast; rw [zpow_add_one₀ hq0, mul_comm]
  rw [hqs] at h1 h2
  funext ⟨a, b⟩
  simp only [mulVec, dotProduct, Matrix.map_apply, Nk, kronecker_apply, NL, submatrix_apply, Hf, hk, kap,
    Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, eval_mul, ht, eval_map_alg]
  have e1 := congrArg (algebraMap ℂ k) (congrFun h1 (e₁ a))
  have e2 := congrArg (algebraMap ℂ k) (congrFun h2 (e₂ b))
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, ← Mtp_eval, Matrix.map_apply]
    at e1 e2
  rw [← Equiv.sum_comp e₁] at e1
  rw [← Equiv.sum_comp e₂] at e2
  rw [map_mul]
  calc ∑ x, ∑ y, algebraMap ℂ k (eval (q ^ (s : ℤ)) (Mtp B₁ E₁ (e₁ a) (e₁ x))) *
        algebraMap ℂ k (eval (q ^ (s : ℤ)) (Mtp B₂ E₂ (e₂ b) (e₂ y))) *
        (algebraMap ℂ k (hv B₁ E₁ (q ^ (s : ℤ)) (e₁ x)) * algebraMap ℂ k (hv B₂ E₂ (q ^ (s : ℤ)) (e₂ y)))
      = (∑ x, algebraMap ℂ k (eval (q ^ (s : ℤ)) (Mtp B₁ E₁ (e₁ a) (e₁ x))) *
          algebraMap ℂ k (hv B₁ E₁ (q ^ (s : ℤ)) (e₁ x))) *
        (∑ y, algebraMap ℂ k (eval (q ^ (s : ℤ)) (Mtp B₂ E₂ (e₂ b) (e₂ y))) *
          algebraMap ℂ k (hv B₂ E₂ (q ^ (s : ℤ)) (e₂ y))) := by
        rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by rw [e1, e2]; ring

theorem eval_sub' (q' t : k) (p : k[X]) : (sub q' p).eval t = p.eval (q' * t) := by
  simp [sub_apply, eval_comp]

include hq hQ hBE₁ hgap₁ hwrap₁ hBE₂ hgap₂ hwrap₂ in
/-- the rows kill `h ⊗ h` once `P₀` does further along -/
theorem rws_Hf (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (P0 : ι₁ × ι₂ → k[X]) :
    ∀ l s, ∑ c, (rws (algebraMap ℂ k q) (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂) P0 l c).eval
        (algebraMap ℂ k q ^ s) * Hf e₁ e₂ (q := q) B₁ E₁ B₂ E₂ s c =
      (∏ i ∈ Finset.range l, kap (k := k) (q := q) B₁ E₁ B₂ E₂ (m₁ := m₁) (m₂ := m₂) (s + i)) *
        ∑ c, (P0 c).eval (algebraMap ℂ k q ^ (s + l)) * Hf e₁ e₂ (q := q) B₁ E₁ B₂ E₂ (s + l) c := by
  intro l
  induction l with
  | zero => intro s; simp [rws_zero]
  | succ l ih =>
    intro s
    simp only [rws_succ, eval_finsetSum, eval_mul, eval_sub', Finset.sum_mul]
    rw [Finset.sum_comm]
    have hN := Nk_mulVec (k := k) e₁ e₂ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ B₂ E₂ hBE₂ hgap₂ hwrap₂ hm₁ hm₂ s
    have step : ∀ c', ∑ c, (rws (algebraMap ℂ k q) (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂) P0 l c').eval
          (algebraMap ℂ k q * algebraMap ℂ k q ^ s) *
          ((Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂) c' c).eval (algebraMap ℂ k q ^ s) *
          Hf e₁ e₂ (q := q) B₁ E₁ B₂ E₂ s c =
        kap (k := k) (q := q) B₁ E₁ B₂ E₂ (m₁ := m₁) (m₂ := m₂) s *
          ((rws (algebraMap ℂ k q) (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂) P0 l c').eval
            (algebraMap ℂ k q ^ (s + 1)) * Hf e₁ e₂ (q := q) B₁ E₁ B₂ E₂ (s + 1) c') := by
      intro c'
      have := congrFun hN c'
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [show algebraMap ℂ k q * algebraMap ℂ k q ^ s = algebraMap ℂ k q ^ (s + 1) by ring]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, this]; ring
    rw [Finset.sum_congr rfl fun c' _ => step c', ← Finset.mul_sum, ih (s + 1), Finset.prod_range_succ']
    rw [show s + 1 + l = s + (l + 1) by ring]
    simp only [add_zero]
    rw [Finset.prod_congr rfl fun i _ => by rw [show s + 1 + i = s + (i + 1) by ring]]
    ring

end Circle.QC
