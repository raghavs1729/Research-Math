import P.QF2.SymMat
import P.QF2.ColRec
import P.QF2.GridOK

/-!
# QF2/Kernel1 — the forms `H_t` in the variables `y_j` and their recurrence

`H_t(y) = f(1, G(t)ᵗ y)`, `y_j` indexed by the row exponent `j = e a'` (`Hm`); `rename e (Hpol G n f) = H_{q^n}`.

* `atOne_isHomogeneous`: `f(1, x)` is a form of degree `b`;
* `substT_Hm` — **`H_t(M̃(t)ᵗ y) = (1 − ct)^b H_{qt}(y)`** (`w3-roots.tex` l.47: `𝗁(qT) = 𝖬(T) 𝗁(T)`),
  from the column recurrence `QF2/ColRec`;
* `Hm_ne_zero` — `H_{q^n} ≠ 0` for `R ≤ n < Q` (`G(q^n)` invertible, `f(1,·) ≠ 0`; `w3-roots.tex` l.48).
-/

open MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF2

open Circle.QB Circle.QF Circle.QC

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Q : ℕ} {l : Fin 3}

/-- the linear forms `x_v = Σ_j G(t)_{j,a} y_j` (zero off list `l`) -/
def Lt (G : LGrid T Q l) (t : ℂ) (v : Idx m₁ m₂ m₃) : MvPolynomial (Fin G.m) ℂ :=
  if hv : listOf v = l then ∑ j : Fin G.m, C (HvalC (q := zq Q) G.B G.E ⟨v, hv⟩ ((j : ℕ) : ℤ) t) * X j else 0

/-- `H_t(y) = f(1, G(t)ᵗ y)` -/
def Hm (G : LGrid T Q l) (t : ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (Fin G.m) ℂ :=
  aeval (Lt G t) (atOne f)

lemma rename_linPoly (G : LGrid T Q l) (t : ℂ) (v : Idx m₁ m₂ m₃) :
    rename G.e (linPoly G t v) = Lt G t v := by
  unfold linPoly Lt
  split_ifs with hv
  · simp only [map_sum, map_mul, rename_X, rename_C, HvalC, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Fintype.sum_equiv G.e _ _ (fun a' => by rw [mul_div_assoc, C_mul]; ring)
  · simp

lemma rename_Hpol (G : LGrid T Q l) (n : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    rename G.e (Hpol G n f) = Hm G (zq Q ^ (n : ℤ)) f := by
  rw [Hpol, Hm, ← AlgHom.comp_apply, comp_aeval]
  rw [show (fun i => rename G.e (linPoly G (zq Q ^ (n : ℤ)) i)) = Lt G (zq Q ^ (n : ℤ)) from
    funext fun v => rename_linPoly G _ v]

/-- `f(1, x)` is a form of degree `b` -/
lemma atOne_isHomogeneous {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {b : ℕ}
    (hb : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = b) : (atOne f).IsHomogeneous b := by
  rw [atOne, f.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun c hc => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_option]
  simp only [Option.elim, one_pow, one_mul, algebraMap_eq]
  rw [← hb c hc, ← zero_add (∑ a : Idx m₁ m₂ m₃, c (some a))]
  exact (isHomogeneous_C _ _).mul (IsHomogeneous.prod _ _ _ fun a _ => isHomogeneous_X_pow a _)

/-- **the recurrence** `H_t(M̃(t)ᵗ y) = (1 − ct)^b H_{qt}(y)` -/
theorem substT_Hm (QM : QuarterModel m₁ m₂ m₃) {Q : ℕ} (hQ : 0 < Q) (G : LGrid QM.T Q l) (hok : GridOK QM G)
    {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {b : ℕ} (hf : (atOne f).IsHomogeneous b) {t : ℂ} (ht : t ≠ 0) :
    substT (Mt (q := zq Q) (m := G.m) G.B G.E t) (Hm G t f) =
      (1 - cR (q := zq Q) G.B G.E G.m * t) ^ b • Hm G (zq Q * t) f := by
  have hm : 1 ≤ G.m := by have := G.hm; omega
  rw [Hm, Hm, ← AlgHom.comp_apply, comp_aeval]
  have hL : (fun v => substT (Mt (q := zq Q) (m := G.m) G.B G.E t) (Lt G t v)) =
      (1 - cR (q := zq Q) G.B G.E G.m * t) • Lt G (zq Q * t) := by
    funext v
    simp only [Lt, Pi.smul_apply]
    split_ifs with hv
    · set a : ListIdx m₁ m₂ m₃ l := ⟨v, hv⟩
      have hrec := Mt_mulVec_hvC G.e (zq_prim hQ) hQ G.B G.E G.hBE hok.hgap hok.hwrap a ht hm
      simp only [map_sum, map_mul, algHom_C, substT_X, algebraMap_eq, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun hrec k
      simp only [Matrix.mulVec, dotProduct, hvC, Pi.smul_apply, smul_eq_mul] at hk
      rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, ← hk, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [C_mul]; ring
    · simp
  rw [hL, hf.aeval_smul]

/-- a polynomial in `(z, x_l)`, at `z = 1`, does not see the other lists -/
lemma aeval_restr_atOne {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f) :
    aeval (fun v : Idx m₁ m₂ m₃ => if listOf v = l then (X v : MvPolynomial (Idx m₁ m₂ m₃) ℂ) else 0)
      (atOne f) = atOne f := by
  rw [atOne, ← AlgHom.comp_apply, comp_aeval]
  simp only [aeval_def]
  apply eval₂_congr
  intro i c hi hc
  rcases i with _ | v
  · simp
  · have hv : listOf v = l := hf c (mem_support_iff.2 hc) v (Finsupp.mem_support_iff.1 hi)
    simp [hv]

lemma uPoly_ne_zero {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) :
    (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun v => if v = a₀ then (1 : ℂ) else 0)) h
  rw [eval_uPoly, map_zero, Finset.sum_eq_single a₀] at h1
  · simp at h1
  · intro b _ hb; simp [hb]
  · intro h'; simp [ha₀] at h'

lemma atOne_ne_zero {S3 : S3Data T} (hfi : Fi1 S3 l) {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) :
    atOne (S3.f l) ≠ 0 := by
  obtain ⟨Bp, hB, hnd⟩ := hfi
  intro h0
  rw [h0] at hB
  rcases mul_eq_zero.1 hB.symm with h | h
  · exact uPoly_ne_zero ha₀ h
  · exact hnd (h ▸ dvd_zero _)

/-- **`H_{q^n} ≠ 0` for `R ≤ n < Q`** -/
theorem Hm_ne_zero {S3 : S3Data T} {Q : ℕ} (hQ : 0 < Q) (G : LGrid T Q l) (hfi : Fi1 S3 l) {n : ℕ}
    (hn1 : G.R ≤ n) (hn2 : n < Q) : Hm G (zq Q ^ (n : ℤ)) (S3.f l) ≠ 0 := by
  classical
  set t := zq Q ^ (n : ℤ)
  set g := gMat (q := zq Q) G.e G.B G.E t
  have hdet : g.det ≠ 0 := by
    intro h
    have := (det_G_eq_zero_iff G.e (zq_prim hQ) hQ G.B G.E G.hBE G.hord G.hwrap hn2).1 h
    exact absurd hn1 (not_le.2 this)
  set W := g⁻¹
  have hWg : W * g = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)
  set ψ : Fin G.m → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun j => ∑ a'', C (W a'' (G.e.symm j)) * X a''.1
  have hψ : ∀ v, aeval ψ (Lt G t v) = if listOf v = l then X v else 0 := by
    intro v
    simp only [Lt]
    split_ifs with hv
    · set a : ListIdx m₁ m₂ m₃ l := ⟨v, hv⟩
      simp only [map_sum, map_mul, algHom_C, aeval_X, algebraMap_eq, ψ, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hδ : ∀ a'' : ListIdx m₁ m₂ m₃ l,
          ∑ j : Fin G.m, C (HvalC (q := zq Q) G.B G.E a ((j : ℕ) : ℤ) t) * (C (W a'' (G.e.symm j)) * X a''.1) =
            C ((W * g) a'' a) * X a''.1 := by
        intro a''
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        rw [← Fintype.sum_equiv G.e.symm (fun j => C (HvalC (q := zq Q) G.B G.E a ((j : ℕ) : ℤ) t) *
          (C (W a'' (G.e.symm j)) * X a''.1)) (fun a' => C (W a'' a' * g a' a) * X a''.1) (fun j => by
            simp only [g, gMat_eq_HvalC, Equiv.apply_symm_apply, C_mul]; ring)]
      simp only [hδ, hWg, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp [a]
      · intro b _ hb; simp [hb]
      · simp
    · simp [hv]
  intro h0
  have h1 := congrArg (aeval ψ) h0
  rw [map_zero, Hm, ← AlgHom.comp_apply, comp_aeval] at h1
  simp only [hψ] at h1
  rw [aeval_restr_atOne (S3.hf l).1.1] at h1
  obtain ⟨a₀⟩ : Nonempty (ListIdx m₁ m₂ m₃ l) := ⟨G.e.symm ⟨0, by have := G.hm; omega⟩⟩
  exact atOne_ne_zero hfi a₀.2 h1

end Circle.QF2
