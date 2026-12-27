import P.Claim4.EvalKernel
import P.Claim4.ColBasis2

/-!
# The evaluation step, two-sided (no equality of the kernels)

`eval_kernel_left`: as `eval_kernel` (EvalKernel.lean) without the hypothesis that the left and right kernels of `L`
agree (`L = U C Vᵀ`, ColBasis2.lean): if the order-`q` minors of `L` are `(T − ξ)^e c` with `c(ξ)` the minors of a
rank-`q` matrix `L₁`, every polynomial `Y` with `Yᵀ L = 0` has `Y(ξ)ᵀ L₁ = 0`. `eval_kernel_right`: the same for
`L Y = 0` (apply the left version to the transposes).
-/

open Polynomial Matrix Module

noncomputable section

namespace Claim4

variable {F : Type*} [Field F]

local notation "Rt" => FractionRing F[X]

local notation "φ" => algebraMap F[X] (FractionRing F[X])

theorem eval_kernel_left {n q : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (hrank : L.rank = q)
    (P : (Fin q → Fin n) → (Fin q → Fin n) → F[X]) (hP : ∀ I J, φ (P I J) = (L.submatrix I J).det)
    (ξ : F) (e : ℕ) (c : (Fin q → Fin n) → (Fin q → Fin n) → F[X])
    (hc : ∀ I J, P I J = (X - C ξ) ^ e * c I J) (L₁ : Matrix (Fin n) (Fin n) F) (hL₁ : L₁.rank = q)
    (hc₁ : ∀ I J, (c I J).eval ξ = (L₁.submatrix I J).det)
    (Y : Fin n → F[X]) (hY : (fun v => φ (Y v)) ᵥ* L = 0) :
    (fun v => (Y v).eval ξ) ᵥ* L₁ = 0 := by
  classical
  have hinj := IsFractionRing.injective F[X] Rt
  obtain ⟨U, V, Cm, hindU, hindV, hC, hLC, hcopU, hcopV, hkerU, -⟩ := exists_colRowBasis L q hrank
  set p : (Fin q → Fin n) → F[X] := fun I => (U.submatrix I id).det
  set p' : (Fin q → Fin n) → F[X] := fun I => (V.submatrix I id).det
  have hpφ : ∀ I, ((U.map φ).submatrix I id).det = φ (p I) := fun I => by
    simp only [p, RingHom.map_det]; rfl
  have hpφ' : ∀ I, ((V.map φ).submatrix I id).det = φ (p' I) := fun I => by
    simp only [p', RingHom.map_det]; rfl
  -- `det C` is a polynomial `m`
  have hPm : ∀ I J, φ (P I J) = φ (p I) * Cm.det * φ (p' J) := fun I J => by
    rw [hP, hLC, minor_eq₂, hpφ, hpφ']
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, (p I₀).eval ξ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have := hcopU (X - C ξ) fun I => dvd_iff_isRoot.2 (hall I)
    exact (Polynomial.not_isUnit_X_sub_C ξ) this
  have hpI₀ : p I₀ ≠ 0 := fun h => hI₀ (by rw [h, eval_zero])
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀, (p' J₀).eval ξ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have := hcopV (X - C ξ) fun I => dvd_iff_isRoot.2 (hall I)
    exact (Polynomial.not_isUnit_X_sub_C ξ) this
  -- `m := P I₀ I₀ / p I₀²`
  obtain ⟨m, hm⟩ : ∃ m : F[X], φ m = Cm.det := by
    obtain ⟨a, ha⟩ := exists_sum_eq_one p hcopU
    obtain ⟨a', ha'⟩ := exists_sum_eq_one p' hcopV
    refine ⟨∑ I, ∑ J, a I * a' J * P I J, ?_⟩
    have h0 : ∑ I, ∑ J, a I * a' J * (p I * p' J) = 1 := by
      calc ∑ I, ∑ J, a I * a' J * (p I * p' J) = (∑ I, a I * p I) * (∑ J, a' J * p' J) := by
            rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
        _ = 1 := by rw [ha, ha', one_mul]
    have h1' : ∑ I, ∑ J, φ (a I) * φ (a' J) * (φ (p I) * φ (p' J)) = 1 := by
      have := congrArg φ h0; simpa only [map_sum, map_mul, map_one] using this
    simp only [map_sum, map_mul, hPm]
    calc ∑ I, ∑ J, φ (a I) * φ (a' J) * (φ (p I) * Cm.det * φ (p' J))
        = Cm.det * ∑ I, ∑ J, φ (a I) * φ (a' J) * (φ (p I) * φ (p' J)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
      _ = Cm.det := by rw [h1', mul_one]
  have hPpoly : ∀ I J, P I J = p I * m * p' J := fun I J => hinj (by rw [hPm, map_mul, map_mul, hm])
  have hm0 : m ≠ 0 := fun h => hC (by rw [← hm, h, map_zero])
  -- a nonzero minor of `L₁`
  obtain ⟨J₁, hJ₁ind, hJ₁sp⟩ := exists_indep_cols L₁ hL₁
  obtain ⟨I₁, -, hI₁⟩ := PolyBasis.exists_det_submatrix_ne_zero (L₁.submatrix id J₁) hJ₁ind
  have hcI₁ : (c I₁ J₁).eval ξ ≠ 0 := by rw [hc₁]; exact hI₁
  -- the order of `m` at `ξ` is `e`
  obtain ⟨k, m', hmk, hm'⟩ : ∃ (k : ℕ) (m' : F[X]), m = (X - C ξ) ^ k * m' ∧ m'.eval ξ ≠ 0 := by
    refine ⟨m.rootMultiplicity ξ, m /ₘ (X - C ξ) ^ m.rootMultiplicity ξ, ?_, ?_⟩
    · exact (pow_mul_divByMonic_rootMultiplicity_eq m ξ).symm
    · exact eval_divByMonic_pow_rootMultiplicity_ne_zero ξ hm0
  have hXne : ∀ j : ℕ, (X - C ξ : F[X]) ^ j ≠ 0 := fun j => pow_ne_zero _ (X_sub_C_ne_zero ξ)
  have hke : k = e := by
    rcases lt_trichotomy k e with hlt | heq | hgt
    · exfalso
      have h1 := hc I₀ J₀
      rw [hPpoly, hmk, show e = k + (e - k) by omega, pow_add] at h1
      have h2 : p I₀ * m' * p' J₀ = (X - C ξ) ^ (e - k) * c I₀ J₀ := by
        apply mul_left_cancel₀ (hXne k); linear_combination h1
      have h3 := congrArg (eval ξ) h2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self] at h3
      rw [zero_pow (by omega), zero_mul] at h3
      exact mul_ne_zero (mul_ne_zero hI₀ hm') hJ₀ h3
    · exact heq
    · exfalso
      have h1 := hc I₁ J₁
      rw [hPpoly, hmk, show k = e + (k - e) by omega, pow_add] at h1
      have h2 : (X - C ξ) ^ (k - e) * (p I₁ * m' * p' J₁) = c I₁ J₁ := by
        apply mul_left_cancel₀ (hXne e); linear_combination h1
      have h3 := congrArg (eval ξ) h2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self] at h3
      rw [zero_pow (by omega), zero_mul] at h3
      exact hcI₁ h3.symm
  subst hke
  have hcp : ∀ I J, c I J = p I * m' * p' J := by
    intro I J
    apply mul_left_cancel₀ (hXne k)
    rw [← hc, hPpoly, hmk]; ring
  -- the column spaces of `L₁` and `U(ξ)` agree
  set Uξ := U.map (eval ξ)
  have hUξ : ∀ I, (Uξ.submatrix I id).det = (p I).eval ξ := fun I => by
    have := RingHom.map_det (evalRingHom ξ) (U.submatrix I id)
    rw [coe_evalRingHom] at this
    rw [this]; rfl
  have hUind : LinearIndependent F Uξ.col :=
    linIndep_of_minor Uξ I₀ (by rw [hUξ]; exact hI₀)
  set B := L₁.submatrix id J₁
  have hpJ₁ : (p' J₁).eval ξ ≠ 0 := by
    intro h0; apply hcI₁; rw [hcp, eval_mul, h0, mul_zero]
  obtain ⟨G, hG⟩ := col_le_of_minors Uξ B (m'.eval ξ * (p' J₁).eval ξ) (mul_ne_zero hm' hpJ₁) hUind
    (fun I => by
      show (L₁.submatrix I J₁).det = _
      rw [← hc₁, hcp, eval_mul, eval_mul, hUξ]; ring)
  -- `U(ξ)ᵀ Y(ξ) = 0`
  have hUY : Uᵀ *ᵥ Y = 0 := by
    have h1 := (hkerU _).1 hY
    rw [← Matrix.transpose_map, map_mulVec_poly] at h1
    funext i; exact hinj ((congrFun h1 i).trans (map_zero φ).symm)
  have hUYξ : ∀ j, (fun v => (Y v).eval ξ) ⬝ᵥ Uξ.col j = 0 := by
    intro j
    have := congrArg (evalRingHom ξ) (congrFun hUY j)
    simpa [Matrix.mulVec, dotProduct, map_sum, Uξ, Matrix.col_apply, mul_comm] using this
  have hBcol : ∀ j, B.col j ∈ Submodule.span F (Set.range Uξ.col) := by
    intro j
    have : B.col j = ∑ i, G i j • Uξ.col i := by
      rw [hG]; funext v; simp [Matrix.mul_apply, Finset.sum_apply, Matrix.col_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hL : (fun v => (Y v).eval ξ) ᵥ* L₁ = fun j => (fun v => (Y v).eval ξ) ⬝ᵥ L₁.col j := by
    funext j; simp [Matrix.vecMul, dotProduct, Matrix.col_apply]
  rw [hL]
  funext j
  have hmem : L₁.col j ∈ Submodule.span F (Set.range Uξ.col) := by
    have h1 : L₁.col j ∈ Submodule.span F (Set.range B.col) := by
      rw [hJ₁sp]; exact Submodule.subset_span ⟨j, rfl⟩
    exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hBcol i)) h1
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hmem
  rw [← ha, dotProduct_sum]
  simp only [dotProduct_smul, hUYξ, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- **the evaluation step for right kernel vectors** -/
theorem eval_kernel_right {n q : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (hrank : L.rank = q)
    (P : (Fin q → Fin n) → (Fin q → Fin n) → F[X]) (hP : ∀ I J, φ (P I J) = (L.submatrix I J).det)
    (ξ : F) (e : ℕ) (c : (Fin q → Fin n) → (Fin q → Fin n) → F[X])
    (hc : ∀ I J, P I J = (X - C ξ) ^ e * c I J) (L₁ : Matrix (Fin n) (Fin n) F) (hL₁ : L₁.rank = q)
    (hc₁ : ∀ I J, (c I J).eval ξ = (L₁.submatrix I J).det)
    (Y : Fin n → F[X]) (hY : L *ᵥ (fun v => φ (Y v)) = 0) :
    L₁ *ᵥ (fun v => (Y v).eval ξ) = 0 := by
  have h := eval_kernel_left Lᵀ (by rw [Matrix.rank_transpose, hrank]) (fun I J => P J I)
    (fun I J => by rw [hP, ← det_transpose]; rfl) ξ e (fun I J => c J I) (fun I J => hc J I) L₁ᵀ
    (by rw [Matrix.rank_transpose, hL₁]) (fun I J => by rw [hc₁, ← det_transpose]; rfl) Y
    (by rw [Matrix.vecMul_transpose]; exact hY)
  rwa [Matrix.vecMul_transpose] at h

end Claim4
