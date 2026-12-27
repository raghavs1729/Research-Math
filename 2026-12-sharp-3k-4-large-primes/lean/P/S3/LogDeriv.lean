import P.S3.ProjKernel

/-!
# S3/LogDeriv — logarithmic derivative of the product formula (B3.10 ⇒ trace identity of B3.17)

Source: w2-a6.tex, Lemma `lem:w2-focaleq`(c), last sentence ("Logarithmic differentiation at `x` along `Y ∈ H`
gives the last formula"), and the trace identity of Proposition `prop:w2-planes`(b).

* `logDeriv_of_product`: if `f(z,h) = f(z,x) ∏_s λ_s(h)^{m_s}` for all `h ∈ H`, then for every polynomial kernel
  field `Y`: `Σ_a ∂_a f · Y_a = f · Σ_s m_s λ_s(Y)` (at the generic point, in `K̄`). Proof: both sides of the
  product formula at `h = x + cY`, `c ∈ ℂ`, are polynomials in `c` agreeing at infinitely many points; compare
  derivatives at `c = 0`.
* `trace_of_product`: with `m_s = 1` on `Δ` and `λ_s(Y) = 0` for `s ∉ Δ`, the right side is `f · Σ_{s∈Δ} λ_s(Y)`,
  the trace identity in `IsPositiveActive` / `positivePlane_orbit`.
-/

open MvPolynomial Circle

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem toBar_add_smul (h₀ h₁ : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (c : ℂ) :
    toBar (h₀ + (algebraMap ℂ (Kzx m₁ m₂ m₃) c) • h₁) = toBar h₀ + (algebraMap ℂ 𝕂 c) • toBar h₁ := by
  funext a
  simp only [toBar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  rw [← IsScalarTower.algebraMap_apply]

theorem logDeriv_of_product (ED : EigenData T) (f : Rx) (mult : Fin ED.n → ℕ)
    (hprod : ∀ h ∈ Hgen T, algebraMap _ 𝕂 (evalAtVec f h) = polyBar f * ∏ s, ED.lam s (toBar h) ^ mult s)
    (Y : Idx m₁ m₂ m₃ → Rx) (hY : PolyKernelField T Y) :
    polyBar (∑ a, pderiv (some a) f * Y a) =
      polyBar f * ∑ s, (mult s : 𝕂) * ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) := by
  classical
  set Yk : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)
  set xk : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun v => genPt (some v)
  set P₁ : Polynomial 𝕂 := S45.lineHom T (xF 𝕂 T) (toBar Yk) f
  set P₂ : Polynomial 𝕂 := Polynomial.C (polyBar f) *
    ∏ s, (1 + Polynomial.X * Polynomial.C (ED.lam s (toBar Yk))) ^ mult s
  have hxF : xF 𝕂 T = toBar xk := rfl
  have heq : P₁ = P₂ := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := Set.range (algebraMap ℂ 𝕂))
    · rintro _ ⟨c, rfl⟩
      show P₁.eval _ = P₂.eval _
      have hmem : xk + (algebraMap ℂ (Kzx m₁ m₂ m₃) c) • Yk ∈ Hgen T :=
        (Hgen T).add_mem (S45.x_mem_Hgen' T) ((Hgen T).smul_mem _ hY)
      rw [S45.eval_lineHom, hxF, ← toBar_add_smul, S45.spec_toBar, hprod _ hmem]
      simp only [P₂, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      have hx1 : ED.lam s (xF 𝕂 T) = 1 := ED.at_x s
      rw [toBar_add_smul, map_add, map_smul, ← hxF, hx1, smul_eq_mul]
    · exact Set.infinite_range_of_injective (algebraMap ℂ 𝕂).injective
  have hd := congrArg (fun P => (Polynomial.derivative P).eval 0) heq
  rw [S45.derivative_lineHom, Polynomial.eval_finsetSum] at hd
  have hl : ∀ q : Rx, (S45.lineHom T (xF 𝕂 T) (toBar Yk) q).eval 0 = polyBar q := by
    intro q
    rw [S45.eval_lineHom, zero_smul, add_zero, S45.spec_xF]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hl] at hd
  rw [show polyBar (∑ a, pderiv (some a) f * Y a) = ∑ a, polyBar (pderiv (some a) f) * toBar Yk a by
    simp [polyBar, map_sum, map_mul, toBar, Yk]]
  rw [hd]
  simp only [P₂, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
    Polynomial.eval_prod, Polynomial.derivative_pow, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, zero_mul, add_zero, one_pow, Finset.prod_const_one, one_mul,
    Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.eval_natCast,
    Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, Polynomial.eval_C]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **the trace identity** from the product formula, multiplicity one on `Δ`, and the vanishing of the other
eigenforms on `Y` -/
theorem trace_of_product (ED : EigenData T) (f : Rx) {l : Fin 3} (hl : OnlyList l f) (mult : Fin ED.n → ℕ)
    (hprod : ∀ h ∈ Hgen T, algebraMap _ 𝕂 (evalAtVec f h) = polyBar f * ∏ s, ED.lam s (toBar h) ^ mult s)
    (Δ : Finset (Fin ED.n)) (hone : ∀ s ∈ Δ, mult s = 1)
    (Y : Idx m₁ m₂ m₃ → Rx) (hY : PolyKernelField T Y)
    (hoff : ∀ s ∉ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = 0) :
    algebraMap _ 𝕂 (algebraMap _ (Kzx m₁ m₂ m₃)
        (∑ a ∈ Finset.univ.filter (fun a => listOf a = l), pderiv (some a) f * Y a)) =
      algebraMap _ 𝕂 (algebraMap _ (Kzx m₁ m₂ m₃) f) *
        ∑ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) := by
  classical
  rw [sum_filter_eq_sum hl]
  have := logDeriv_of_product ED f mult hprod Y hY
  simp only [polyBar] at this
  rw [this]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ Δ)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [hone s hs, Nat.cast_one, one_mul]
  · intro s _ hs
    rw [hoff s hs, mul_zero]

end S3
