import P.Grid.FirstOrderLine
import P.Grid.MvLine
import P.Circle.Line
import P.Linalg.TensorFacts

/-!
# Grid/LineDot — the line coordinates at first order (gradientoverlap.md l.142–184)

For a separated response `Rsp`, `LineAt Rsp T v p` is the line property of `IsLineResponse` at one
point. If it holds along the curve `(V + tV̇, P + tṖ)` off finitely many `t`, the local test has
maximal rank at `(V, P)`, and `(y, ẏ)` is a first-order kernel vector with `πy ∥ r₀`, then
`πẏ × r₀ + πy × ṙ₀ = 0`, where `r₀ = r(V,P)` and `ṙ₀_l = u_l(Ṗ) + Σ_a ∂_a F_l(V) V̇_a`.
-/

open Polynomial Matrix

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- the local test matrix -/
def Btest (T : Trio m₁ m₂ m₃) (v p : Idx m₁ m₂ m₃ → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  contract (T.Sexp (F := ℂ)) v + contract Jform p

/-- line coordinates `r_l(v, p) = u_l(p) + F_l(v)` -/
def rco (Rsp : SeparatedResponse m₁ m₂ m₃) (v p : Idx m₁ m₂ m₃ → ℂ) : Fin 3 → ℂ :=
  fun l => listSum l p + Rsp.F l v

/-- their derivative along `(V̇, Ṗ)` -/
def rdot (Rsp : SeparatedResponse m₁ m₂ m₃) (v vd pd : Idx m₁ m₂ m₃ → ℂ) : Fin 3 → ℂ :=
  fun l => listSum l pd + ∑ a, Rsp.grad l v a * vd a

/-- the line property at one point -/
def LineAt (Rsp : SeparatedResponse m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (v p : Idx m₁ m₂ m₃ → ℂ) :
    Prop :=
  (∀ l, MvPolynomial.eval v (Rsp.den l) ≠ 0) ∧
    Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Matrix.mulVecLin (Btest T v p))) = Submodule.span ℂ {rco Rsp v p}

theorem contract_add_smul (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x y : Idx m₁ m₂ m₃ → ℂ) (t : ℂ) : contract τ (x + t • y) = contract τ x + t • contract τ y := by
  ext v w
  simp only [contract, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun u _ => by ring

theorem Btest_add_smul (T : Trio m₁ m₂ m₃) (V Vd P Pd : Idx m₁ m₂ m₃ → ℂ) (t : ℂ) :
    Btest T (V + t • Vd) (P + t • Pd) = Btest T V P + t • Btest T Vd Pd := by
  simp only [Btest, contract_add_smul, smul_add]; abel

/-- the list-sum matrix -/
def Pmat : Matrix (Fin 3) (Idx m₁ m₂ m₃) ℂ := Matrix.of fun l a => if listOf a = l then 1 else 0

theorem Pmat_mulVec (z : Idx m₁ m₂ m₃ → ℂ) : Pmat *ᵥ z = uvec z := by
  funext l
  rw [uvec_apply, Finset.sum_filter]
  simp [Pmat, mulVec, dotProduct]

theorem cross_of_LineAt {Rsp : SeparatedResponse m₁ m₂ m₃} {T : Trio m₁ m₂ m₃}
    {v p : Idx m₁ m₂ m₃ → ℂ} (h : LineAt Rsp T v p) (z : Idx m₁ m₂ m₃ → ℂ)
    (hz : Btest T v p *ᵥ z = 0) : uvec z ⨯₃ rco Rsp v p = 0 := by
  have hmem : uvec z ∈ Submodule.span ℂ {rco Rsp v p} := by
    rw [← h.2]
    exact ⟨z, hz, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  rw [← hc, LinearMap.map_smul₂, cross_self, smul_zero]

/-- **first-order line relation** -/
theorem line_dot (Rsp : SeparatedResponse m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (V Vd P Pd : Idx m₁ m₂ m₃ → ℂ)
    (hVd : Vd ∈ zeroSum) (hV : V ∈ zeroSum)
    (hmax : ∀ v' ∈ zeroSum, ∀ p', (Btest T v' p').rank ≤ (Btest T V P).rank)
    (bad : Finset ℂ) (hline : ∀ t ∉ bad, LineAt Rsp T (V + t • Vd) (P + t • Pd))
    (hden : ∀ l, MvPolynomial.eval V (Rsp.den l) ≠ 0)
    (y yd : Idx m₁ m₂ m₃ → ℂ) (hy : Btest T V P *ᵥ y = 0)
    (hyd : Btest T V P *ᵥ yd + Btest T Vd Pd *ᵥ y = 0)
    (hyr : uvec y ⨯₃ rco Rsp V P = 0) :
    uvec yd ⨯₃ rco Rsp V P + uvec y ⨯₃ rdot Rsp V Vd Pd = 0 := by
  classical
  set e : Fin 3 → ℂ[X] := fun l => lineAeval V Vd (Rsp.den l)
  set nn : Fin 3 → ℂ[X] := fun l => lineAeval V Vd (Rsp.num l)
  set E : ℂ[X] := ∏ l, e l
  set N : Fin 3 → ℂ[X] := fun l =>
    E * (C (listSum l P) + X * C (listSum l Pd)) + nn l * ∏ l' ∈ Finset.univ.erase l, e l'
  have he : ∀ l t, (e l).eval t = MvPolynomial.eval (V + t • Vd) (Rsp.den l) := fun l t =>
    lineAeval_eval V Vd _ t
  have hn : ∀ l t, (nn l).eval t = MvPolynomial.eval (V + t • Vd) (Rsp.num l) := fun l t =>
    lineAeval_eval V Vd _ t
  have hsplit : ∀ l, E = e l * ∏ l' ∈ Finset.univ.erase l, e l' := fun l =>
    (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
  -- `N(t) = E(t) • r(t)` where the denominators do not vanish
  have hNt : ∀ t, (∀ l, (e l).eval t ≠ 0) →
      evV t N = E.eval t • rco Rsp (V + t • Vd) (P + t • Pd) := by
    intro t ht
    funext l
    have hEl := congrArg (eval t) (hsplit l)
    rw [eval_mul] at hEl
    simp only [evV, N, rco, SeparatedResponse.F, Pi.smul_apply, smul_eq_mul, map_add,
      map_smul, eval_add, eval_mul, eval_C, eval_X, ← hn, ← he]
    rw [hEl]
    field_simp [ht l]
    try ring
  have hlineN : ∀ t ∉ bad, ∀ z, (Btest T V P + t • Btest T Vd Pd) *ᵥ z = 0 →
      (Pmat *ᵥ z) ⨯₃ evV t N = 0 := by
    intro t ht z hz
    have hL := hline t ht
    rw [← Btest_add_smul] at hz
    have hnz : ∀ l, (e l).eval t ≠ 0 := fun l => by rw [he]; exact hL.1 l
    rw [hNt t hnz, Pmat_mulVec, LinearMap.map_smul, cross_of_LineAt hL z hz, smul_zero]
  have hmax' : ∀ t : ℂ, (Btest T V P + t • Btest T Vd Pd).rank ≤ (Btest T V P).rank := by
    intro t
    rw [← Btest_add_smul]
    exact hmax _ (Submodule.add_mem _ hV (Submodule.smul_mem _ t hVd)) _
  have key := first_order_line (Btest T V P) (Btest T Vd Pd) Pmat N bad hmax' hlineN y yd hy hyd
  rw [Pmat_mulVec, Pmat_mulVec] at key
  -- values at `0`
  have he0 : ∀ l, (e l).eval 0 ≠ 0 := fun l => by rw [he, zero_smul, add_zero]; exact hden l
  have hN0 : evV 0 N = E.eval 0 • rco Rsp V P := by
    rw [hNt 0 he0, zero_smul, add_zero, zero_smul, add_zero]
  have hE0 : E.eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => he0 l
  have hND : evV 0 (derV N) = E.derivative.eval 0 • rco Rsp V P +
      E.eval 0 • rdot Rsp V Vd Pd := by
    funext l
    have hEl := hsplit l
    set π₁ := ∏ l' ∈ Finset.univ.erase l, e l'
    have hdn := lineAeval_deriv V Vd (Rsp.num l)
    have hde := lineAeval_deriv V Vd (Rsp.den l)
    have hn0 := hn l 0
    have hd0 := he l 0
    simp only [zero_smul, add_zero] at hn0 hd0
    have hEd : E.derivative = (e l).derivative * π₁ + e l * π₁.derivative := by
      rw [hEl, derivative_mul]
    simp only [evV, derV, N, rco, rdot, SeparatedResponse.F, SeparatedResponse.grad,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivative_add, derivative_mul, derivative_C,
      derivative_X, eval_add, eval_mul, eval_C, eval_X, zero_mul, add_zero, one_mul, mul_zero,
      zero_add]
    rw [hEd, hEl]
    simp only [eval_add, eval_mul]
    have hsum : ∑ a, (MvPolynomial.eval V (MvPolynomial.pderiv a (Rsp.num l)) *
        MvPolynomial.eval V (Rsp.den l) - MvPolynomial.eval V (Rsp.num l) *
        MvPolynomial.eval V (MvPolynomial.pderiv a (Rsp.den l))) /
        MvPolynomial.eval V (Rsp.den l) ^ 2 * Vd a =
        ((nn l).derivative.eval 0 * (e l).eval 0 - (nn l).eval 0 * (e l).derivative.eval 0) /
          (e l).eval 0 ^ 2 := by
      rw [hdn, hde, hn0, hd0, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsum, hn0, hd0]
    have h0 := he0 l
    rw [hd0] at h0
    field_simp
    ring
  rw [hN0, hND] at key
  simp only [map_add, map_smul, hyr, smul_zero, zero_add] at key
  rw [← smul_add] at key
  exact (smul_eq_zero.1 key).resolve_left hE0

end Circle.Grid
