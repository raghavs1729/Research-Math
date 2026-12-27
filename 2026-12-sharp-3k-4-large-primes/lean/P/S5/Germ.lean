import P.S5.GermRank
import P.S5.LocalOnto
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# S5/Germ — B5.7(c): near `(1, v₀)` the common zeros of `f₁, f₂, f₃` off `z = 1` lie on the focal graph

graphroots.md l.82–99; w2-a89.tex "Marked graph points": `f_j(1, x_j) = u_j B_j` with `B_j(v₀) ≠ 0`,
so `{f_j = 0}` are smooth with independent differentials; their common germ contains the focal graph
and hence equals it, so off `z = 1` the contraction has the graph's rank `2k`.

Proof here (no manifolds): `Θ(t, x) = (e^t, e^{tb}(x + t Σ_l p_l(t, πx) e_l))` (`π = projE'`) has onto
derivative at `(0, v₀)`, so it covers a neighbourhood of `(1, v₀)`; `H(t, x) = (t, πx + Σ_l f_l(Θ(t,x)) c_l)`
has invertible derivative, so it is injective near `(0, v₀)`; a zero `Θ(t,x)` of the `f_l` has
`H(t,x) = (t, πx) = H(t, πx)`, so `x = πx ∈ E` and `Θ(t,x)` is a graph point.

Hypothesis beyond `IsFocalChart`: the chart function `p` is **analytic** at `(0, v₀)` (mathlib has no
Osgood/Hartogs lemma turning `DifferentiableOn ℂ` on a product of balls into a strict derivative).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `Θ(t, x) = (e^t, e^{tb}(x + t Σ_l p_l(t, πx) e_l))` -/
def thetaG (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (q : ℂ × (Idx m₁ m₂ m₃ → ℂ)) :
    ℂ × (Idx m₁ m₂ m₃ → ℂ) :=
  (Complex.exp q.1, fun a => Complex.exp (q.1 * T.startOf a) *
    (q.2 a + q.1 * ∑ l, G.p q.1 (projE' q.2) l * eVec l a))

/-- the normalizing vectors `c_l = (B_l(v₀) n_l)^{-1} 1_l` -/
def cVec (Bv : Fin 3 → ℂ) (l : Fin 3) : Idx m₁ m₂ m₃ → ℂ := fun a =>
  if listOf a = l then (Bv l * ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)).card : ℂ))⁻¹
  else 0

/-- `H(t, x) = (t, πx + Σ_l f_l(Θ(t,x)) c_l)` -/
def hG (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (Bv : Fin 3 → ℂ) (q : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ℂ × (Idx m₁ m₂ m₃ → ℂ) :=
  (q.1, projE' q.2 + ∑ l, evalZX (thetaG T G q) (f l) • cVec Bv l)

theorem thetaG_of_mem (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ) (w : Idx m₁ m₂ m₃ → ℂ)
    (hw : ∀ l, listSum l w = 0) :
    thetaG T G (t, w) = (Complex.exp t, fun a => Complex.exp (t * T.startOf a) * G.y t w a) := by
  simp only [thetaG, projE'_of_mem w hw, FocalChart.y, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]

/-- analyticity of `Θ` at `(0, v₀)` -/
theorem analyticAt_thetaG (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hv0 : ∀ l, listSum l G.v₀ = 0)
    (hGa : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀)) :
    AnalyticAt ℂ (thetaG T G) (0, G.v₀) := by
  have hin : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (q.1, piE q.2)) (0, G.v₀) :=
    analyticAt_fst.prod ((piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] _).analyticAt _ |>.comp analyticAt_snd)
  have hp : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 (projE' q.2)) (0, G.v₀) := by
    have h := AnalyticAt.comp_of_eq hGa hin (by simp [piE_apply, projE'_of_mem _ hv0])
    exact h
  have hpl : ∀ l, AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 (projE' q.2) l)
      (0, G.v₀) := fun l => (analyticAt_pi_iff.mp hp) l
  refine analyticAt_fst.cexp.prod ?_
  refine analyticAt_pi_iff.mpr fun a => ?_
  have h1 : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => Complex.exp (q.1 * T.startOf a))
      (0, G.v₀) := (analyticAt_fst.mul analyticAt_const).cexp
  have h2 : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => q.2 a) (0, G.v₀) :=
    (analyticAt_pi_iff.mp analyticAt_snd) a
  have h3 : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      q.1 * ∑ l, G.p q.1 (projE' q.2) l * eVec l a) (0, G.v₀) := by
    refine analyticAt_fst.mul ?_
    have : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
        ∑ l ∈ Finset.univ, G.p q.1 (projE' q.2) l * eVec l a) (0, G.v₀) :=
      Finset.analyticAt_fun_sum _ fun l _ => (hpl l).mul analyticAt_const
    exact this
  exact h1.mul (h2.add h3)

/-- the derivative of `Θ` in `t` at `(0, v₀)`: `w₀ = b ⊙ v₀ + Σ_l p_l(0, v₀) e_l` -/
def w0G (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℂ := fun a =>
  T.startOf a * G.v₀ a + ∑ l, G.p 0 G.v₀ l * eVec l a

theorem analyticAt_psum (G : FocalChart m₁ m₂ m₃) (hv0 : ∀ l, listSum l G.v₀ = 0)
    (hGa : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀))
    (a : Idx m₁ m₂ m₃) :
    AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      ∑ l, G.p q.1 (projE' q.2) l * eVec l a) (0, G.v₀) := by
  have hin : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (q.1, piE q.2)) (0, G.v₀) :=
    analyticAt_fst.prod ((piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] _).analyticAt _ |>.comp analyticAt_snd)
  have hp : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 (projE' q.2)) (0, G.v₀) :=
    AnalyticAt.comp_of_eq hGa hin (by simp [piE_apply, projE'_of_mem _ hv0])
  have : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      ∑ l ∈ Finset.univ, G.p q.1 (projE' q.2) l * eVec l a) (0, G.v₀) :=
    Finset.analyticAt_fun_sum _ fun l _ => ((analyticAt_pi_iff.mp hp) l).mul analyticAt_const
  exact this

/-- **directional derivative of `Θ`** at `(0, v₀)`: `DΘ(δt, δx) = (δt, δx + δt w₀)` -/
theorem hasDerivAt_thetaG (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hv0 : ∀ l, listSum l G.v₀ = 0)
    (hGa : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀))
    (δt : ℂ) (δx : Idx m₁ m₂ m₃ → ℂ) :
    HasDerivAt (fun ε : ℂ => thetaG T G ((0, G.v₀) + ε • (δt, δx)))
      (δt, fun a => δx a + δt * w0G T G a) 0 := by
  have hpt : ∀ ε : ℂ, ((0 : ℂ), G.v₀) + ε • (δt, δx) = (ε * δt, G.v₀ + ε • δx) := by
    intro ε; simp [Prod.smul_mk, smul_eq_mul]
  simp only [hpt]
  refine HasDerivAt.prodMk ?_ ?_
  · have h := ((hasDerivAt_id (0 : ℂ)).mul_const δt).cexp
    simpa using h
  · refine hasDerivAt_pi.mpr fun a => ?_
    -- the line through `(0, v₀)`
    have hline : HasDerivAt (fun ε : ℂ => ((ε * δt, G.v₀ + ε • δx) : ℂ × (Idx m₁ m₂ m₃ → ℂ)))
        (δt, δx) 0 := by
      refine HasDerivAt.prodMk ?_ ?_
      · simpa using (hasDerivAt_id (0 : ℂ)).mul_const δt
      · have h1 : HasDerivAt (fun ε : ℂ => ε • δx) ((1 : ℂ) • δx) 0 :=
          (hasDerivAt_id (0 : ℂ)).smul_const δx
        have h2 : HasDerivAt (fun ε : ℂ => G.v₀ + ε • δx) ((1 : ℂ) • δx) 0 :=
          (hasDerivAt_const_add_iff G.v₀).mpr h1
        simpa using h2
    have hQd : DifferentiableAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
        ∑ l, G.p q.1 (projE' q.2) l * eVec l a) ((0 : ℂ) * δt, G.v₀ + (0 : ℂ) • δx) := by
      simpa using (analyticAt_psum G hv0 hGa a).differentiableAt
    have hQ := hQd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline
    set Q' := (fderiv ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
        ∑ l, G.p q.1 (projE' q.2) l * eVec l a) ((0 : ℂ) * δt, G.v₀ + (0 : ℂ) • δx)) (δt, δx)
    have hE : HasDerivAt (fun ε : ℂ => Complex.exp (ε * δt * T.startOf a))
        (Complex.exp (0 * δt * T.startOf a) * (1 * δt * T.startOf a)) 0 :=
      (((hasDerivAt_id (0 : ℂ)).mul_const δt).mul_const (T.startOf a : ℂ)).cexp
    have hX : HasDerivAt (fun ε : ℂ => (G.v₀ + ε • δx) a) (δx a) 0 := by
      have := (hasDerivAt_id (0 : ℂ)).mul_const (δx a)
      have h2 := (hasDerivAt_const_add_iff (G.v₀ a)).mpr this
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h2
    have hT : HasDerivAt (fun ε : ℂ => ε * δt *
        ∑ l, G.p (ε * δt) (projE' (G.v₀ + ε • δx)) l * eVec l a)
        (1 * δt * (∑ l, G.p ((0 : ℂ) * δt) (projE' (G.v₀ + (0 : ℂ) • δx)) l * eVec l a) +
          0 * δt * Q') 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul_const δt).mul hQ
    have h := hE.mul (hX.add hT)
    convert h using 1
    simp only [w0G, zero_mul, Complex.exp_zero, one_mul, zero_smul, add_zero, mul_zero,
      projE'_of_mem _ hv0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem pderiv_uPoly' (l : Fin 3) (a : Idx m₁ m₂ m₃) :
    MvPolynomial.pderiv a (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) =
      if listOf a = l then 1 else 0 := by
  classical
  split_ifs with h
  · exact S5.pderiv_uPoly l a h
  · simp only [uPoly, map_sum, MvPolynomial.pderiv_X, Pi.single_apply]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg]
    rintro rfl
    exact h (Finset.mem_filter.mp hb).2

/-- `∂_a f_l(1, v) = B_l(v)` on list `l` (zero off it) where `u_l(v) = 0` -/
theorem pderiv_at_one (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : atOne f = uPoly l * B) (v : Idx m₁ m₂ m₃ → ℂ)
    (hv : listSum l v = 0) (a : Idx m₁ m₂ m₃) :
    evalZX (1, v) (MvPolynomial.pderiv (some a) f) =
      if listOf a = l then MvPolynomial.eval v B else 0 := by
  rw [← S5.eval_atOne, ← S5.pderiv_atOne, hB, Derivation.leibniz, pderiv_uPoly']
  have hu : MvPolynomial.eval v (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) = 0 := by
    rw [S5.eval_uPoly]; exact hv
  split_ifs <;> simp [hu]

/-- `f_l(1, v) = 0` where `u_l(v) = 0` -/
theorem eval_at_one_zero (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : atOne f = uPoly l * B) (v : Idx m₁ m₂ m₃ → ℂ)
    (hv : listSum l v = 0) : evalZX (1, v) f = 0 := by
  rw [← S5.eval_atOne, hB, map_mul, S5.eval_uPoly]
  change listSum l v * _ = 0
  rw [hv, zero_mul]

theorem thetaG_zero (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (x : Idx m₁ m₂ m₃ → ℂ) :
    thetaG T G (0, x) = (1, x) := by
  simp [thetaG]

theorem analyticAt_evalZX_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E → ℂ × (Idx m₁ m₂ m₃ → ℂ)) (e : E) (hg : AnalyticAt ℂ g e)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : AnalyticAt ℂ (fun q => evalZX (g q) f) e := by
  have h := AnalyticAt.aeval_mvPolynomial (A := ℂ)
    (f := fun q (o : ZX m₁ m₂ m₃) => Option.elim o (g q).1 (g q).2) (z := e)
    (fun o => by
      cases o with
      | none => exact analyticAt_fst.comp hg
      | some a => exact (analyticAt_pi_iff.mp (analyticAt_snd.comp hg)) a) f
  simpa [evalZX, MvPolynomial.coe_aeval_eq_eval] using h

theorem analyticAt_hG (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Bv : Fin 3 → ℂ)
    (hv0 : ∀ l, listSum l G.v₀ = 0)
    (hGa : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀)) :
    AnalyticAt ℂ (hG T G f Bv) (0, G.v₀) := by
  refine analyticAt_fst.prod ?_
  refine (((piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] _).analyticAt _).comp analyticAt_snd).add ?_
  have : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      ∑ l ∈ Finset.univ, evalZX (thetaG T G q) (f l) • cVec (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Bv l)
      (0, G.v₀) :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      (analyticAt_evalZX_comp _ _ (analyticAt_thetaG T G hv0 hGa) (f l)).smul analyticAt_const
  exact this

theorem hasDerivAt_fst' {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {g : ℂ → A × B} {g' : A × B} {x : ℂ}
    (h : HasDerivAt g g' x) : HasDerivAt (fun ε => (g ε).1) g'.1 x := by
  have := (ContinuousLinearMap.fst ℂ A B).hasFDerivAt.comp_hasDerivAt x h
  simpa [Function.comp_def] using this

theorem hasDerivAt_snd' {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {g : ℂ → A × B} {g' : A × B} {x : ℂ}
    (h : HasDerivAt g g' x) : HasDerivAt (fun ε => (g ε).2) g'.2 x := by
  have := (ContinuousLinearMap.snd ℂ A B).hasFDerivAt.comp_hasDerivAt x h
  simpa [Function.comp_def] using this

/-- the derivative of `f_l ∘ Θ` at `(0, v₀)` in direction `(δt, δx)` -/
def dF (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (δt : ℂ) (δx : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  evalZX (1, G.v₀) (MvPolynomial.pderiv none f) * δt +
    ∑ a, evalZX (1, G.v₀) (MvPolynomial.pderiv (some a) f) * (δx a + δt * w0G T G a)

theorem hasDerivAt_FTheta (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hv0 : ∀ l, listSum l G.v₀ = 0)
    (hGa : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀))
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (δt : ℂ) (δx : Idx m₁ m₂ m₃ → ℂ) :
    HasDerivAt (fun ε : ℂ => evalZX (thetaG T G ((0, G.v₀) + ε • (δt, δx))) f)
      (dF T G f δt δx) 0 := by
  have hT := hasDerivAt_thetaG T G hv0 hGa δt δx
  have h0 : thetaG T G ((0, G.v₀) + (0 : ℂ) • (δt, δx)) = (1, G.v₀) := by
    simp [thetaG_zero]
  have h := hasDerivAt_evalZX f (fun ε => (thetaG T G ((0, G.v₀) + ε • (δt, δx))).1)
    (fun ε => (thetaG T G ((0, G.v₀) + ε • (δt, δx))).2) δt (fun a => δx a + δt * w0G T G a) 0
    (hasDerivAt_fst' hT) (fun a => hasDerivAt_pi.mp (hasDerivAt_snd' hT) a)
  simp only [h0] at h
  exact h

/-- **directional derivative of `H`** at `(0, v₀)` -/
theorem hasDerivAt_hG (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Bv : Fin 3 → ℂ)
    (hv0 : ∀ l, listSum l G.v₀ = 0)
    (hGa : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀))
    (δt : ℂ) (δx : Idx m₁ m₂ m₃ → ℂ) :
    HasDerivAt (fun ε : ℂ => hG T G f Bv ((0, G.v₀) + ε • (δt, δx)))
      (δt, projE' δx + ∑ l, dF T G (f l) δt δx • cVec Bv l) 0 := by
  refine HasDerivAt.prodMk ?_ ?_
  · simpa [Prod.smul_mk] using (hasDerivAt_id (0 : ℂ)).mul_const δt
  · refine HasDerivAt.add ?_ ?_
    · have hline : HasDerivAt (fun ε : ℂ => G.v₀ + ε • δx) δx 0 := by
        have h1 : HasDerivAt (fun ε : ℂ => ε • δx) ((1 : ℂ) • δx) 0 :=
          (hasDerivAt_id (0 : ℂ)).smul_const δx
        simpa using (hasDerivAt_const_add_iff G.v₀).mpr h1
      have := (piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] _).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline
      simpa [piE_apply, Prod.smul_mk, Function.comp_def] using this
    · exact HasDerivAt.fun_sum fun l _ =>
        (hasDerivAt_FTheta T G hv0 hGa (f l) δt δx).smul_const (cVec Bv l)

theorem listSum_cVec (Bv : Fin 3 → ℂ) (hBv : ∀ l, Bv l ≠ 0)
    (hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l) (k l : Fin 3) :
    listSum k (cVec (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Bv l) = if k = l then (Bv k)⁻¹ else 0 := by
  change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = k), cVec Bv l a = _
  have hc : ∀ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = k), cVec Bv l a =
      if k = l then (Bv l * ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)).card : ℂ))⁻¹
      else 0 := by
    intro a ha
    rw [(Finset.mem_filter.mp ha).2.symm]
    rfl
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := hne k
    have hn : ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = k)).card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩).ne'
    field_simp
  · simp

theorem dF_dt_zero (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (l : Fin 3)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : atOne f = uPoly l * B) (hv0 : listSum l G.v₀ = 0) (δx : Idx m₁ m₂ m₃ → ℂ) :
    dF T G f 0 δx = MvPolynomial.eval G.v₀ B * listSum l δx := by
  simp only [dF, mul_zero, zero_mul, add_zero, zero_add, pderiv_at_one l f B hB G.v₀ hv0, ite_mul]
  change _ = _ * ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), δx a
  rw [Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- the derivative of `H` at `(0, v₀)` is injective -/
theorem hG_deriv_injective (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : ∀ l, atOne (f l) = uPoly l * B l) (hBv : ∀ l, MvPolynomial.eval G.v₀ (B l) ≠ 0)
    (hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (hv0 : ∀ l, listSum l G.v₀ = 0)
    (hGa : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀)) :
    Function.Injective
      (fderiv ℂ (hG T G f (fun l => MvPolynomial.eval G.v₀ (B l))) (0, G.v₀)) := by
  set Bv := fun l => MvPolynomial.eval G.v₀ (B l)
  have hD := (analyticAt_hG T G f Bv hv0 hGa).differentiableAt.hasFDerivAt
  refine (injective_iff_map_eq_zero (fderiv ℂ (hG T G f Bv) (0, G.v₀))).mpr ?_
  rintro ⟨δt, δx⟩ hv
  have hval := HasFDerivAt.apply_eq_of_line hD (hasDerivAt_hG T G f Bv hv0 hGa δt δx)
  change (fderiv ℂ (hG T G f Bv) (0, G.v₀)) (δt, δx) = 0 at hv
  rw [hval] at hv
  simp only [Prod.mk_eq_zero] at hv
  obtain ⟨rfl, h2⟩ := hv
  simp only [fun l => dF_dt_zero T G l (f l) (B l) (hB l) (hv0 l) δx] at h2
  have hu : ∀ k, listSum k δx = 0 := by
    intro k
    have := congrArg (listSum k) h2
    rw [map_add, listSum_projE', zero_add, map_sum, map_zero] at this
    simp only [map_smul, listSum_cVec Bv hBv hne, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rwa [mul_assoc, mul_comm (listSum k δx), ← mul_assoc, mul_inv_cancel₀ (hBv k), one_mul] at this
  simp only [hu, mul_zero, zero_smul, Finset.sum_const_zero, add_zero,
    projE'_of_mem δx hu] at h2
  simp [h2]

/-- **the germ lemma** (B5.7(c) in arc coordinates): near `(1, v₀)`, every common zero `(z, x)` of
the three projected equations with `z ≠ 1` has contraction rank `2k` -/
theorem germ_rank (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hGc : IsFocalChart T Rsp G)
    (hGa : AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀))
    (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : ∀ l, atOne (f l) = uPoly l * B l) (hBv : ∀ l, MvPolynomial.eval G.v₀ (B l) ≠ 0)
    (hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (hvan : ∀ l, ∀ pt ∈ G.graphPoints T, evalZX pt (f l) = 0) :
    ∃ δ > 0, ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), ‖z - 1‖ < δ → ‖x - G.v₀‖ < δ → z ≠ 1 →
      (∀ l, evalZX (z, x) (f l) = 0) → (omegaAt T z x).rank = twoK T := by
  obtain ⟨hv0E, hε, hρ, -, -, hrank, -⟩ := hGc
  have hv0 : ∀ l, listSum l G.v₀ = 0 := (mem_zeroSum_iff _).mp hv0E
  set Bv := fun l => MvPolynomial.eval G.v₀ (B l) with hBvdef
  -- local injectivity of `H`
  obtain ⟨e, he⟩ := exists_equiv_of_injective _ (hG_deriv_injective T G f B hB hBv hne hv0 hGa)
  have hHs : HasStrictFDerivAt (hG T G f Bv) (e : _ →L[ℂ] _) ((0 : ℂ), G.v₀) := by
    rw [he]; exact (analyticAt_hG T G f Bv hv0 hGa).hasStrictFDerivAt
  obtain ⟨U, hU, hinj⟩ := exists_injOn hHs
  -- the neighbourhood `V`
  have hπc : Continuous fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (q.1, projE' q.2) :=
    continuous_fst.prodMk ((piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] _).continuous.comp continuous_snd)
  have hπa : (((0 : ℂ), G.v₀).1, projE' ((0 : ℂ), G.v₀).2) = ((0 : ℂ), G.v₀) := by
    simp [projE'_of_mem _ hv0]
  have hV1 : (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (q.1, projE' q.2)) ⁻¹' U ∈ 𝓝 ((0 : ℂ), G.v₀) :=
    hπc.continuousAt.preimage_mem_nhds (by rw [hπa]; exact hU)
  have hV2 : {q : ℂ × (Idx m₁ m₂ m₃ → ℂ) | ‖q.1‖ < G.ε} ∈ 𝓝 ((0 : ℂ), G.v₀) :=
    (continuous_norm.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simp [hε]))
  have hV3 : {q : ℂ × (Idx m₁ m₂ m₃ → ℂ) | ‖projE' q.2 - G.v₀‖ < G.ρ} ∈ 𝓝 ((0 : ℂ), G.v₀) := by
    have hc : Continuous fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ‖projE' q.2 - G.v₀‖ :=
      continuous_norm.comp
        (((piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] _).continuous.comp continuous_snd).sub continuous_const)
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp [projE'_of_mem _ hv0, hρ]))
  set V := U ∩ ((fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (q.1, projE' q.2)) ⁻¹' U ∩
    ({q | ‖q.1‖ < G.ε} ∩ {q | ‖projE' q.2 - G.v₀‖ < G.ρ})) with hVdef
  have hV : V ∈ 𝓝 ((0 : ℂ), G.v₀) := Filter.inter_mem hU (Filter.inter_mem hV1 (Filter.inter_mem hV2 hV3))
  -- `Θ` covers a neighbourhood of `(1, v₀)`
  have hTa := analyticAt_thetaG T G hv0 hGa
  have hTD := hTa.differentiableAt.hasFDerivAt
  have hrange : (fderiv ℂ (thetaG T G) ((0 : ℂ), G.v₀)).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨δz, δx⟩
    refine ⟨(δz, δx - δz • w0G T G), ?_⟩
    change (fderiv ℂ (thetaG T G) ((0 : ℂ), G.v₀)) (δz, δx - δz • w0G T G) = (δz, δx)
    rw [HasFDerivAt.apply_eq_of_line hTD (hasDerivAt_thetaG T G hv0 hGa δz (δx - δz • w0G T G))]
    ext a <;> simp
  have hmap := hTa.hasStrictFDerivAt.map_nhds_eq_of_surj hrange
  have himg : thetaG T G '' V ∈ 𝓝 (thetaG T G ((0 : ℂ), G.v₀)) := by
    rw [← hmap]; exact Filter.image_mem_map hV
  rw [show thetaG T G ((0 : ℂ), G.v₀) = (1, G.v₀) from thetaG_zero T G G.v₀] at himg
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp himg
  refine ⟨δ, hδ, fun z x hz hx hz1 hzero => ?_⟩
  have hin : (z, x) ∈ Metric.ball ((1 : ℂ), G.v₀) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt hz hx
  obtain ⟨⟨t, x'⟩, hqV, hq⟩ := hsub hin
  obtain ⟨hqU, hqU', hqε, hqρ⟩ := hqV
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hqU' hqε hqρ
  -- the graph point over `(t, πx')` is a common zero
  have hzero' : ∀ l, evalZX (thetaG T G (t, projE' x')) (f l) = 0 := by
    intro l
    by_cases ht : t = 0
    · subst ht
      rw [thetaG_zero]
      exact eval_at_one_zero l (f l) (B l) (hB l) _ (listSum_projE' l x')
    · rw [thetaG_of_mem T G t _ (fun l => listSum_projE' l x')]
      refine hvan l _ ⟨t, projE' x', norm_pos_iff.mpr ht, hqε, projE'_mem x', hqρ, rfl⟩
  have hH1 : hG T G f Bv (t, x') = (t, projE' x') := by
    simp only [hG, hq, hzero, zero_smul, Finset.sum_const_zero, add_zero]
  have hH2 : hG T G f Bv (t, projE' x') = (t, projE' x') := by
    simp only [hG, hzero', zero_smul, Finset.sum_const_zero, add_zero,
      projE'_of_mem _ (fun l => listSum_projE' l x')]
  have hx' : (t, x') = (t, projE' x') := hinj hqU hqU' (hH1.trans hH2.symm)
  have hxE : x' = projE' x' := (Prod.mk.inj hx').2
  rw [hxE, thetaG_of_mem T G t _ (fun l => listSum_projE' l x')] at hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  have ht : t ≠ 0 := by rintro rfl; exact hz1 (by simp)
  rw [rank_omega_exp]
  exact hrank t (projE' x') (norm_pos_iff.mpr ht) hqε (projE'_mem x') hqρ

end Circle.S5c
