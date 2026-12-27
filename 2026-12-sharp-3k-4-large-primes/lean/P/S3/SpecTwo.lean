import P.S3.SpecOne
import P.Circle.S4Defs
import P.S3.InKernel
import P.Circle.S45Statements

/-!
# S3/SpecTwo — B3.18, the open half: `u_l² ∤ f_l(1, x)`, from the order-one input `OrdOne`

Source: w2-a6.tex, Proposition `prop:w2-planes`(c), last paragraph: "`ord_s f_i(z, x_i) = 1` in the coordinates
`x_i = v_i + s t_i e_i`. Expanding, `f_i(1+s, v_i+st_ie_i) = s^j t_i^j B_i^0(v_i) + s ∂_z f_i(1, v_i) + O(s²)`. If `j ≥ 2`
the coefficient of `s` would be `∂_z f_i(1, v_i)`, independent of `t_i`, contradicting Lemma `w2-mstar`."

Here the contradiction is reached without Lemma `w2-mstar`: if `u_l² ∣ f_l(1, ·)`, then `∇_x f_l(1, v) = 0` on
`E = {u = 0}`, so along the graph `τ ↦ (e^τ, x(τ))` (real `τ → 0⁺`, where `f_l` vanishes) the derivative at `τ = 0`
is `∂_z f_l(1, v)`, which must vanish; by the identity theorem and the Nullstellensatz `u_l ∣ ∂_z f_l(1, ·)`, and the
Taylor expansion in `z` gives `s² ∣ f_l(1+s, w + (st − u_l(w)) e_l)`, against the input `OrdOne`
(`ord_s = 1`, the source's consequence of Lemma `w2-polar` and Proposition `w2-planes`(b)).

* `hasDerivAt_eval_comp`: chain rule for a polynomial along a real curve.
-/

open Matrix Module Circle Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- **chain rule** for a polynomial along a real curve -/
theorem hasDerivAt_eval_comp {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) (γ : ℝ → σ → ℂ) (γ' : σ → ℂ)
    (τ₀ : ℝ) (hγ : ∀ i, HasDerivAt (fun τ => γ τ i) (γ' i) τ₀) :
    HasDerivAt (fun τ => eval (γ τ) f) (∑ i, eval (γ τ₀) (pderiv i f) * γ' i) τ₀ := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, map_C, Derivation.map_algebraMap, eval_zero, zero_mul, Finset.sum_const_zero]
    simpa using hasDerivAt_const τ₀ c
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    have h2 := (hp.mul (hγ j))
    convert h2 using 1
    have e1 : ∀ i, pderiv i (p * X j) = p * pderiv i (X j) + X j * pderiv i p := fun i => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have s1 : ∑ i, eval (γ τ₀) p * eval (γ τ₀) (pderiv i (X j)) * γ' i = eval (γ τ₀) p * γ' j := by
      rw [Finset.sum_eq_single j]
      · simp [pderiv_X]
      · intro i _ hij; simp [pderiv_X, Pi.single_apply, Ne.symm hij]
      · simp
    have s2 : ∑ i, γ τ₀ j * eval (γ τ₀) (pderiv i p) * γ' i =
        (∑ i, eval (γ τ₀) (pderiv i p) * γ' i) * γ τ₀ j := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, s1, s2]
    ring

/-! ## derivatives at `z = 1` -/

theorem eval_atOne (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (v : Idx m₁ m₂ m₃ → ℂ) :
    eval (fun o => Option.elim o 1 v) g = eval v (atOne g) := by
  have : (eval (fun o => Option.elim o 1 v) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* ℂ) =
      (eval v).comp (aeval (fun o => Option.elim o 1 X) :
        MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro o; rcases o with _ | a <;> simp
  exact congrArg (fun φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* ℂ => φ g) this

theorem atOne_pderiv (a : Idx m₁ m₂ m₃) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    atOne (pderiv (some a) f) = pderiv a (atOne f) := by
  classical
  show aeval (fun o => Option.elim o 1 X) (pderiv (some a) f) = pderiv a (aeval (fun o => Option.elim o 1 X) f)
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rcases o with _ | b
    · simp [pderiv_X]
    · simp only [aeval_X, Option.elim, pderiv_X]
      by_cases h : a = b
      · subst h; simp
      · simp [Pi.single_apply, h, Ne.symm h]

/-- if `u² ∣ f(1, ·)`, every `∂_a f(1, ·)` is divisible by `u` -/
theorem uPoly_dvd_pderiv {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (h : uPoly l ^ 2 ∣ atOne f)
    (a : Idx m₁ m₂ m₃) : uPoly l ∣ atOne (pderiv (some a) f) := by
  obtain ⟨C, hC⟩ := h
  rw [atOne_pderiv, hC, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by simp [pow_one]) _) _)

theorem eval_uPoly (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ) :
    eval x (uPoly l) = ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), x a := by
  simp [uPoly]

theorem uPoly_eq_uPol (l : Fin 3) : (uPoly l : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = uPol l := rfl

/-! ## the graph at first order -/

/-- **along the graph at `τ = 0`**: if `∇_x f(1, v) = 0` at `v ∈ E` near `v₀`, then `∂_z f(1, v) = 0` -/
theorem dz_zero_on_graph (T : Trio m₁ m₂ m₃) {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}
    (hf : IsProjEq (G.graphPoints T) l f) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hvr : ‖v - G.v₀‖ < G.ρ)
    (hgrad : ∀ a, eval (fun o => Option.elim o 1 v) (pderiv (some a) f) = 0) :
    eval (fun o => Option.elim o 1 v) (pderiv none f) = 0 := by
  classical
  obtain ⟨hv₀, hε, hρ, hhol, -, -, -⟩ := hG
  -- the curve
  set γ : ℝ → ZX m₁ m₂ m₃ → ℂ := fun τ o =>
    Option.elim o (Complex.exp τ) (fun a => Complex.exp ((τ : ℂ) * (T.startOf a : ℂ)) * G.y τ v a) with hγdef
  have hd : DifferentiableAt ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) (0, v) :=
    hhol.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hε, by rw [Metric.mem_ball, dist_eq_norm]; exact hvr⟩)
  have hpt : DifferentiableAt ℂ (fun t : ℂ => G.p t v) 0 :=
    hd.comp (f := fun t : ℂ => (t, v)) (x := 0) (by fun_prop)
  have hpl : ∀ l', HasDerivAt (fun τ : ℝ => G.p τ v l') (deriv (fun t : ℂ => G.p t v l') 0) 0 := by
    intro l'
    have h1 : DifferentiableAt ℂ (fun t : ℂ => G.p t v l') 0 :=
      (differentiableAt_apply l' _).comp (x := (0 : ℂ)) hpt
    have := h1.hasDerivAt.comp_ofReal (z := 0)
    simpa using this
  have hcomp : ∀ o, HasDerivAt (fun τ => γ τ o) (deriv (fun τ => γ τ o) 0) 0 := by
    intro o
    refine DifferentiableAt.hasDerivAt ?_
    rcases o with _ | a
    · exact ((Complex.hasDerivAt_exp _).comp_ofReal (z := 0)).differentiableAt
    · have hy : DifferentiableAt ℝ (fun τ : ℝ => G.y τ v a) 0 := by
        have : (fun τ : ℝ => G.y τ v a) = fun τ : ℝ => v a + (τ : ℂ) * ∑ l', G.p τ v l' * eVec l' a := by
          funext τ; simp [FocalChart.y, Finset.sum_apply]
        rw [this]
        refine (differentiableAt_const _).add ?_
        refine (Complex.ofRealCLM.differentiableAt).mul ?_
        exact DifferentiableAt.fun_sum fun l' _ => (hpl l').differentiableAt.mul (differentiableAt_const _)
      have he : DifferentiableAt ℝ (fun τ : ℝ => Complex.exp ((τ : ℂ) * (T.startOf a : ℂ))) 0 := by
        have := ((Complex.hasDerivAt_exp _).comp_ofReal (z := (0 : ℝ) * T.startOf a))
        have h2 : DifferentiableAt ℝ (fun τ : ℝ => τ * T.startOf a) 0 := by fun_prop
        exact (Complex.differentiable_exp.differentiableAt.comp _
          (Complex.ofRealCLM.differentiableAt.comp _ h2)).congr_of_eventuallyEq (by
            filter_upwards with τ; simp)
      exact he.mul hy
  have hγ0 : γ 0 = fun o => Option.elim o 1 v := by
    funext o; rcases o with _ | a
    · simp [γ]
    · simp [γ, FocalChart.y]
  have hder := hasDerivAt_eval_comp f γ _ 0 hcomp
  rw [hγ0, Fintype.sum_option] at hder
  simp only [hgrad, zero_mul, Finset.sum_const_zero, add_zero] at hder
  -- `deriv` of the exponential at `0`
  have hdn : deriv (fun τ => γ τ none) 0 = 1 := by
    have := ((Complex.hasDerivAt_exp _).comp_ofReal (z := (0 : ℝ)))
    simp only [Complex.ofReal_zero, Complex.exp_zero] at this
    exact this.deriv
  rw [hdn, mul_one] at hder
  -- `f` vanishes at graph points `τ ∈ (0, ε)`
  have hev : (fun τ => eval (γ τ) f) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε] with τ hτ
    have := ((hf.2 f hf.1).2 dvd_rfl) (Complex.exp τ, fun a => Complex.exp ((τ : ℂ) * (T.startOf a : ℂ)) * G.y τ v a)
      ⟨τ, v, by rw [Complex.norm_real, Real.norm_of_nonneg hτ.1.le]; exact hτ.1,
        by rw [Complex.norm_real, Real.norm_of_nonneg hτ.1.le]; exact hτ.2, hv, hvr, rfl⟩
    rw [evalZX] at this
    convert this using 2
  have h0 : eval (γ 0) f = 0 := by
    have hlim := hder.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have hw : HasDerivWithinAt (fun τ => eval (γ τ) f) 0 (Set.Ioi 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi 0) (0 : ℂ)).congr_of_eventuallyEq hev h0
  exact (uniqueDiffWithinAt_Ioi 0).eq_deriv _ hder.hasDerivWithinAt hw

/-! ## from vanishing near `v₀` on `E` to divisibility by `u_l` (steps 2–4 of `SpecOne`, for any `g`) -/

theorem uPol_dvd_of_vanish (T : Trio m₁ m₂ m₃) {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3} (hg : OnlyList l g)
    {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l)
    (h1 : ∀ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ →
      eval (fun o => Option.elim o 1 v) g = 0) :
    uPol l ∣ aeval (fun o => Option.elim o 1 X) g := by
  classical
  obtain ⟨hv₀, hε, hρ, -, -, -, -⟩ := hG
  set F : (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun x => eval (fun o => Option.elim o 1 x) g with hF
  set E := (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
  have h2 : ∀ v ∈ E, F v = 0 := by
    have hd : DifferentiableOn ℂ (fun w : E => F w) Set.univ := by
      have : (fun w : E => F w) = (fun q => eval q g) ∘ fun w : E => (fun o => Option.elim o 1 (w : Idx m₁ m₂ m₃ → ℂ)) :=
        rfl
      rw [this]
      refine ((contDiff_eval 1 g).differentiable one_ne_zero).comp_differentiableOn ?_
      refine (differentiable_pi.2 fun o => ?_).differentiableOn
      rcases o with _ | a
      · exact differentiable_const _
      · exact (differentiable_apply a).comp E.subtypeL.differentiable
    have hnear : (fun w : E => F w) =ᶠ[𝓝 (⟨G.v₀, hv₀⟩ : E)] 0 := by
      have ho : IsOpen {w : E | ‖(w : Idx m₁ m₂ m₃ → ℂ) - G.v₀‖ < G.ρ} :=
        isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const
      filter_upwards [ho.mem_nhds (by simp [hρ])] with w hw
      exact h1 w w.2 hw
    intro v hv
    exact eqOn_zero' isOpen_univ isPreconnected_univ hd (Set.mem_univ _) hnear ⟨v, hv⟩ (Set.mem_univ _)
  obtain ⟨g', rfl⟩ := exists_rename_of_onlyList l hg
  have h3 : ∀ x : Idx m₁ m₂ m₃ → ℂ, eval x (uPol l) = 0 → F x = 0 := by
    intro x hx
    set x' : Idx m₁ m₂ m₃ → ℂ := fun a => if listOf a = l then x a else 0
    have hx' : x' ∈ E := by
      simp only [E, zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
      intro l'
      show ∑ a ∈ Finset.univ.filter (fun a => listOf a = l'), x' a = 0
      by_cases hl : l' = l
      · subst hl; rw [eval_uL] at hx; rw [← hx]
        exact Finset.sum_congr rfl fun a ha => if_pos (Finset.mem_filter.1 ha).2
      · exact Finset.sum_eq_zero fun a ha => if_neg (by rw [(Finset.mem_filter.1 ha).2]; exact hl)
    have := h2 x' hx'
    simp only [hF, eval_rename] at this ⊢
    rw [← this]
    congr 2
    refine _root_.funext fun p => ?_
    obtain ⟨o, ho⟩ := p
    rcases o with _ | a
    · rfl
    · exact (if_pos ho).symm
  have hmem : aeval (fun o => Option.elim o 1 X) (rename Subtype.val g') ∈
      vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {uPol (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l})) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hux : eval x (uPol l) = 0 := (mem_zeroLocus_iff.1 hx) _ (Ideal.mem_span_singleton_self _)
    show eval x _ = 0
    rw [eval_aeval']
    have := h3 x hux
    simp only [hF] at this
    rw [← this]
    congr 2
    refine _root_.funext fun o => ?_
    rcases o with _ | a <;> simp
  rw [vanishingIdeal_zeroLocus_eq_radical,
    ((Ideal.span_singleton_prime (prime_uL ha₀).ne_zero).2 (prime_uL ha₀)).radical,
    Ideal.mem_span_singleton] at hmem
  exact hmem

theorem onlyList_pderiv_none {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f) :
    OnlyList l (pderiv none f) := by
  obtain ⟨f', rfl⟩ := exists_rename_of_onlyList l hf
  have : (none : ZX m₁ m₂ m₃) = Subtype.val (⟨none, trivial⟩ : sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := rfl
  rw [this, pderiv_rename Subtype.val_injective]
  exact onlyList_rename l _

/-! ## the order at `s = 0` -/

/-- the variables `s` (`none`), `w` (`some (inl a)`), `t` (`some (inr l)`) -/
abbrev SW (m₁ m₂ m₃ : ℕ) := Option (Idx m₁ m₂ m₃ ⊕ Fin 3)

/-- `z = 1 + s`, `x = w + (s t_l − u_l(w)) e_l`: the coordinates `x_l = v_l + s t_l e_l` with `v_l = w − u_l(w) e_l ∈ E_l` -/
def ordSub (l : Fin 3) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (SW m₁ m₂ m₃) ℂ :=
  aeval fun o => Option.elim o (1 + X none) fun a =>
    X (some (Sum.inl a)) + (X none * X (some (Sum.inr l)) -
      ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), X (some (Sum.inl b))) *
        MvPolynomial.C (eVec l a)

/-- **input (B3.18, the source's `ord_s f_l(z, x_l) = 1`)**: `s² ∤ f_l(1 + s, v_l + s t_l e_l)` -/
def OrdOne (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ¬ (X none : MvPolynomial (SW m₁ m₂ m₃) ℂ) ^ 2 ∣ ordSub l f

/-- chain rule for an algebra map into a polynomial ring -/
theorem derivative_algHom {σ R : Type*} [Fintype σ] [CommRing R] [Algebra ℂ R]
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial R) (p : MvPolynomial σ ℂ) :
    Polynomial.derivative (φ p) = ∑ i, φ (pderiv i p) * Polynomial.derivative (φ (X i)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul, hp]
    have e1 : ∀ i, pderiv i (p * X j) = p * pderiv i (X j) + X j * pderiv i p := fun i => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have s1 : ∑ i, φ p * φ (pderiv i (X j)) * Polynomial.derivative (φ (X i)) =
        φ p * Polynomial.derivative (φ (X j)) := by
      rw [Finset.sum_eq_single j]
      · simp [pderiv_X]
      · intro i _ hij; simp [pderiv_X, Pi.single_apply, Ne.symm hij]
      · simp
    simp only [e1, map_add, map_mul, add_mul, Finset.sum_add_distrib, s1, Finset.sum_mul]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_eVec {l : Fin 3} {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), eVec l a = 1 := by
  obtain ⟨s0, s1, s2⟩ := IK.sum_filter_list (M := ℂ) (fun a : Idx m₁ m₂ m₃ => eVec l a)
  rcases a₀ with i | i | i <;> simp only [listOf] at ha₀ <;> subst ha₀
  · rw [s0]; simp only [eVec]
    rw [Finset.sum_eq_single ⟨0, Fin.pos i⟩] <;> simp [Fin.ext_iff]
  · rw [s1]; simp only [eVec]
    rw [Finset.sum_eq_single ⟨0, Fin.pos i⟩] <;> simp [Fin.ext_iff]
  · rw [s2]; simp only [eVec]
    rw [Finset.sum_eq_single ⟨0, Fin.pos i⟩] <;> simp [Fin.ext_iff]

/-- **B3.18, open half: `u_l² ∤ f_l(1, x)`, from `OrdOne`** (the projected equation of a focal chart, any list
with at least one arc) -/
theorem not_sq_dvd_of_ordOne (T : Trio m₁ m₂ m₃) {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}
    (hf : IsProjEq (G.graphPoints T) l f) {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) (hord : OrdOne l f) :
    ¬ uPoly l ^ 2 ∣ atOne f := by
  classical
  intro h
  have hgU := uPoly_dvd_pderiv h
  have hz : uPol l ∣ aeval (fun o => Option.elim o 1 X) (pderiv none f) := by
    refine uPol_dvd_of_vanish T hG (onlyList_pderiv_none hf.1) ha₀ fun v hv hvr =>
      dz_zero_on_graph T hG hf hv hvr fun a => ?_
    rw [eval_atOne]
    obtain ⟨C, hC⟩ := hgU a
    have hu : eval v (uPoly l) = 0 := by
      rw [eval_uPoly]
      have := (Submodule.mem_iInf _).1 hv l
      exact this
    rw [hC, eval_mul, hu, zero_mul]
  -- the order at `s = 0`
  apply hord
  set R := MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ
  set uw : R := ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), X (Sum.inl b)
  set wv : Idx m₁ m₂ m₃ → R := fun a => X (Sum.inl a) - uw * MvPolynomial.C (eVec l a)
  set Φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] Polynomial R :=
    (optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3)).toAlgHom.comp (ordSub l)
  have hev0 : ∀ g, (Φ g).eval 0 = aeval wv (atOne g) := by
    intro g
    have : (Polynomial.evalRingHom (0 : R)).comp (Φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* Polynomial R) =
        (aeval wv : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] R).toRingHom.comp
          (aeval (fun o => Option.elim o 1 X) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] _).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_C]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        simp [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      · intro o
        rcases o with _ | a
        · simp [Φ, ordSub, optionEquivLeft_X_none]
        · simp [Φ, ordSub, optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C, wv, uw,
            map_sum, Polynomial.eval_finsetSum, sub_eq_add_neg]
    exact congrArg (fun φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* R => φ g) this
  have hwu : aeval wv (uPoly l) = 0 := by
    simp only [uPoly, map_sum, aeval_X, wv, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← map_sum, sum_eVec ha₀, map_one, mul_one, sub_self]
  have hkill : ∀ g, uPoly l ∣ atOne g → aeval wv (atOne g) = 0 := by
    rintro g ⟨C, hC⟩
    rw [hC, map_mul, hwu, zero_mul]
  have hX : (Polynomial.X : Polynomial R) ^ 2 ∣ Φ f := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · rw [Polynomial.coeff_zero_eq_eval_zero, hev0]
      obtain ⟨C, hC⟩ := h
      rw [hC, map_mul, map_pow, hwu]; ring
    · have hc := Polynomial.coeff_derivative (Φ f) 0
      simp only [zero_add, Nat.cast_zero, one_mul, mul_one] at hc
      rw [← hc, Polynomial.coeff_zero_eq_eval_zero, derivative_algHom, Polynomial.eval_finsetSum]
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [Polynomial.eval_mul, hev0]
      rcases o with _ | a
      · rw [hkill _ hz, zero_mul]
      · rw [hkill _ (hgU a), zero_mul]
  obtain ⟨r, hr⟩ := hX
  refine ⟨(optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3)).symm r, ?_⟩
  have h1 : ordSub l f = (optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3)).symm (Φ f) := by
    simp [Φ]
  rw [h1, hr, map_mul, map_pow]
  congr 2
  rw [← optionEquivLeft_X_none (R := ℂ) (S₁ := Idx m₁ m₂ m₃ ⊕ Fin 3), AlgEquiv.symm_apply_apply]

theorem exists_arc_of_MM (MM : MatchedMinimum m₁ m₂ m₃) (l : Fin 3) : ∃ a : Idx m₁ m₂ m₃, listOf a = l := by
  obtain ⟨h1, h2, h3⟩ := MM.counts
  fin_cases l
  · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩

/-- **the field `specialization`** of the assembler's `CircleOpenHyps`, from `OrdOne` -/
theorem specialization_of_ordOne (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3)
    (hord : OrdOne l (S3.f l)) : ¬ uPoly l ^ 2 ∣ atOne (S3.f l) := by
  obtain ⟨a₀, ha₀⟩ := exists_arc_of_MM MM l
  exact not_sq_dvd_of_ordOne MM.T S3.hG (S3.hf l).1 ha₀ hord

/-- **B3.18, `specialization_five`, conclusion word for word**, from `OrdOne` for the list `l` -/
theorem specialization_five_of_ordOne (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G)
    (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : ∀ l, IsProjEq (G.graphPoints MM.T) l (f l))
    (l : Fin 3) (hord : OrdOne l (f l)) :
    let u : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
      ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), MvPolynomial.X a
    ∃ B : MvPolynomial (Idx m₁ m₂ m₃) ℂ,
      MvPolynomial.aeval (fun o => Option.elim o 1 MvPolynomial.X) (f l) = u * B ∧ ¬ (u ∣ B) := by
  obtain ⟨a₀, ha₀⟩ := exists_arc_of_MM MM l
  obtain ⟨B, hB⟩ := uPol_dvd_spec MM.T hG (hf l) ha₀
  refine ⟨B, hB, fun ⟨C, hC⟩ => not_sq_dvd_of_ordOne MM.T hG (hf l) ha₀ hord ⟨C, ?_⟩⟩
  show atOne (f l) = uPoly l ^ 2 * C
  rw [atOne, hB, uPol, hC, uPoly]; ring

end S3
