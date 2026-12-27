import Mathlib

/-!
# S45/Iso3LoopB — the open set of loops (`w2-a7.tex` l.227–236, steps (2), (3) of "The choice of `t`, `y`, `a`")

`rot θ a = (e^{2πiθ} a₀, a₁, a₂)`. For a nonzero polynomial `q` in `a ∈ ℂ³`, the set
`loopSet q = {a | ∀ θ ∈ [0, 1], q(rot θ a) ≠ 0}` of points whose circle in `a₀` avoids `{q = 0}` is open
(`loopSet_isOpen`, compactness of `[0, 1]`) and nonempty (`loopSet_nonempty`: choose `a₁, a₂` with
`q(·, a₁, a₂) ≢ 0`, then a radius avoiding the finitely many roots).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Iso3

/-- `a₀` turned by the angle `2πθ` -/
def rot (θ : ℝ) (a : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => if i = 0 then Complex.exp (2 * Real.pi * Complex.I * θ) * a 0 else a i

theorem rot_zero (a : Fin 3 → ℂ) : rot 0 a = a := by
  funext i; by_cases h : i = 0 <;> simp [rot, h]

theorem rot_one (a : Fin 3 → ℂ) : rot 1 a = a := by
  funext i; by_cases h : i = 0 <;> simp [rot, h, Complex.exp_two_pi_mul_I]

theorem rot_apply_zero (θ : ℝ) (a : Fin 3 → ℂ) :
    rot θ a 0 = Complex.exp (2 * Real.pi * Complex.I * θ) * a 0 := by simp [rot]

theorem rot_apply_ne (θ : ℝ) (a : Fin 3 → ℂ) {i : Fin 3} (h : i ≠ 0) : rot θ a i = a i := by simp [rot, h]

theorem continuous_rot {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → Fin 3 → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => rot (f x) (g x) := by
  refine continuous_pi fun i => ?_
  by_cases h : i = 0
  · simp only [rot, h, ite_true]
    fun_prop
  · simp only [rot, h, ite_false]
    fun_prop

theorem rot_prod (θ : ℝ) (a : Fin 3 → ℂ) :
    rot θ a 0 * rot θ a 1 * rot θ a 2 = Complex.exp (2 * Real.pi * Complex.I * θ) * (a 0 * a 1 * a 2) := by
  rw [rot_apply_zero, rot_apply_ne θ a (by decide : (1 : Fin 3) ≠ 0), rot_apply_ne θ a (by decide : (2 : Fin 3) ≠ 0)]
  ring

/-- the points whose circle in `a₀` avoids `{q = 0}` -/
def loopSet (q : MvPolynomial (Fin 3) ℂ) : Set (Fin 3 → ℂ) :=
  {a | ∀ θ ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval (rot θ a) q ≠ 0}

theorem loopSet_isOpen (q : MvPolynomial (Fin 3) ℂ) : IsOpen (loopSet q) := by
  rw [← isClosed_compl_iff]
  have h1 : Continuous fun x : Set.Icc (0 : ℝ) 1 × (Fin 3 → ℂ) => rot x.1 x.2 :=
    continuous_rot (continuous_subtypeVal.comp continuous_fst) continuous_snd
  have h2 : Continuous fun x : Set.Icc (0 : ℝ) 1 × (Fin 3 → ℂ) => MvPolynomial.eval (rot x.1 x.2) q :=
    (MvPolynomial.continuous_eval q).comp h1
  have hc : IsClosed {x : Set.Icc (0 : ℝ) 1 × (Fin 3 → ℂ) | MvPolynomial.eval (rot x.1 x.2) q = 0} :=
    isClosed_eq h2 continuous_const
  have hm : IsClosedMap (Prod.snd : Set.Icc (0 : ℝ) 1 × (Fin 3 → ℂ) → (Fin 3 → ℂ)) :=
    isClosedMap_snd_of_compactSpace
  have himg : (loopSet q)ᶜ =
      Prod.snd '' {x : Set.Icc (0 : ℝ) 1 × (Fin 3 → ℂ) | MvPolynomial.eval (rot x.1 x.2) q = 0} := by
    ext a
    constructor
    · intro ha
      have ha' : ¬ ∀ θ ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval (rot θ a) q ≠ 0 := ha
      push Not at ha'
      obtain ⟨θ, hθ, h0⟩ := ha'
      exact ⟨(⟨θ, hθ⟩, a), h0, rfl⟩
    · rintro ⟨⟨θ, a'⟩, h0, rfl⟩
      exact fun ha => ha θ.1 θ.2 h0
  rw [himg]
  exact hm _ hc

theorem loopSet_nonempty {q : MvPolynomial (Fin 3) ℂ} (hq : q ≠ 0) : (loopSet q).Nonempty := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℂ, MvPolynomial.eval b q ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (MvPolynomial.funext fun x => by rw [h x, map_zero])
  -- the polynomial in `a₀`
  let g : Fin 3 → Polynomial ℂ := fun i => if i = 0 then Polynomial.X else Polynomial.C (b i)
  let P : Polynomial ℂ := MvPolynomial.aeval g q
  have hP : ∀ x : ℂ, Polynomial.eval x P = MvPolynomial.eval (fun i => if i = 0 then x else b i) q := by
    intro x
    have h1 : ((Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] ℂ).comp (MvPolynomial.aeval g)) q =
        MvPolynomial.aeval (fun i => Polynomial.aeval x (g i)) q := by
      rw [MvPolynomial.comp_aeval]
    have h2 : (fun i => Polynomial.aeval x (g i)) = fun i => if i = 0 then x else b i := by
      funext i; by_cases h : i = 0 <;> simp [g, h]
    rw [h2] at h1
    rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    exact h1
  have hP0 : P ≠ 0 := by
    intro h0
    have := hP (b 0)
    rw [h0, Polynomial.eval_zero] at this
    have e : (fun i => if i = 0 then b 0 else b i) = b := by
      funext i; by_cases h : i = 0 <;> simp [h]
    rw [e] at this
    exact hb this.symm
  -- a radius avoiding the roots
  have hfin : (((P.roots.toFinset.image fun x : ℂ => ‖x‖) : Finset ℝ) : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, r ∈ Set.Ioi (0 : ℝ) ∧ r ∉ ((P.roots.toFinset.image fun x : ℂ => ‖x‖ : Finset ℝ) : Set ℝ) := by
    have hinf : (Set.Ioi (0 : ℝ) \ ((P.roots.toFinset.image fun x : ℂ => ‖x‖ : Finset ℝ) : Set ℝ)).Infinite :=
      (Set.Ioi_infinite (0 : ℝ)).sdiff hfin
    obtain ⟨r, hr⟩ := hinf.nonempty
    exact ⟨r, hr.1, hr.2⟩
  refine ⟨fun i => if i = 0 then (r : ℂ) else b i, fun θ _ => ?_⟩
  have e : rot θ (fun i => if i = 0 then (r : ℂ) else b i) =
      fun i => if i = 0 then Complex.exp (2 * Real.pi * Complex.I * θ) * r else b i := by
    funext i; by_cases h : i = 0 <;> simp [rot, h]
  rw [e, ← hP]
  intro h0
  apply hr
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨_, by rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]; exact h0, ?_⟩
  have : (2 * Real.pi * Complex.I * θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0)]

end Iso3

end S45

end Circle
