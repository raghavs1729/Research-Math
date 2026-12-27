import P.QB.Q37Rows

/-!
# QB/Q37Phases — phases of the roots of `P = f_l(T^Q, X(T))` (quarter/roots.md l.91–147)

With the cover relation (7) `w^{r₁} f(w^d, x) = c w^{r₂} ∏_{j<d} F(ζ^j w, x)` (`ζ = e^{2πi/d}`; the
`quarter_cover`), and `d ∣ Q`, a nonzero `t` is a root of `P(T) = f(T^Q, X(T))` iff it is a root
of one of the phases `P_j(T) = F(ζ^j T^{Q/d}, X(T))` (`cover_root_iff`). Laurent evaluation convention.
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

lemma eval_aeval' {σ τ : Type*} (pt : τ → ℂ) (g : σ → MvPolynomial τ ℂ) (p : MvPolynomial σ ℂ) :
    eval pt (aeval g p) = eval (fun i => eval pt (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- `ζ_j = e^{2πij/d}` -/
def zetaD (d : ℕ) (j : Fin d) : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / d)

/-- the value at `t` of the phase `P_j(T) = F(ζ_j T^{Q/d}, X(T))` -/
def phaseVal (T : Trio m₁ m₂ m₃) (Q d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (j : Fin d)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) : ℂ :=
  eval (fun o => Option.elim o (zetaD d j * t ^ (Q / d)) (evalArr T Q x t)) F

/-- the cover relation (7) of `quarter_cover` -/
def CoverRel (d : ℕ) (f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
    X none ^ r₁ * coverSubst d f =
      C c * X none ^ r₂ * ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F

/-- **roots of `P` by phase** -/
theorem cover_root_iff (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hdQ : d ∣ Q) {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (h7 : CoverRel d f F) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    evalAt T Q x t f = 0 ↔ ∃ j, phaseVal T Q d F j x t = 0 := by
  obtain ⟨c, r₁, r₂, hc, h⟩ := h7
  set pt : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o (t ^ (Q / d)) (evalArr T Q x t)
  have h' := congrArg (eval pt) h
  have hw : t ^ (Q / d) ≠ 0 := pow_ne_zero _ ht
  have hcov : eval pt (coverSubst d f) = evalAt T Q x t f := by
    rw [coverSubst, eval_aeval', evalAt]
    refine congrArg (fun g => eval g f) (funext fun o => ?_)
    rcases o with _ | a
    · simp only [Option.elim, pt, map_pow, eval_X]
      rw [← pow_mul, Nat.div_mul_cancel hdQ]
    · simp [pt]
  have hrot : ∀ j : Fin d, eval pt (rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F) =
      phaseVal T Q d F j x t := by
    intro j
    rw [rot, eval_aeval', phaseVal]
    refine congrArg (fun g => eval g F) (funext fun o => ?_)
    rcases o with _ | a
    · simp [pt, zetaD]
    · simp [pt]
  simp only [map_mul, map_pow, eval_X, eval_C, map_prod, hcov, hrot] at h'
  constructor
  · intro h0
    rw [h0, mul_zero] at h'
    have : ∏ j : Fin d, phaseVal T Q d F j x t = 0 := by
      rcases mul_eq_zero.1 h'.symm with h1 | h1
      · exact absurd h1 (mul_ne_zero hc (pow_ne_zero _ (by simpa [pt] using hw)))
      · exact h1
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 this
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    have : ∏ j : Fin d, phaseVal T Q d F j x t = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [this, mul_zero] at h'
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact absurd h1 (pow_ne_zero _ (by simpa [pt] using hw))
    · exact h1

end Circle.QB
