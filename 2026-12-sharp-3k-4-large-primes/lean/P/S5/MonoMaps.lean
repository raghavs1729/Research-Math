import P.Circle.S4Defs
import P.Circle.PositivePlane

/-!
# S5/MonoMaps — monomial formulas for `z ↦ c z` (`rot`) and `z ↦ z^Q` (`substTQ`)

Preparation for B5.4(a) (`f(T^Q, x)` irreducible, focalroots.md l.68–76).
* `rot c (monomial m a) = monomial m (a · c^{m_z})`;
* `substTQ Q (monomial m a) = monomial (stretch Q m) a`, `stretch Q m` multiplying the `z`-exponent by `Q`;
* coefficients, injectivity of `substTQ`, descent of polynomials whose `z`-exponents are multiples of `Q`,
  and the projection onto those exponents.
-/

open MvPolynomial

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem rot_monomial (c : ℂ) (m : ZX m₁ m₂ m₃ →₀ ℕ) (a : ℂ) :
    rot c (monomial m a : R) = monomial m (a * c ^ (m none)) := by
  induction m using Finsupp.induction generalizing a with
  | zero => simp [rot, ← C_apply]
  | single_add i k s _ _ ih =>
    have hrot : ∀ p q : R, rot c (p * q) = rot c p * rot c q := fun p q => by simp [rot]
    conv_lhs => rw [monomial_single_add, mul_comm, hrot, ih]
    cases i with
    | none =>
      have : rot c (X none ^ k : R) = C (c ^ k) * X none ^ k := by
        simp only [rot, map_pow, aeval_X, Option.elim]
        rw [mul_pow]
      rw [this, monomial_single_add, mul_comm (C _), ← mul_assoc, mul_comm _ (X none ^ k),
        mul_assoc, mul_comm (monomial s _) (C _), C_mul_monomial]
      congr 2
      simp [pow_add]; ring
    | some b =>
      have : rot c (X (some b) ^ k : R) = X (some b) ^ k := by simp [rot]
      rw [this, mul_comm, ← monomial_single_add]
      congr 1
      simp

/-- multiply the `z`-exponent by `Q` -/
def stretch (Q : ℕ) (m : ZX m₁ m₂ m₃ →₀ ℕ) : ZX m₁ m₂ m₃ →₀ ℕ := Finsupp.update m none (Q * m none)

theorem stretch_apply_none (Q : ℕ) (m : ZX m₁ m₂ m₃ →₀ ℕ) : stretch Q m none = Q * m none := by
  simp [stretch]

theorem stretch_apply_some (Q : ℕ) (m : ZX m₁ m₂ m₃ →₀ ℕ) (a : Idx m₁ m₂ m₃) :
    stretch Q m (some a) = m (some a) := by
  simp [stretch, Finsupp.update_apply]

theorem stretch_injective {Q : ℕ} (hQ : 0 < Q) :
    Function.Injective (stretch (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q) := by
  intro m m' h
  ext i
  cases i with
  | none =>
    have := congrArg (fun n => n none) h
    simp only [stretch_apply_none] at this
    exact Nat.eq_of_mul_eq_mul_left hQ this
  | some a =>
    have := congrArg (fun n => n (some a)) h
    simpa [stretch_apply_some] using this

theorem substTQ_monomial (Q : ℕ) (m : ZX m₁ m₂ m₃ →₀ ℕ) (a : ℂ) :
    substTQ Q (monomial m a : R) = monomial (stretch Q m) a := by
  induction m using Finsupp.induction generalizing a with
  | zero =>
    simp only [substTQ, aeval_monomial, Finsupp.prod_zero_index, mul_one]
    have : stretch Q (0 : ZX m₁ m₂ m₃ →₀ ℕ) = 0 := by ext i; cases i <;> simp [stretch]
    rw [this]; rfl
  | single_add i k s _ _ ih =>
    rw [monomial_single_add]
    have hsub : ∀ p q : R, substTQ Q (p * q) = substTQ Q p * substTQ Q q := fun p q => by
      simp [substTQ]
    rw [hsub, ih]
    have hX : ∀ j : ZX m₁ m₂ m₃, substTQ Q (X j ^ k : R) =
        X j ^ (k * (if j = none then Q else 1)) := by
      intro j
      cases j <;> simp [substTQ, ← pow_mul, mul_comm]
    have hs : Finsupp.single i (k * if i = none then Q else 1) + stretch Q s =
        stretch Q (Finsupp.single i k + s) := by
      ext j
      cases i <;> cases j <;> simp [stretch, Finsupp.update_apply, Finsupp.single_apply]; ring
    rw [hX, ← monomial_single_add, hs]


theorem rot_add (c : ℂ) (p q : R) : rot c (p + q) = rot c p + rot c q := by simp [rot]
theorem rot_mul (c : ℂ) (p q : R) : rot c (p * q) = rot c p * rot c q := by simp [rot]
theorem substTQ_add (Q : ℕ) (p q : R) : substTQ Q (p + q) = substTQ Q p + substTQ Q q := by
  simp [substTQ]
theorem substTQ_mul (Q : ℕ) (p q : R) : substTQ Q (p * q) = substTQ Q p * substTQ Q q := by
  simp [substTQ]

theorem coeff_rot (c : ℂ) (g : R) (m : ZX m₁ m₂ m₃ →₀ ℕ) :
    (rot c g).coeff m = c ^ (m none) * g.coeff m := by
  induction g using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [rot_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq => rw [rot_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]; ring

theorem coeff_substTQ_stretch {Q : ℕ} (hQ : 0 < Q) (g : R) (m : ZX m₁ m₂ m₃ →₀ ℕ) :
    (substTQ Q g).coeff (stretch Q m) = g.coeff m := by
  induction g using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [substTQ_monomial, coeff_monomial, coeff_monomial]
    exact if_congr ⟨fun h => stretch_injective hQ h, fun h => by rw [h]⟩ rfl rfl
  | add p q hp hq => rw [substTQ_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

theorem coeff_substTQ_of_not_dvd (Q : ℕ) (g : R) (n : ZX m₁ m₂ m₃ →₀ ℕ) (h : ¬ Q ∣ n none) :
    (substTQ Q g).coeff n = 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [substTQ_monomial, coeff_monomial, if_neg]
    intro he; apply h; rw [he, stretch_apply_none]; exact Dvd.intro _ rfl
  | add p q hp hq => rw [substTQ_add, MvPolynomial.coeff_add, hp, hq, add_zero]

theorem substTQ_injective {Q : ℕ} (hQ : 0 < Q) :
    Function.Injective (substTQ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q) := by
  intro g₁ g₂ h
  ext m
  rw [← coeff_substTQ_stretch hQ g₁ m, ← coeff_substTQ_stretch hQ g₂ m, h]

/-- descent: a polynomial whose `z`-exponents are multiples of `Q` is some `g(z^Q, x)` -/
theorem exists_substTQ_eq {Q : ℕ} (hQ : 0 < Q) (p : R) (h : ∀ n ∈ p.support, Q ∣ n none) :
    ∃ g : R, substTQ Q g = p := by
  classical
  refine ⟨∑ n ∈ p.support, monomial (Finsupp.update n none (n none / Q)) (p.coeff n), ?_⟩
  have hsum : ∀ (t : Finset (ZX m₁ m₂ m₃ →₀ ℕ)) (F : (ZX m₁ m₂ m₃ →₀ ℕ) → R),
      substTQ Q (∑ n ∈ t, F n) = ∑ n ∈ t, substTQ Q (F n) := by
    intro t F; simp [substTQ, map_sum]
  rw [hsum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hst : stretch Q (Finsupp.update n none (n none / Q)) = n := by
    refine Finsupp.ext fun i => ?_
    cases i with
    | none => simp [stretch, Nat.mul_div_cancel' (h n hn)]
    | some a => simp [stretch, Finsupp.update_apply]
  rw [substTQ_monomial, hst]

/-- projection onto the monomials whose `z`-exponent is a multiple of `Q` -/
def projQ (Q : ℕ) (p : R) : R :=
  ∑ n ∈ p.support.filter (fun n => Q ∣ n none), monomial n (p.coeff n)

theorem coeff_projQ (Q : ℕ) (p : R) (n : ZX m₁ m₂ m₃ →₀ ℕ) :
    (projQ Q p).coeff n = if Q ∣ n none then p.coeff n else 0 := by
  classical
  rw [projQ, coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, mem_support_iff]
  by_cases h1 : Q ∣ n none <;> by_cases h2 : p.coeff n = 0 <;> simp [h1, h2]

theorem projQ_substTQ_mul (Q : ℕ) (g h : R) :
    projQ Q (substTQ Q g * h) = substTQ Q g * projQ Q h := by
  ext n
  rw [coeff_projQ, coeff_mul, coeff_mul]
  split_ifs with hn
  · refine Finset.sum_congr rfl (fun ab hab => ?_)
    rw [coeff_projQ]
    split_ifs with hb
    · rfl
    · by_cases ha : Q ∣ ab.1 none
      · exfalso; apply hb
        have : ab.1 none + ab.2 none = n none := by
          rw [← (Finset.mem_antidiagonal.mp hab)]; rfl
        rw [← this] at hn
        exact (Nat.dvd_add_right ha).mp hn
      · rw [coeff_substTQ_of_not_dvd Q g _ ha, zero_mul, zero_mul]
  · symm
    refine Finset.sum_eq_zero (fun ab hab => ?_)
    rw [coeff_projQ]
    split_ifs with hb
    · by_cases ha : Q ∣ ab.1 none
      · exfalso; apply hn
        have : ab.1 none + ab.2 none = n none := by
          rw [← (Finset.mem_antidiagonal.mp hab)]; rfl
        rw [← this]; exact dvd_add ha hb
      · rw [coeff_substTQ_of_not_dvd Q g _ ha, zero_mul]
    · rw [mul_zero]

theorem projQ_substTQ (Q : ℕ) (g : R) : projQ Q (substTQ Q g) = substTQ Q g := by
  ext n
  rw [coeff_projQ]
  split_ifs with h
  · rfl
  · rw [coeff_substTQ_of_not_dvd Q g n h]

end Circle.S5
