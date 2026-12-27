import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Division

/-!
# QF/NormDescent — the norm argument for `z = T^Q` (`lem:w3-phases`, simple roots)

In `S = ℂ[w, y]` (`w = X none`) let `ρ` substitute `w ↦ w^Q` and `σ_a` substitute `w ↦ a w`.
* `ρ` is injective and its image is the set of `σ_ζ`-invariants (`ζ = e^{2πi/Q}`): `rho_injective`,
  `exists_rho_of_inv` (through `optionEquivLeft`, `ρ` is `Polynomial.expand Q`);
* divisibility between images of `ρ` descends (`rho_dvd_rho`, Reynolds averaging over `σ_{ζ^k}`);
* **`norm_lemma`**: if `A` is prime, `A ∤ w`, `A ∤ B`, then no `g ∈ S` other than `c w^j` divides both
  `w^a ρ(A)` and `w^b ρ(B)`: the norm `N(g) = ∏_k σ_{ζ^k}(g) = ρ(H)` has `H ∣ w^a A^Q`, `H ∣ w^b B^Q`, and
  `H ≁ w^j` forces `A ∣ H`, hence `A ∣ B`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QF

variable {σ : Type*}

/-- `w ↦ w^Q` -/
def rho (σ : Type*) (Q : ℕ) : MvPolynomial (Option σ) ℂ →ₐ[ℂ] MvPolynomial (Option σ) ℂ :=
  aeval fun o => Option.elim o (X none ^ Q) (fun i => X (some i))

/-- `w ↦ a w` -/
def scl (σ : Type*) (a : ℂ) : MvPolynomial (Option σ) ℂ →ₐ[ℂ] MvPolynomial (Option σ) ℂ :=
  aeval fun o => Option.elim o (C a * X none) (fun i => X (some i))

@[simp] lemma rho_X_none (Q : ℕ) : rho σ Q (X none) = X none ^ Q := by simp [rho]
@[simp] lemma rho_X_some (Q : ℕ) (i : σ) : rho σ Q (X (some i)) = X (some i) := by simp [rho]
@[simp] lemma scl_X_none (a : ℂ) : scl σ a (X none) = C a * X none := by simp [scl]
@[simp] lemma scl_X_some (a : ℂ) (i : σ) : scl σ a (X (some i)) = X (some i) := by simp [scl]

lemma scl_scl (a b : ℂ) (p : MvPolynomial (Option σ) ℂ) : scl σ a (scl σ b p) = scl σ (a * b) p := by
  have : (scl σ a).comp (scl σ b) = scl σ (a * b) := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | i
    · simp only [AlgHom.comp_apply, scl_X_none, map_mul, MvPolynomial.algHom_C,
        MvPolynomial.algebraMap_eq]; ring
    · simp
  exact congrArg (fun φ : MvPolynomial (Option σ) ℂ →ₐ[ℂ] MvPolynomial (Option σ) ℂ => φ p) this

lemma scl_one (p : MvPolynomial (Option σ) ℂ) : scl σ 1 p = p := by
  have : scl σ 1 = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with _ | i <;> simp
  rw [this]; rfl

lemma scl_rho {Q : ℕ} {a : ℂ} (ha : a ^ Q = 1) (p : MvPolynomial (Option σ) ℂ) :
    scl σ a (rho σ Q p) = rho σ Q p := by
  have : (scl σ a).comp (rho σ Q) = rho σ Q := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with _ | i
    · simp only [AlgHom.comp_apply, rho_X_none, map_pow, scl_X_none]
      rw [mul_pow, ← C_pow, ha, C_1, one_mul]
    · simp
  exact congrArg (fun φ : MvPolynomial (Option σ) ℂ →ₐ[ℂ] MvPolynomial (Option σ) ℂ => φ p) this

/-- `ρ` is `expand Q` -/
lemma optionEquivLeft_rho (Q : ℕ) (p : MvPolynomial (Option σ) ℂ) :
    optionEquivLeft ℂ σ (rho σ Q p) = Polynomial.expand _ Q (optionEquivLeft ℂ σ p) := by
  have : (optionEquivLeft ℂ σ).toAlgHom.comp (rho σ Q) =
      ((Polynomial.expand (MvPolynomial σ ℂ) Q).restrictScalars ℂ).comp
        (optionEquivLeft ℂ σ).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with _ | i
    · simp [optionEquivLeft_X_none]
    · simp [optionEquivLeft_X_some]
  exact congrArg (fun φ : MvPolynomial (Option σ) ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) => φ p) this

/-- `σ_a` is `p ↦ p(a X)` -/
lemma optionEquivLeft_scl (a : ℂ) (p : MvPolynomial (Option σ) ℂ) :
    optionEquivLeft ℂ σ (scl σ a p) =
      (optionEquivLeft ℂ σ p).comp (Polynomial.C (C a) * Polynomial.X) := by
  have : (optionEquivLeft ℂ σ).toAlgHom.comp (scl σ a) =
      ((Polynomial.aeval (Polynomial.C (C a) * Polynomial.X : Polynomial (MvPolynomial σ ℂ))).restrictScalars
        ℂ).comp (optionEquivLeft ℂ σ).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with _ | i
    · simp [optionEquivLeft_X_none, optionEquivLeft_C]
    · simp [optionEquivLeft_X_some]
  have h := congrArg (fun φ : MvPolynomial (Option σ) ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) => φ p) this
  simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars'] at h
  rw [Polynomial.comp_eq_aeval]
  exact h

lemma rho_injective {Q : ℕ} (hQ : 0 < Q) : Function.Injective (rho σ Q) := by
  intro p q h
  have h' := congrArg (optionEquivLeft ℂ σ) h
  rw [optionEquivLeft_rho, optionEquivLeft_rho] at h'
  exact (optionEquivLeft ℂ σ).injective (Polynomial.expand_injective hQ h')

lemma expand_contract_of_coeff {R : Type*} [CommRing R] {Q : ℕ} (hQ : Q ≠ 0) {f : Polynomial R}
    (hf : ∀ n, ¬ Q ∣ n → f.coeff n = 0) : Polynomial.expand R Q (Polynomial.contract Q f) = f := by
  ext n
  rw [Polynomial.coeff_expand (Nat.pos_of_ne_zero hQ)]
  split_ifs with h
  · rw [Polynomial.coeff_contract hQ, Nat.div_mul_cancel h]
  · rw [hf n h]

/-- the `σ_ζ`-invariants are the image of `ρ` -/
lemma exists_rho_of_inv {Q : ℕ} (hQ : 0 < Q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ Q)
    {p : MvPolynomial (Option σ) ℂ} (hp : scl σ ζ p = p) : ∃ H, rho σ Q H = p := by
  set P := optionEquivLeft ℂ σ p
  have hP : P.comp (Polynomial.C (C ζ) * Polynomial.X) = P := by
    rw [← optionEquivLeft_scl, hp]
  have hc : ∀ n, ¬ Q ∣ n → P.coeff n = 0 := by
    intro n hn
    have h1 := congrArg (fun q => q.coeff n) hP
    simp only [Polynomial.comp_C_mul_X_coeff] at h1
    have h2 : P.coeff n * (C (ζ ^ n) - 1) = 0 := by
      rw [mul_sub, mul_one, C_pow, h1, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exfalso
      have : ζ ^ n = 1 := by
        have := congrArg (MvPolynomial.constantCoeff) (sub_eq_zero.1 h)
        simpa using this
      exact hn ((hζ.pow_eq_one_iff_dvd n).1 this)
  refine ⟨(optionEquivLeft ℂ σ).symm (Polynomial.contract Q P), ?_⟩
  apply (optionEquivLeft ℂ σ).injective
  rw [optionEquivLeft_rho, AlgEquiv.apply_symm_apply, expand_contract_of_coeff hQ.ne' hc]

lemma scl_pow_sum {ζ : ℂ} {Q : ℕ} (hζ : ζ ^ Q = 1) (p : MvPolynomial (Option σ) ℂ) :
    scl σ ζ (∑ k ∈ Finset.range Q, scl σ (ζ ^ k) p) = ∑ k ∈ Finset.range Q, scl σ (ζ ^ k) p := by
  rw [map_sum]
  simp_rw [scl_scl, ← pow_succ']
  rcases Q with _ | Q
  · simp
  rw [Finset.sum_range_succ, Finset.sum_range_succ' _ (Q)]
  rw [hζ, pow_zero]

lemma scl_pow_prod {ζ : ℂ} {Q : ℕ} (hζ : ζ ^ Q = 1) (p : MvPolynomial (Option σ) ℂ) :
    scl σ ζ (∏ k ∈ Finset.range Q, scl σ (ζ ^ k) p) = ∏ k ∈ Finset.range Q, scl σ (ζ ^ k) p := by
  rw [map_prod]
  simp_rw [scl_scl, ← pow_succ']
  rcases Q with _ | Q
  · simp
  rw [Finset.prod_range_succ, Finset.prod_range_succ' _ (Q)]
  rw [hζ, pow_zero]

/-- divisibility between images of `ρ` descends -/
lemma rho_dvd_rho {Q : ℕ} (hQ : 0 < Q) {H G : MvPolynomial (Option σ) ℂ}
    (h : rho σ Q H ∣ rho σ Q G) : H ∣ G := by
  obtain ⟨c, hc⟩ := h
  set ζ := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hζ : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  set c' := ∑ k ∈ Finset.range Q, scl σ (ζ ^ k) c
  obtain ⟨H', hH'⟩ := exists_rho_of_inv hQ hζ (scl_pow_sum hζ.pow_eq_one c)
  have hsum : ∑ k ∈ Finset.range Q, scl σ (ζ ^ k) (rho σ Q G) = rho σ Q H * c' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc, map_mul, scl_rho (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])]
  have hsum' : ∑ k ∈ Finset.range Q, scl σ (ζ ^ k) (rho σ Q G) = rho σ Q (C (Q : ℂ) * G) := by
    rw [Finset.sum_congr rfl fun k _ =>
      scl_rho (σ := σ) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) G]
    rw [Finset.sum_const, Finset.card_range, map_mul, nsmul_eq_mul, MvPolynomial.algHom_C,
      MvPolynomial.algebraMap_eq, ← C_eq_natCast]
  rw [hsum', show c' = rho σ Q H' from hH'.symm, ← map_mul] at hsum
  have h2 := rho_injective hQ hsum
  refine ⟨C ((Q : ℂ)⁻¹) * H', ?_⟩
  have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  calc G = C ((Q : ℂ)⁻¹) * (C (Q : ℂ) * G) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hQ', C_1, one_mul]
    _ = H * (C ((Q : ℂ)⁻¹) * H') := by rw [h2]; ring

lemma dvd_of_dvd_mul_pow_prime {M : Type*} [CommRing M] [IsDomain M] {A h x : M}
    (hA : Prime A) (hAh : ¬ A ∣ h) : ∀ n : ℕ, h ∣ x * A ^ n → h ∣ x
  | 0, hx => by simpa using hx
  | n + 1, hx => by
    apply dvd_of_dvd_mul_pow_prime hA hAh n
    obtain ⟨k, hk⟩ := hx
    have hA' : A ∣ h * k := ⟨x * A ^ n, by rw [← hk, pow_succ]; ring⟩
    rcases hA.dvd_or_dvd hA' with h1 | ⟨k', rfl⟩
    · exact absurd h1 hAh
    · refine ⟨k', ?_⟩
      have : (x * A ^ n) * A = (h * k') * A := by rw [mul_assoc, ← pow_succ, hk]; ring
      exact mul_right_cancel₀ hA.ne_zero this

/-- **the norm argument** -/
theorem norm_lemma {Q : ℕ} (hQ : 0 < Q) {A B g : MvPolynomial (Option σ) ℂ} (hA : Prime A)
    (hAX : ¬ A ∣ X none) (hAB : ¬ A ∣ B) (hg : ∀ j, ¬ Associated g (X none ^ j)) {a b : ℕ}
    (h1 : g ∣ X none ^ a * rho σ Q A) (h2 : g ∣ X none ^ b * rho σ Q B) : False := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hζ : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hQ.ne'
  have hXp : Prime (X none : MvPolynomial (Option σ) ℂ) := MvPolynomial.prime_X
  let N : MvPolynomial (Option σ) ℂ → MvPolynomial (Option σ) ℂ :=
    fun p => ∏ k ∈ Finset.range Q, scl σ (ζ ^ k) p
  have hNdvd : ∀ p q, p ∣ q → N p ∣ N q := by
    rintro p q ⟨c, rfl⟩
    exact ⟨N c, by simp only [N, map_mul, Finset.prod_mul_distrib]⟩
  -- the norm of `w^a ρ(A)`
  have hNval : ∀ (e : ℕ) (P : MvPolynomial (Option σ) ℂ), ∃ u : ℂ, u ≠ 0 ∧
      N (X none ^ e * rho σ Q P) = C u * rho σ Q (X none ^ e * P ^ Q) := by
    intro e P
    have hroot : ∀ k : ℕ, (ζ ^ k) ^ Q = 1 := fun k => by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    refine ⟨∏ k ∈ Finset.range Q, (ζ ^ k) ^ e,
      Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (pow_ne_zero _ hζ0), ?_⟩
    calc N (X none ^ e * rho σ Q P)
        = ∏ k ∈ Finset.range Q, (C ((ζ ^ k) ^ e) * (X none ^ e * rho σ Q P)) :=
          Finset.prod_congr rfl fun k _ => by
            rw [map_mul, map_pow, scl_X_none, scl_rho (hroot k), mul_pow, ← C_pow]; ring
      _ = C (∏ k ∈ Finset.range Q, (ζ ^ k) ^ e) * rho σ Q (X none ^ e * P ^ Q) := by
          rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.card_range]
          simp only [map_mul, map_pow, rho_X_none]; ring
  have hNinv : scl σ ζ (N g) = N g := scl_pow_prod hζ.pow_eq_one g
  obtain ⟨H, hH⟩ := exists_rho_of_inv hQ hζ hNinv
  have hdesc : ∀ (e : ℕ) (P : MvPolynomial (Option σ) ℂ), g ∣ X none ^ e * rho σ Q P →
      H ∣ X none ^ e * P ^ Q := by
    intro e P hgP
    obtain ⟨u, hu, hNu⟩ := hNval e P
    have h3 := hNdvd _ _ hgP
    rw [hNu, ← hH] at h3
    apply rho_dvd_rho hQ
    exact (IsUnit.dvd_mul_left ((Ne.isUnit hu).map (C : ℂ →+* MvPolynomial (Option σ) ℂ))).1 h3
  have hHA := hdesc a A h1
  have hHB := hdesc b B h2
  -- `H` is not a power of `w`
  have hHX : ∀ j, ¬ Associated H (X none ^ j) := by
    intro j hj
    have h4 : Associated (N g) (X none ^ (Q * j)) := by
      rw [← hH, pow_mul, ← rho_X_none, ← map_pow]
      exact hj.map (rho σ Q)
    have hgN : g ∣ N g := by
      have := Finset.dvd_prod_of_mem (fun k => scl σ (ζ ^ k) g) (Finset.mem_range.2 hQ)
      simpa [scl_one] using this
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow hXp _).1 (hgN.trans h4.dvd)
    exact hg i hi
  have hAH : A ∣ H := by
    by_contra hAH
    have h5 := dvd_of_dvd_mul_pow_prime hA hAH Q hHA
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow hXp _).1 h5
    exact hHX i hi
  have h6 := hAH.trans hHB
  rcases hA.dvd_or_dvd h6 with h7 | h7
  · exact hAX (hA.dvd_of_dvd_pow h7)
  · exact hAB (hA.dvd_of_dvd_pow h7)

end Circle.QF
