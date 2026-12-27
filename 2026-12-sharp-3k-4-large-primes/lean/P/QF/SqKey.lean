import P.QF.Subst
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# QF/SqKey — no repeated factor of `f(w^Q, s)` other than `w`

* `exists_x_var`: an irreducible `f(z, x)` with `z ∤ f` and `z − c ∤ f` (`c ≠ 0`) involves some `x_v`
  (otherwise it is a polynomial in `z` of positive degree, with a root);
* `not_dvd_pderiv'`: a polynomial involving `x_v` does not divide `∂_v f` (degree in `x_v`);
* `prime_rename_of_irreducible`;
* **`sq_key`**: a prime `g` of `ℂ[w, ξ]` with `g² ∣ f(w^Q, s)` is associated to `w`.
-/

open MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF

variable {κ : Type*}

lemma exists_x_var {f : MvPolynomial (Option κ) ℂ} (hf : Irreducible f) (hX : ¬ X none ∣ f)
    (hc : ∀ c : ℂ, c ≠ 0 → ¬ (X none - C c ∣ f)) : ∃ v, ∃ s ∈ f.support, s (some v) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  set φ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] Polynomial ℂ :=
    aeval fun o => Option.elim o Polynomial.X (fun _ => 0)
  set ψ : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Option κ) ℂ := Polynomial.aeval (X none)
  have hmono : ∀ s ∈ f.support, monomial s (f.coeff s) = C (f.coeff s) * X none ^ s none := by
    intro s hs
    have : s = Finsupp.single none (s none) := by
      ext o; rcases o with _ | v
      · simp
      · rw [h v s hs]; simp
    rw [show monomial s (f.coeff s) = monomial (Finsupp.single none (s none)) (f.coeff s) from
      congrArg (fun m => monomial m (f.coeff s)) this]
    exact (C_mul_X_pow_eq_monomial).symm
  have hψφ : ψ (φ f) = f := by
    calc ψ (φ f) = ∑ s ∈ f.support, ψ (φ (monomial s (f.coeff s))) := by
          conv_lhs => rw [f.as_sum]
          simp only [map_sum]
      _ = ∑ s ∈ f.support, monomial s (f.coeff s) := Finset.sum_congr rfl fun s hs => by
          rw [hmono s hs]; simp [φ, ψ]
      _ = f := f.as_sum.symm
  set p := φ f
  by_cases hp : p.degree ≤ 0
  · rw [Polynomial.eq_C_of_degree_le_zero hp] at hψφ
    rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hψφ
    rw [← hψφ] at hf
    by_cases h0 : p.coeff 0 = 0
    · rw [h0, C_0] at hf; exact hf.ne_zero rfl
    · exact hf.not_isUnit ((Ne.isUnit h0).map C)
  · push Not at hp
    obtain ⟨c, hcr⟩ := Complex.exists_root hp
    have hdvd : Polynomial.X - Polynomial.C c ∣ p := Polynomial.dvd_iff_isRoot.2 hcr
    have h2 := map_dvd ψ hdvd
    rw [hψφ, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at h2
    by_cases hc0 : c = 0
    · rw [hc0, C_0, sub_zero] at h2; exact hX h2
    · exact hc c hc0 h2

lemma not_dvd_pderiv' {σ : Type*} {i : σ} {f : MvPolynomial σ ℂ} (hi : ∃ s ∈ f.support, s i ≠ 0) :
    ¬ f ∣ pderiv i f := by
  classical
  obtain ⟨s, hs, hsi⟩ := hi
  have hf0 : f ≠ 0 := by rintro rfl; simp at hs
  set Dg := degreeOf i f
  have hDg : 0 < Dg := lt_of_lt_of_le (Nat.pos_of_ne_zero hsi) (monomial_le_degreeOf i hs)
  obtain ⟨s₀, hs₀, hs₀i⟩ : ∃ s₀ ∈ f.support, s₀ i = Dg := by
    rw [show Dg = f.support.sup (fun m => m i) from degreeOf_eq_sup i f]
    obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_eq_sup f.support ⟨s, hs⟩ (fun m => m i)
    exact ⟨m, hm, hm'.symm⟩
  have hle : Finsupp.single i 1 ≤ s₀ := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  have hd0 : pderiv i f ≠ 0 := by
    intro h0
    have key : f.coeff s₀ * ((((s₀ - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : ℂ) + 1) = 0 := by
      have := coeff_pderiv (i := i) f (s₀ - Finsupp.single i 1)
      rw [tsub_add_cancel_of_le hle, h0] at this
      rw [← this]; simp
    have h3 : (((s₀ - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : ℂ) + 1 ≠ 0 := by
      norm_cast
    exact mul_ne_zero (mem_support_iff.1 hs₀) h3 key
  have hlt : degreeOf i (pderiv i f) < Dg := by
    rw [degreeOf_lt_iff hDg]
    intro m hm
    have h1 := coeff_pderiv (i := i) f m
    rw [mem_support_iff] at hm
    have h2 : f.coeff (m + Finsupp.single i 1) ≠ 0 := by
      intro h; rw [h, zero_mul] at h1; exact hm h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.2 h2)
    simp at h3
    omega
  rintro ⟨k, hk⟩
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hd0 hk
  have := degreeOf_mul_eq (n := i) hf0 hk0
  rw [← hk] at this
  omega

lemma prime_rename_of_irreducible {σ τ : Type*} {f : MvPolynomial σ ℂ} (hf : Irreducible f) {e : σ → τ}
    (he : Function.Injective e) : Prime (rename e f) := by
  have hfp : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.1 hf
  have h1 : rename e f = rename ((↑) : Set.range e → τ) (rename (Equiv.ofInjective e he) f) := by
    rw [rename_rename]; rfl
  rw [h1, prime_rename_iff]
  exact (MulEquiv.prime_iff (renameEquiv ℂ (Equiv.ofInjective e he)).toMulEquiv).2 hfp

variable {ι : Type*} [DecidableEq ι] {D : ι → Finset ℤ} {cE : ι → ℤ → ℕ} {u₀ : ι → ℤ}

/-- **no repeated factor other than `w`** -/
theorem sq_key (hD : ∀ v, u₀ v ∈ D v) {Q : ℕ} (hQ : 0 < Q) {f : MvPolynomial (Option ι) ℂ}
    (hf : Irreducible f) (hX : ¬ X none ∣ f) {v : ι} (hv : ∃ s ∈ f.support, s (some v) ≠ 0)
    {g : MvPolynomial (Option (ι × ℤ)) ℂ} (hg : Prime g) (hsq : g ^ 2 ∣ theta D cE Q f) :
    Associated g (X none) := by
  by_contra hgX
  have hXp : Prime (X none : MvPolynomial (Option (ι × ℤ)) ℂ) := MvPolynomial.prime_X
  have hgXd : ¬ g ∣ X none := fun h => hgX (hg.irreducible.associated_of_dvd hXp.irreducible h)
  have hgpow : ∀ j, ¬ g ∣ X none ^ j := fun j h => hgXd (hg.dvd_of_dvd_pow h)
  have h1 : g ∣ theta D cE Q f := (dvd_pow_self g two_ne_zero).trans hsq
  have h2 : g ∣ theta D cE Q (pderiv (some v) f) := by
    obtain ⟨k, hk⟩ := hsq
    have h3 := congrArg (pderiv (some (v, u₀ v))) hk
    rw [pderiv_theta hD] at h3
    have h4 : g ∣ theta D cE Q (pderiv (some v) f) * X none ^ cE v (u₀ v) := by
      rw [h3, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
      exact ⟨g * pderiv _ k + k * (2 * pderiv _ g), by norm_num; ring⟩
    rcases hg.dvd_or_dvd h4 with h5 | h5
    · exact h5
    · exact absurd h5 (hgpow _)
  set A := rename (ren u₀) f
  set B := rename (ren u₀) (pderiv (some v) f)
  have hA : Prime A := prime_rename_of_irreducible hf (ren_injective u₀)
  have hkA : killCompl (ren_injective u₀) A = f := killCompl_rename_app _ _
  have hkB : killCompl (ren_injective u₀) B = pderiv (some v) f := killCompl_rename_app _ _
  have hkX : killCompl (ren_injective u₀) (X none : MvPolynomial (Option (ι × ℤ)) ℂ) = X none := by
    have : (X none : MvPolynomial (Option (ι × ℤ)) ℂ) = rename (ren u₀) (X none) := by
      rw [rename_X]; rfl
    rw [this, killCompl_rename_app]
  have hAX : ¬ A ∣ X none := by
    intro h
    have h' := map_dvd (killCompl (ren_injective u₀)) h
    rw [hkA, hkX] at h'
    exact hX (hf.dvd_symm (MvPolynomial.prime_X.irreducible) h')
  have hAB : ¬ A ∣ B := by
    intro h
    have h' := map_dvd (killCompl (ren_injective u₀)) h
    rw [hkA, hkB] at h'
    exact not_dvd_pderiv' hv h'
  obtain ⟨M, gt, hgt⟩ := exists_Phi (cE := cE) hD g
  have hgt' : ∀ j, ¬ Associated gt (X none ^ j) := by
    intro j hj
    have h6 := hj.map (Phi D cE u₀)
    rw [hgt, map_pow, Phi_X_none] at h6
    exact hgpow j ((Dvd.intro_left _ rfl).trans h6.dvd)
  have htr : ∀ F, g ∣ theta D cE Q F → ∃ a, gt ∣ X none ^ a * rho (ι × ℤ) Q (rename (ren u₀) F) := by
    rintro F ⟨k, hk⟩
    obtain ⟨M', kt, hkt⟩ := exists_Phi (cE := cE) hD k
    refine ⟨M + M', kt, ?_⟩
    apply Phi_injective hD
    rw [map_mul, map_mul, map_pow, Phi_X_none, ← theta_eq, hk, hgt, hkt]
    ring
  obtain ⟨a, ha⟩ := htr f h1
  obtain ⟨b, hb⟩ := htr _ h2
  exact norm_lemma hQ hA hAX hAB hgt' ha hb

end Circle.QF
