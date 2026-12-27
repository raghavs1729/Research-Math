import P.QC.QIntDefs
import P.S3.Principal
import P.S5.PsiNonzero
import Mathlib.FieldTheory.Galois.Infinite

/-!
# QC/QIntGal — (I5b) `InactivePoly`: the polynomial of the inactive eigenvalues is rational

`Gal(K̄/K)` permutes the eigenforms restricted to `H` (unique factorization of the product formula, as in
`QC2Galois`), preserving the complement of a Galois orbit; so the coefficients of
`∏_{s ∉ Δ}(X − λ_s(Y))` are fixed by `Gal(K̄/K)`, hence lie in `K`.
-/

open Circle

noncomputable section

namespace Circle.QInt

open QC2

/-- a nonzero principal minor of `ω` of size `rank ω` -/
theorem exists_J {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) : ∃ J : Finset (Idx m₁ m₂ m₃),
    J.card = (omegaGen T).rank ∧ (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := by
  obtain ⟨J, hJ, hd⟩ := S3.exists_principal_det_ne_zero (omegaGen T) (S5.omegaGen_alt T).2
  exact ⟨J, hJ, hd⟩

/-- `σ ∈ Gal(K̄/K)` permutes the eigenforms on `H` -/
theorem conj_perm {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (σ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃) (s : Fin ED.n) :
    ∃ s' : Fin ED.n, ∀ h ∈ Hgen T, σ (ED.lam s (toBar h)) = ED.lam s' (toBar h) := by
  classical
  obtain ⟨J, hJ, hJ0⟩ := exists_J T
  set L : Fin ED.n → MvPolynomial (Fin (pH T)) (Kbar m₁ m₂ m₃) := fun t => linP T (ED.lam t) with hL
  set M : Fin ED.n → MvPolynomial (Fin (pH T)) (Kbar m₁ m₂ m₃) :=
    fun t => linP T (conjF σ (ED.lam t)) with hM
  have evL : ∀ t c, MvPolynomial.eval (kpt T c) (L t) = ED.lam t (toBar (vecH T c)) := fun t c =>
    eval_linP T _ c
  have evM : ∀ t c, MvPolynomial.eval (kpt T c) (M t) = σ (ED.lam t (toBar (vecH T c))) := fun t c => by
    rw [hM, eval_linP, conjF_toBar]
  obtain ⟨cx, hcx⟩ := exists_vecH T (QC.genX_mem_Hgen T)
  have hx1 : ∀ t, ED.lam t (toBar (vecH T cx)) = 1 := fun t => by rw [hcx]; exact ED.at_x t
  have L1 : ∀ t, MvPolynomial.eval (kpt T cx) (L t) = 1 := fun t => by rw [evL, hx1]
  have M1 : ∀ t, MvPolynomial.eval (kpt T cx) (M t) = 1 := fun t => by rw [evM, hx1, map_one]
  have Ld : ∀ t, (L t).totalDegree = 1 := fun t =>
    totalDegree_eq_one_of (totalDegree_linP_le T _) (L1 t) (eval_linP_zero T _)
  have Md : ∀ t, (M t).totalDegree = 1 := fun t =>
    totalDegree_eq_one_of (totalDegree_linP_le T _) (M1 t) (eval_linP_zero T _)
  have ne0 : ∀ P : MvPolynomial (Fin (pH T)) (Kbar m₁ m₂ m₃), P.totalDegree = 1 → P ≠ 0 :=
    fun P hP h => by rw [h] at hP; simp at hP
  have hprod : ∏ t, M t ^ (2 * ED.d t) = ∏ t, L t ^ (2 * ED.d t) := by
    refine poly_eq_of_K T fun c => ?_
    simp only [map_prod, map_pow, evM, evL]
    exact prod_conj ED J hJ hJ0 σ (vecH_mem T c)
  have hqp : Prime (M s) := prime_of_totalDegree_one (Md s)
  have hdvd : M s ∣ ∏ t, L t ^ (2 * ED.d t) := by
    rw [← hprod]
    refine dvd_trans (dvd_pow_self (M s) ?_) (Finset.dvd_prod_of_mem _ (Finset.mem_univ s))
    have := hd s; omega
  obtain ⟨t, -, hdt⟩ := (Prime.dvd_finsetProd_iff hqp _).1 hdvd
  have h1 := hqp.dvd_of_dvd_pow hdt
  have e := eq_of_dvd_lin (Md s) (Ld t).le (ne0 _ (Ld t)) (M1 s) (L1 t) h1
  refine ⟨t, fun h hh => ?_⟩
  obtain ⟨c, rfl⟩ := exists_vecH T hh
  rw [← evM, ← evL, e]

/-- **(I5b)** -/
theorem inactivePoly : InactivePoly := by
  classical
  intro m₁ m₂ m₃ T ED hd i₀ Y hY
  have distinctH : ∀ t t', (∀ h ∈ Hgen T, ED.lam t (toBar h) = ED.lam t' (toBar h)) → t = t' := by
    intro t t' heq
    by_contra hne
    obtain ⟨h, hh, hne'⟩ := ED.distinct t t' hne
    exact hne' (heq h hh)
  choose π hπ using fun σ => conj_perm ED hd σ
  have πinj : ∀ σ, Function.Injective (π σ) := by
    intro σ s s' he
    refine distinctH s s' fun h hh => σ.injective ?_
    rw [hπ σ s h hh, hπ σ s' h hh, he]
  have πbij : ∀ σ, Function.Bijective (π σ) := fun σ => Finite.injective_iff_bijective.1 (πinj σ)
  have πΔ : ∀ σ s, s ∈ galOrbit ED i₀ ↔ π σ s ∈ galOrbit ED i₀ := by
    intro σ s
    rw [mem_galOrbit, mem_galOrbit]
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨τ.trans σ, fun h hh => ?_⟩
      rw [← hπ σ s h hh, hτ h hh, AlgEquiv.trans_apply]
    · rintro ⟨τ, hτ⟩
      refine ⟨τ.trans σ.symm, fun h hh => ?_⟩
      rw [AlgEquiv.trans_apply, ← hτ h hh, ← hπ σ s h hh, AlgEquiv.symm_apply_apply]
  set q : Polynomial (Kbar m₁ m₂ m₃) :=
    ∏ s ∈ Finset.univ.filter (fun s => s ∉ galOrbit ED i₀),
      (Polynomial.X - Polynomial.C (ED.lam s (toBar Y))) with hq
  have hqm : q.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _
  have hfix : ∀ σ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃,
      q.map (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) = q := by
    intro σ
    rw [hq, Polynomial.map_prod]
    refine Finset.prod_equiv (Equiv.ofBijective (π σ) (πbij σ)) (fun s => ?_) (fun s _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.ofBijective_apply]
      exact not_congr (πΔ σ s)
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Equiv.ofBijective_apply,
        RingHom.coe_coe]
      rw [hπ σ s Y hY]
  have hlift : q ∈ Polynomial.lifts (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have := congrArg (fun p : Polynomial (Kbar m₁ m₂ m₃) => p.coeff k) (hfix σ)
    simpa only [Polynomial.coeff_map, RingHom.coe_coe] using this
  obtain ⟨p, hp, -, hpm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hqm
  exact ⟨p, hpm, hp⟩

end Circle.QInt

#print axioms Circle.QInt.inactivePoly
