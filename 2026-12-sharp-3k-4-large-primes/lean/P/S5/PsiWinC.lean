import P.S5.PsiWinB

/-!
# S5/PsiWinC — `(z − 1)^{r−1}` divides every principal Pfaffian of order `2r` of `ω̃`

graphroots.md l.26–27: "`ω(1,x)` has square zero, so the expansion requires at least `r − 1`
differences from that two-form." In matrix terms: `ω(1,x) = ι_x(u_A ∧ u_B ∧ u_C)` has all columns in the
span of the three list indicators, so rank `≤ 3`, hence `≤ 2` (alternating, `even_rank_of_alt`); then
`pow_dvd_pf_of_rank_le` over `ℂ(x)[z]` at `z = 1`, and division by the monic `(z − 1)^{r−1}` stays in
`ℂ[x][z]`.
-/

open Matrix Finset Polynomial

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `ω̃` is alternating (it is `z^{Kmax} ω` inside `ℂ(z,x)`) -/
theorem omegaPoly_isAlt (T : Trio m₁ m₂ m₃) : (omegaPoly T).IsAltMat := by
  have hinj : Function.Injective (algebraMap (SZ m₁ m₂ m₃) (Kzx m₁ m₂ m₃)) :=
    IsFractionRing.injective _ _
  have hm := omegaPoly_map T
  refine ⟨fun v => hinj ?_, fun v w => hinj ?_⟩
  · have := congrFun (congrFun hm v) v
    rw [map_apply, Matrix.smul_apply, (omegaGen_alt T).1 v, smul_zero] at this
    rw [this, map_zero]
  · have h1 := congrFun (congrFun hm w) v
    have h2 := congrFun (congrFun hm v) w
    rw [map_apply, Matrix.smul_apply, (omegaGen_alt T).2 v w] at h1
    rw [map_apply, Matrix.smul_apply] at h2
    rw [h1, map_neg, h2, smul_neg]

/-- `ι_x (u_A ∧ u_B ∧ u_C)` has rank at most `3` -/
theorem rank_contract_one_le {F : Type*} [Field F] (x : Idx m₁ m₂ m₃ → F) :
    (contract (altExtend fun _ _ _ => (1 : F)) x).rank ≤ 3 := by
  classical
  set sA := ∑ i, x (Sum.inl i)
  set sB := ∑ j, x (Sum.inr (Sum.inl j))
  set sC := ∑ k, x (Sum.inr (Sum.inr k))
  let Mid : Fin 3 → Fin 3 → F := ![![0, sC, -sB], ![-sC, 0, sA], ![sB, -sA, 0]]
  let U : Matrix (Idx m₁ m₂ m₃) (Fin 3) F := fun v l => if listOf v = l then 1 else 0
  let N : Matrix (Fin 3) (Idx m₁ m₂ m₃) F := fun l w => Mid l (listOf w)
  have hfac : contract (altExtend fun _ _ _ => (1 : F)) x = U * N := by
    ext v w
    rw [Matrix.mul_apply]
    simp only [U, N, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [contract, Fintype.sum_sum_type]
    rcases v with i | j | k <;> rcases w with i' | j' | k' <;>
      simp [altExtend, listOf, Mid, sA, sB, sC, Finset.sum_neg_distrib]
  rw [hfac]
  exact (rank_mul_le_left U N).trans ((rank_le_card_width U).trans (by simp))

instance kx_charZero : CharZero (Kx m₁ m₂ m₃) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (Kx m₁ m₂ m₃)).injective

/-- `ℂ[z, x] → ℂ(x)[z]` -/
def toKxZ : SZ m₁ m₂ m₃ →+* (Kx m₁ m₂ m₃)[X] :=
  (Polynomial.mapRingHom (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃))).comp
    (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toRingEquiv.toRingHom

theorem eval_one_toKxZ_omegaPoly (T : Trio m₁ m₂ m₃) (v w : Idx m₁ m₂ m₃) :
    (toKxZ (omegaPoly T v w)).eval 1 =
      contract (altExtend fun _ _ _ => (1 : Kx m₁ m₂ m₃)) (fun u => genPt u) v w := by
  set ψ : SZ m₁ m₂ m₃ →+* Kx m₁ m₂ m₃ := (Polynomial.evalRingHom 1).comp toKxZ
  have hψ : ∀ p, (toKxZ p).eval 1 = ψ p := fun p => rfl
  have hXs : ∀ u, ψ (MvPolynomial.X (some u)) = genPt u := by
    intro u
    simp [ψ, toKxZ, MvPolynomial.optionEquivLeft_X_some, genPt]
  have hXn : ψ (MvPolynomial.X none) = 1 := by
    simp [ψ, toKxZ, MvPolynomial.optionEquivLeft_X_none]
  rw [hψ, omegaPoly, map_sum, contract]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, hXs, tauPoly, map_altExtendR]
  congr 1
  congr 1
  funext i j k
  rw [map_pow, hXn, one_pow]

/-- **`(z − 1)^{r − 1}` divides the principal Pfaffians of order `2r`** -/
theorem pow_dvd_pf_omegaPoly (T : Trio m₁ m₂ m₃) {r : ℕ} (e : Fin (2 * r) → Idx m₁ m₂ m₃) :
    (MvPolynomial.X none - 1 : SZ m₁ m₂ m₃) ^ (r - 1) ∣ pf ((omegaPoly T).submatrix e e) := by
  classical
  set P := pf ((omegaPoly T).submatrix e e)
  set M1 := ((omegaPoly T).submatrix e e).map toKxZ
  have hM1 : M1.IsAltMat := ((omegaPoly_isAlt T).submatrix e).map toKxZ
  have hval : M1.map (eval 1) =
      (contract (altExtend fun _ _ _ => (1 : Kx m₁ m₂ m₃)) (fun u => genPt u)).submatrix e e := by
    ext i j
    simp only [M1, map_apply, submatrix_apply]
    exact eval_one_toKxZ_omegaPoly T (e i) (e j)
  have hrank : (M1.map (eval 1)).rank ≤ 2 * 1 := by
    have h3 : (M1.map (eval 1)).rank ≤ 3 := by
      rw [hval]
      exact (rank_submatrix_le _ _ _).trans (rank_contract_one_le _)
    have halt : (M1.map (eval 1)).IsAltMat := by
      have := hM1.map (Polynomial.evalRingHom 1)
      rwa [Polynomial.coe_evalRingHom] at this
    have hev := even_rank_of_alt (M1.map (eval 1)) halt.1 (fun i j => halt.2 i j)
    obtain ⟨k, hk⟩ := hev
    omega
  have hdvd := pow_dvd_pf_of_rank_le hM1 1 hrank
  rw [show 2 * r / 2 - 1 = r - 1 by omega, pf_map] at hdvd
  -- back to `ℂ[x][z]`
  set ι := algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  set Q := MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃) P
  set g : (MvPolynomial (Idx m₁ m₂ m₃) ℂ)[X] := (X - C 1) ^ (r - 1)
  have hg : g.Monic := (monic_X_sub_C 1).pow _
  have hgmap : g.map ι = (X - C 1) ^ (r - 1) := by simp [g]
  have hQ : toKxZ P = Q.map ι := rfl
  have hmod : Q %ₘ g = 0 := by
    apply Polynomial.map_injective ι hι
    rw [map_modByMonic ι hg, Polynomial.map_zero, hgmap, ← hQ]
    exact (modByMonic_eq_zero_iff_dvd ((monic_X_sub_C 1).pow _)).mpr hdvd
  have hgQ : g ∣ Q := (modByMonic_eq_zero_iff_dvd hg).mp hmod
  have hsymm : (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm g =
      (MvPolynomial.X none - 1 : SZ m₁ m₂ m₃) ^ (r - 1) := by
    apply (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).injective
    rw [AlgEquiv.apply_symm_apply, map_pow, map_sub, MvPolynomial.optionEquivLeft_X_none, map_one]
    simp [g]
  have := map_dvd (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm hgQ
  rwa [hsymm, AlgEquiv.symm_apply_apply] at this

end Circle.S5
