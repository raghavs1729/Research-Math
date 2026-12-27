import P.Mono.SimpleShape

/-!
# Mono/QGalShape — Mono/SimpleShape for a second polynomial `g` under the
same substitution `ψ` of the family `X_W` (built from `D.f`): bottom and top coefficients of `ψ(P_g)`, value at `t₀`.
Used for the other phases of the quarter (the family is the one of phase `j`). Proofs copied with `D.f ↦ g`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

namespace SD

variable {D : SD m₁ m₂ m₃} (hD : D.Good)
include hD

theorem map_ψ_genRoot_g (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (genRoot D.Q D.lo D.hi g).map D.ψ = aevalQ D.Q D.XW g := by
  rw [genRoot_eq_aevalQ, ← coe_mapRingHom, map_aevalQ _ (by simp) (by simp)]
  congr 1
  funext b
  rw [coe_mapRingHom, map_ψ_genX hD]

variable (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hon : OnlyList D.l g)
include hon

theorem hw_support_g : ∀ c ∈ g.support, ∀ b, c (some b) ≠ 0 → 0 ≤ D.lo b ∧ D.lo b ≤ D.hi b := by
  intro c hc b hb
  have := hD.hwin b (hon c hc b hb)
  omega

/-- the bottom coefficient under `ψ` -/
theorem ψ_bot_g (d : ℕ) (hd : ∀ c ∈ g.support, ∑ b : Idx m₁ m₂ m₃, c (some b) = d)
    (A : Finset (ZX m₁ m₂ m₃ →₀ ℕ)) (hA : A ⊆ g.support) :
    D.ψ (∑ c ∈ A, MvPolynomial.C (g.coeff c) *
        ∏ b : Idx m₁ m₂ m₃, (MvPolynomial.X (b, D.lo b) : Rξ m₁ m₂ m₃) ^ c (some b)) =
      MvPolynomial.C (D.t₀ ^ (2 * d)) * ∑ c ∈ A, MvPolynomial.C (g.coeff c) *
        ∏ b : Idx m₁ m₂ m₃, (MvPolynomial.X (b, D.lo b) : Rξ m₁ m₂ m₃) ^ c (some b) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [map_mul, MvPolynomial.algHom_C, map_prod]
  have : ∀ b : Idx m₁ m₂ m₃, D.ψ (MvPolynomial.X (b, D.lo b) ^ c (some b)) =
      MvPolynomial.C (D.t₀ ^ 2) ^ c (some b) * MvPolynomial.X (b, D.lo b) ^ c (some b) := by
    intro b
    by_cases h0 : c (some b) = 0
    · simp [h0]
    · rw [map_pow, ψ_X_lo hD b (hon c (hA hc) b h0), mul_pow]
  rw [Finset.prod_congr rfl fun b _ => this b, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hd c (hA hc), ← map_pow, ← pow_mul]
  simp only [MvPolynomial.algebraMap_eq]
  ring

/-- the top coefficient under `ψ` -/
theorem ψ_top_g (A : Finset (ZX m₁ m₂ m₃ →₀ ℕ)) (hA : A ⊆ g.support) :
    D.ψ (∑ c ∈ A, MvPolynomial.C (g.coeff c) *
        ∏ b : Idx m₁ m₂ m₃, (MvPolynomial.X (b, D.hi b) : Rξ m₁ m₂ m₃) ^ c (some b)) =
      ∑ c ∈ A, MvPolynomial.C (g.coeff c) *
        ∏ b : Idx m₁ m₂ m₃, (MvPolynomial.X (b, D.hi b - 2) : Rξ m₁ m₂ m₃) ^ c (some b) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [map_mul, MvPolynomial.algHom_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases h0 : c (some b) = 0
  · simp [h0]
  · rw [map_pow, ψ_X_hi hD b (hon c (hA hc) b h0)]

variable (hQ : 0 < D.Q) (hhom : HomogX g) (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X])
  (hP : genRoot D.Q D.lo D.hi g = X ^ L * P) (hP0 : P.coeff 0 ≠ 0)
include hQ hhom hP hP0

theorem FW_eq_mul_g : aevalQ D.Q D.XW g = X ^ L * P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) := by
  rw [← map_ψ_genRoot_g hD g, hP, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem f_support_nonempty_g : g.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  intro hf
  apply hP0
  have h0 : genRoot D.Q D.lo D.hi g = 0 := by rw [hf, genRoot, map_zero]
  rw [h0] at hP
  have hP' : P = 0 := by
    rcases mul_eq_zero.mp hP.symm with h | h
    · exact absurd h (pow_ne_zero _ X_ne_zero)
    · exact h
  rw [hP', coeff_zero]

/-- the bottom: `ψ(P)(0) ≠ 0` -/
theorem PW_coeff_zero_g : (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).coeff 0 ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := hhom
  have hne := f_support_nonempty_g hD g hon hQ ⟨d, hd⟩ L P hP hP0
  have hw := hw_support_g hD g hon
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image g.support
    (fun c => wt D.Q (fun b => (D.lo b).toNat) c) hne
  set L₀ := wt D.Q (fun b => (D.lo b).toNat) c₀
  obtain ⟨hdvd, hcL⟩ := gRoot_bot D.Q D.lo D.hi g hw L₀ hmin
  have hL0 : (genRoot D.Q D.lo D.hi g).coeff L₀ ≠ 0 := by
    rw [hcL]
    exact tie_ne_zero D.Q g hQ D.lo L₀ _ (filter_subset _ _) ⟨c₀, mem_filter.mpr ⟨hc₀, rfl⟩⟩
      fun c hc => (mem_filter.mp hc).2
  have hcoefL : (genRoot D.Q D.lo D.hi g).coeff L = P.coeff 0 := by
    rw [hP, coeff_X_pow_mul_self]
  have hLL : L = L₀ := by
    apply le_antisymm
    · by_contra h
      push_neg at h
      apply hL0
      rw [hP]
      exact (X_pow_dvd_iff.mp (dvd_mul_right _ _)) _ h
    · by_contra h
      push_neg at h
      apply hP0
      rw [← hcoefL]
      exact (X_pow_dvd_iff.mp hdvd) _ h
  rw [coeff_map]
  show D.ψ (P.coeff 0) ≠ 0
  rw [← hcoefL, hLL, hcL, ψ_bot_g hD g hon d hd _ (filter_subset _ _), ← hcL]
  exact mul_ne_zero (by rw [Ne, MvPolynomial.C_eq_zero]; exact pow_ne_zero _ hD.ht) hL0

/-- the top: `ψ(P)` has the degree of `P` and leading coefficient `ψ(lc P) ≠ 0` -/
theorem PW_top_g : (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).natDegree = P.natDegree ∧
    (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).leadingCoeff = D.ψ P.leadingCoeff ∧ D.ψ P.leadingCoeff ≠ 0 := by
  classical
  have hne := f_support_nonempty_g hD g hon hQ hhom L P hP hP0
  have hw := hw_support_g hD g hon
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image g.support
    (fun c => wt D.Q (fun b => (D.hi b).toNat) c) hne
  set U := wt D.Q (fun b => (D.hi b).toNat) c₀
  obtain ⟨hdeg, hcU⟩ := gRoot_top D.Q D.lo D.hi g hw U hmax
  have hU0 : D.ψ ((genRoot D.Q D.lo D.hi g).coeff U) ≠ 0 := by
    rw [hcU, ψ_top_g hD g hon _ (filter_subset _ _)]
    refine tie_ne_zero' g (fun b => D.hi b - 2) _ (filter_subset _ _)
      ⟨c₀, mem_filter.mpr ⟨hc₀, rfl⟩⟩ fun c hc c' hc' hs => ?_
    have h1 := (mem_filter.mp hc).2
    have h2 := (mem_filter.mp hc').2
    simp only [wt, hs] at h1 h2
    have : D.Q * c none = D.Q * c' none := by omega
    exact Nat.eq_of_mul_eq_mul_left hQ this
  have hgU : (genRoot D.Q D.lo D.hi g).coeff U ≠ 0 := fun h => hU0 (by rw [h, map_zero])
  have hPne : P ≠ 0 := fun h => hP0 (by rw [h, coeff_zero])
  have hdegU : (genRoot D.Q D.lo D.hi g).natDegree = U :=
    le_antisymm hdeg (le_natDegree_of_ne_zero hgU)
  have hdegP : L + P.natDegree = U := by
    rw [← hdegU, hP, natDegree_mul (pow_ne_zero _ X_ne_zero) hPne, natDegree_X_pow]
  have hlcP : P.leadingCoeff = (genRoot D.Q D.lo D.hi g).coeff U := by
    rw [leadingCoeff, hP, ← hdegP, add_comm, coeff_X_pow_mul]
  have hcoef : (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).coeff P.natDegree = D.ψ P.leadingCoeff := by
    rw [coeff_map]; rfl
  have hdegW : (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).natDegree = P.natDegree := by
    apply le_antisymm natDegree_map_le
    apply le_natDegree_of_ne_zero
    rw [hcoef, hlcP]; exact hU0
  refine ⟨hdegW, ?_, by rw [hlcP]; exact hU0⟩
  rw [leadingCoeff, hdegW, hcoef]


/-- the value of `aevalQ D.Q D.XW g` at `t₀` -/
theorem FWg_eval : (aevalQ D.Q D.XW g).eval D.tc = MvPolynomial.C (MvPolynomial.eval D.pt g) := by
  have : aevalQ D.Q D.XW g = MvPolynomial.aeval D.H g := rfl
  rw [this, eval_aeval_H hD]

end SD

end Circle.Mono
