import P.Mono.SimpleDeriv

/-!
# Mono/SimpleShape — `ψ(f(T^Q, X(T))) = F_W = T^L (T − t₀)^2 R` with `R(0) ≠ 0`, `R(t₀) ≠ 0`, and the
leading coefficient survives `ψ`

For `genRoot Q lo hi f = T^L P` (`P(0) ≠ 0`): `P_W := ψ(P)` has `P_W(0) = t₀^{2d} P(0) ≠ 0` (the lowest digits
are rescaled by `t₀^2`, `f` is homogeneous of degree `d` in `x`) and the same degree as `P`, with
`lc(P_W) = ψ(lc P) ≠ 0` (the top digits are renamed `hi ↦ hi − 2`); `P_W = (T − t₀)^2 R`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

namespace SD

variable {D : SD m₁ m₂ m₃} (hD : D.Good)
include hD

theorem map_ψ_genRoot : (genRoot D.Q D.lo D.hi D.f).map D.ψ = D.FW := by
  rw [genRoot_eq_aevalQ, ← coe_mapRingHom, map_aevalQ _ (by simp) (by simp)]
  rw [FW]
  congr 1
  funext b
  rw [coe_mapRingHom, map_ψ_genX hD]

theorem ψ_X_lo (b : Idx m₁ m₂ m₃) (hb : listOf b = D.l) :
    D.ψ (MvPolynomial.X (b, D.lo b)) = MvPolynomial.C (D.t₀ ^ 2) * MvPolynomial.X (b, D.lo b) := by
  have := hD.hwin b hb
  simp only [ψ, MvPolynomial.aeval_X]
  rw [if_pos ⟨hb, by rw [mem_Icc]; omega⟩, coeff_XW_lo hD b hb]

theorem ψ_X_hi (b : Idx m₁ m₂ m₃) (hb : listOf b = D.l) :
    D.ψ (MvPolynomial.X (b, D.hi b)) = MvPolynomial.X (b, D.hi b - 2) := by
  have := hD.hwin b hb
  simp only [ψ, MvPolynomial.aeval_X]
  rw [if_pos ⟨hb, by rw [mem_Icc]; omega⟩, coeff_XW_hi hD b hb]

variable (hon : OnlyList D.l D.f)
include hon

theorem hw_support : ∀ c ∈ D.f.support, ∀ b, c (some b) ≠ 0 → 0 ≤ D.lo b ∧ D.lo b ≤ D.hi b := by
  intro c hc b hb
  have := hD.hwin b (hon c hc b hb)
  omega

/-- the bottom coefficient under `ψ` -/
theorem ψ_bot (d : ℕ) (hd : ∀ c ∈ D.f.support, ∑ b : Idx m₁ m₂ m₃, c (some b) = d)
    (A : Finset (ZX m₁ m₂ m₃ →₀ ℕ)) (hA : A ⊆ D.f.support) :
    D.ψ (∑ c ∈ A, MvPolynomial.C (D.f.coeff c) *
        ∏ b : Idx m₁ m₂ m₃, (MvPolynomial.X (b, D.lo b) : Rξ m₁ m₂ m₃) ^ c (some b)) =
      MvPolynomial.C (D.t₀ ^ (2 * d)) * ∑ c ∈ A, MvPolynomial.C (D.f.coeff c) *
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
theorem ψ_top (A : Finset (ZX m₁ m₂ m₃ →₀ ℕ)) (hA : A ⊆ D.f.support) :
    D.ψ (∑ c ∈ A, MvPolynomial.C (D.f.coeff c) *
        ∏ b : Idx m₁ m₂ m₃, (MvPolynomial.X (b, D.hi b) : Rξ m₁ m₂ m₃) ^ c (some b)) =
      ∑ c ∈ A, MvPolynomial.C (D.f.coeff c) *
        ∏ b : Idx m₁ m₂ m₃, (MvPolynomial.X (b, D.hi b - 2) : Rξ m₁ m₂ m₃) ^ c (some b) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [map_mul, MvPolynomial.algHom_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases h0 : c (some b) = 0
  · simp [h0]
  · rw [map_pow, ψ_X_hi hD b (hon c (hA hc) b h0)]

variable (hQ : 0 < D.Q) (hhom : HomogX D.f) (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X])
  (hP : genRoot D.Q D.lo D.hi D.f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0)
include hQ hhom hP hP0

theorem FW_eq_mul : D.FW = X ^ L * P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) := by
  rw [← map_ψ_genRoot hD, hP, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem f_support_nonempty : D.f.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  intro hf
  apply hP0
  have h0 : genRoot D.Q D.lo D.hi D.f = 0 := by rw [hf, genRoot, map_zero]
  rw [h0] at hP
  have hP' : P = 0 := by
    rcases mul_eq_zero.mp hP.symm with h | h
    · exact absurd h (pow_ne_zero _ X_ne_zero)
    · exact h
  rw [hP', coeff_zero]

/-- the bottom: `ψ(P)(0) ≠ 0` -/
theorem PW_coeff_zero : (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).coeff 0 ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := hhom
  have hne := f_support_nonempty hD hon hQ ⟨d, hd⟩ L P hP hP0
  have hw := hw_support hD hon
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image D.f.support
    (fun c => wt D.Q (fun b => (D.lo b).toNat) c) hne
  set L₀ := wt D.Q (fun b => (D.lo b).toNat) c₀
  obtain ⟨hdvd, hcL⟩ := gRoot_bot D.Q D.lo D.hi D.f hw L₀ hmin
  have hL0 : (genRoot D.Q D.lo D.hi D.f).coeff L₀ ≠ 0 := by
    rw [hcL]
    exact tie_ne_zero D.Q D.f hQ D.lo L₀ _ (filter_subset _ _) ⟨c₀, mem_filter.mpr ⟨hc₀, rfl⟩⟩
      fun c hc => (mem_filter.mp hc).2
  have hcoefL : (genRoot D.Q D.lo D.hi D.f).coeff L = P.coeff 0 := by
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
  rw [← hcoefL, hLL, hcL, ψ_bot hD hon d hd _ (filter_subset _ _), ← hcL]
  exact mul_ne_zero (by rw [Ne, MvPolynomial.C_eq_zero]; exact pow_ne_zero _ hD.ht) hL0

/-- the top: `ψ(P)` has the degree of `P` and leading coefficient `ψ(lc P) ≠ 0` -/
theorem PW_top : (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).natDegree = P.natDegree ∧
    (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).leadingCoeff = D.ψ P.leadingCoeff ∧ D.ψ P.leadingCoeff ≠ 0 := by
  classical
  have hne := f_support_nonempty hD hon hQ hhom L P hP hP0
  have hw := hw_support hD hon
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image D.f.support
    (fun c => wt D.Q (fun b => (D.hi b).toNat) c) hne
  set U := wt D.Q (fun b => (D.hi b).toNat) c₀
  obtain ⟨hdeg, hcU⟩ := gRoot_top D.Q D.lo D.hi D.f hw U hmax
  have hU0 : D.ψ ((genRoot D.Q D.lo D.hi D.f).coeff U) ≠ 0 := by
    rw [hcU, ψ_top hD hon _ (filter_subset _ _)]
    refine tie_ne_zero' D.f (fun b => D.hi b - 2) _ (filter_subset _ _)
      ⟨c₀, mem_filter.mpr ⟨hc₀, rfl⟩⟩ fun c hc c' hc' hs => ?_
    have h1 := (mem_filter.mp hc).2
    have h2 := (mem_filter.mp hc').2
    simp only [wt, hs] at h1 h2
    have : D.Q * c none = D.Q * c' none := by omega
    exact Nat.eq_of_mul_eq_mul_left hQ this
  have hgU : (genRoot D.Q D.lo D.hi D.f).coeff U ≠ 0 := fun h => hU0 (by rw [h, map_zero])
  have hPne : P ≠ 0 := fun h => hP0 (by rw [h, coeff_zero])
  have hdegU : (genRoot D.Q D.lo D.hi D.f).natDegree = U :=
    le_antisymm hdeg (le_natDegree_of_ne_zero hgU)
  have hdegP : L + P.natDegree = U := by
    rw [← hdegU, hP, natDegree_mul (pow_ne_zero _ X_ne_zero) hPne, natDegree_X_pow]
  have hlcP : P.leadingCoeff = (genRoot D.Q D.lo D.hi D.f).coeff U := by
    rw [leadingCoeff, hP, ← hdegP, add_comm, coeff_X_pow_mul]
  have hcoef : (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).coeff P.natDegree = D.ψ P.leadingCoeff := by
    rw [coeff_map]; rfl
  have hdegW : (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).natDegree = P.natDegree := by
    apply le_antisymm natDegree_map_le
    apply le_natDegree_of_ne_zero
    rw [hcoef, hlcP]; exact hU0
  refine ⟨hdegW, ?_, by rw [hlcP]; exact hU0⟩
  rw [leadingCoeff, hdegW, hcoef]

/-- the double root at `t₀`: `ψ(P) = (T − t₀)^2 R`, `R(0) ≠ 0`, `R(t₀) ≠ 0` -/
theorem PW_factor : ∃ R : (Rξ m₁ m₂ m₃)[X], P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) = D.Tt ^ 2 * R ∧ R.coeff 0 ≠ 0 ∧
    R.eval D.tc ≠ 0 := by
  have hFW := FW_eq_mul hD hon hQ hhom L P hP hP0
  have hprime : Prime D.Tt := prime_X_sub_C _
  have hnX : ¬ D.Tt ∣ X ^ L := by
    rw [dvd_iff_isRoot, IsRoot, eval_pow, eval_X]
    exact pow_ne_zero _ (by rw [Ne, MvPolynomial.C_eq_zero]; exact hD.ht)
  -- `T − t₀` divides `F_W` twice
  obtain ⟨G₁, hG₁⟩ := dvd_iff_isRoot.mpr (FW_eval hD)
  have hG₁0 : G₁.eval D.tc = 0 := by
    have := FW_deriv_eval hD
    rw [hG₁, derivative_mul] at this
    simpa using this
  obtain ⟨G, hG⟩ := dvd_iff_isRoot.mpr hG₁0
  have hFG : D.FW = D.Tt ^ 2 * G := by rw [hG₁, hG]; ring
  have hG0 : G.eval D.tc ≠ 0 := by
    have := FW_deriv2_ne_zero hD
    rw [hFG, eval_deriv2_Tt_sq_mul] at this
    exact fun h => this (by rw [h, mul_zero])
  -- move the factors to `ψ(P)`
  have h1 : D.Tt ∣ P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) := by
    have : D.Tt ∣ X ^ L * P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) := ⟨D.Tt * G, by rw [← hFW, hFG]; ring⟩
    exact (hprime.dvd_or_dvd this).resolve_left hnX
  obtain ⟨P₁, hP₁⟩ := h1
  have h2 : D.Tt ∣ P₁ := by
    have e : D.Tt * (X ^ L * P₁) = D.Tt * (D.Tt * G) := by
      rw [← mul_assoc, mul_comm D.Tt, mul_assoc, ← hP₁, ← hFW, hFG]; ring
    have := mul_left_cancel₀ hprime.ne_zero e
    have : D.Tt ∣ X ^ L * P₁ := ⟨G, this⟩
    exact (hprime.dvd_or_dvd this).resolve_left hnX
  obtain ⟨R, hR⟩ := h2
  have hPR : P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) = D.Tt ^ 2 * R := by rw [hP₁, hR]; ring
  refine ⟨R, hPR, ?_, ?_⟩
  · have := PW_coeff_zero hD hon hQ hhom L P hP hP0
    rw [hPR, mul_coeff_zero, coeff_Tt_sq_zero] at this
    exact fun h => this (by rw [h, mul_zero])
  · have e : D.Tt ^ 2 * (X ^ L * R) = D.Tt ^ 2 * G := by rw [← hFG, hFW, hPR]; ring
    have := mul_left_cancel₀ (pow_ne_zero 2 hprime.ne_zero) e
    intro h
    apply hG0
    rw [← this, eval_mul, h, mul_zero]

end SD

end Circle.Mono
