import P.QD.QPFrame
import P.QD.QPSimple

/-!
# QD/QPZeroInf — `QuarterPolesZeroInf` (`w3-norm.tex` l.139–142), unconditional

**`quarterPolesZeroInf : QuarterPolesZeroInf`**, with `K = |Δ| · C`.

A polynomial section `Y` has exponents in `[B_a, E_a + m]`, `m = ⌊εQ⌋ + C`. At a place over `T = 0` it is integral
in the frame, so `v(θ̄N) ≤ 1` (`QP.val_frame`, `m = 0`); at a place over `∞`, `T^{-m}Y` is, so `v(θ̄N) ≤ v(T)^{m|Δ|}`.
With `N · D₂ = n`, `n(T, Gᵗp) = T^{-M}P`, `D₂ = T^e B`, `B(0) ≠ 0`: the first gives `T^{e+M} ∣ P` (`QPV.dvd_of_val`),
so `g = P₁(p₀)/B` is regular at `0`; the second gives `deg P ≤ m|Δ| + deg D₂ + M` (`QPV.val_eq_pow_natDegree`), i.e.
`deg P₁ − deg B ≤ m|Δ|`. `g ≠ 0` when the leading coefficient of `P₁` does not vanish at `p₀`.
-/

open MvPolynomial Circle

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QP

open QC QC2 QD QD2 QD3 QInt

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kf" => Kzx m₁ m₂ m₃
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "FTb" => AlgebraicClosure (FT m₁ m₂ m₃)

theorem zpow_anti {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (hx0 : x ≠ 0) (hx : x ≤ 1) {a u : ℤ}
    (h : a ≤ u) : x ^ u ≤ x ^ a := by
  calc x ^ u = x ^ a * x ^ (u - a) := by rw [← zpow_add₀ hx0]; congr 1; ring
    _ ≤ x ^ a * 1 := mul_le_mul' le_rfl (zp_le hx (k := u - a) (by omega))
    _ = x ^ a := mul_one _

theorem zpow_mono' {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (hx0 : x ≠ 0) (hx : 1 ≤ x) {u b : ℤ}
    (h : u ≤ b) : x ^ u ≤ x ^ b := by
  calc x ^ u = x ^ b * x ^ (u - b) := by rw [← zpow_add₀ hx0]; congr 1; ring
    _ ≤ x ^ b * 1 := mul_le_mul' le_rfl (zp_le' hx (k := u - b) (by omega))
    _ = x ^ b := mul_one _

theorem le_of_pow_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {y : Γ} (hy : 1 < y) {a b : ℕ}
    (h : y ^ a ≤ y ^ b) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  exact absurd h (not_le.2 (pow_lt_pow_right₀ hy hlt))

theorem embC_ne_zero {g : Polynomial ℂ} (hg : g ≠ 0) : (embC g : FTb) ≠ 0 := by
  rw [embC_apply]
  exact (map_ne_zero_iff _ (QPV.emb_injective _)).2
    ((Polynomial.map_ne_zero_iff (algebraMap ℂ (Fp m₁ m₂ m₃)).injective).2 hg)

set_option maxHeartbeats 1600000 in
/-- the statement at one section and lift -/
theorem zeroInf_core (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n))
    (hd1 : ∀ s ∈ Δ, 1 ≤ ED.d s) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l) (m : ℕ)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, lo a = QBun.Bz QM Q a) (hhi : ∀ a, hi a = QBun.Ez QM Q a + m)
    (c : Idx m₁ m₂ m₃ → ℤ → R₀)
    (hU : fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q) (ι : 𝕂 →+* 𝕂) (hι : IsSubstLift Q ι)
    (hnz : ∀ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c)) ≠ 0)
    (n : 𝒜) (D₂ : Polynomial ℂ) (hD₂ : D₂ ≠ 0)
    (hn : (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) *
      polyBar (Polynomial.aeval (MvPolynomial.X none) D₂) = polyBar n) :
    ∃ c₀ : R₀, c₀ ≠ 0 ∧ ∀ p₀ : Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval p₀ c₀ ≠ 0 →
      toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂ ≠ 0 ∧
      RegAt (toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂) 0 ∧
      (((toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂).num.natDegree : ℤ) ≤
        (toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂).denom.natDegree +
          Δ.card * m) := by
  classical
  set alg := algebraMap FTT FTb with halg
  set X1 := thetaBar QM Q hgrid (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) with hX1
  have hX1ne : X1 ≠ 0 := (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 hnz)
  have hrel : X1 * embC D₂ = alg (theta0 QM.T Q n) := by
    have := congrArg (thetaBar QM Q hgrid) hn
    rw [map_mul, polyBar, polyBar, thetaBar_alg, thetaBar_alg, theta_alg, theta_alg, alg_theta0_aeval] at this
    exact this
  obtain ⟨M, P, hP⟩ := LaurentPolynomial.exists_T_pow (substX QM.T Q n)
  have hPe : embR P = X1 * embC D₂ * alg (tF (M : ℤ)) := by
    rw [hrel, embR_eq, hP, map_mul, mapP_T, map_mul, map_mul]
    rfl
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hPe
    exact mul_ne_zero (mul_ne_zero hX1ne (embC_ne_zero hD₂)) ((map_ne_zero _).2 (tF_ne_zero _)) hPe.symm
  -- `D₂ = X^e B`
  obtain ⟨B, hB, hBn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd D₂ hD₂ 0
  set e := D₂.rootMultiplicity 0 with he
  have hBξ : B.eval 0 ≠ 0 := fun h => hBn (Polynomial.dvd_iff_isRoot.2 h)
  have hB0 : B ≠ 0 := fun h => hBξ (by rw [h]; simp)
  have hmapP : (P.map (algebraMap R₀ (Fp m₁ m₂ m₃))).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R₀ (Fp m₁ m₂ m₃)) P
  -- the place over `0`
  have hdvd : ((Polynomial.X - Polynomial.C (0 : R₀)) ^ (e + M) : Polynomial R₀) ∣ P := by
    obtain ⟨V, h1, h2, h3⟩ := QPV.exists_val_at (Fp m₁ m₂ m₃) 0
    set v := V.valuation with hvdef
    have hv : ∀ c : Fp m₁ m₂ m₃, v (alg (cF c)) ≤ 1 := fun c => by rw [← emb_C]; exact h1 _
    have hXe : (Polynomial.X - Polynomial.C (0 : Fp m₁ m₂ m₃)) = Polynomial.X := by
      rw [Polynomial.C_0, sub_zero]
    set π := v (alg (tF 1)) with hπdef
    have hπ : π < 1 := by rw [hπdef, ← emb_X, ← hXe]; exact h3
    have hπ0 : π ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (tF_ne_zero 1))
    have hX1 : v X1 ≤ 1 := by
      have := val_frame QM ED Δ hd1 Q hgrid lo hi c hU ι hι _ v hv (ne_of_lt hπ) 0 (fun a => ?_)
      · rwa [zpow_zero, one_pow] at this
      · rw [neg_zero, zpow_zero, one_mul]
        refine le_max_of_le_left (val_field_le QM Q hgrid lo hi c _ v hv a _ fun u hu => ?_)
        exact zpow_anti hπ0 hπ.le (by rw [← hlo a]; exact (Finset.mem_Icc.1 hu).1)
    have hembX : (embC (Polynomial.X - Polynomial.C (0 : ℂ)) : FTb) = alg (tF 1) := by
      rw [embC_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_zero, hXe, emb_X]
    have hunitB : v (embC B) = 1 := by
      rw [embC_apply]
      refine h2 _ ?_
      have := embC_eval_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) B hBξ
      rwa [map_zero] at this
    have hwtM : v (alg (tF (M : ℤ))) = π ^ M := by
      rw [← tF_zpow, map_zpow₀, map_zpow₀, zpow_natCast]
    have hvP : v (embR P) = v X1 * π ^ e * π ^ M := by
      rw [hPe, hB, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hembX, hunitB, hwtM, mul_one]
    have hval : v (QPV.emb (Fp m₁ m₂ m₃) (P.map (algebraMap R₀ (Fp m₁ m₂ m₃)))) ≤
        v (QPV.emb (Fp m₁ m₂ m₃) (Polynomial.X - Polynomial.C 0)) ^ (e + M) := by
      rw [hXe, emb_X, ← embR_apply P, hvP, pow_add, mul_assoc]
      calc v X1 * (π ^ e * π ^ M) ≤ 1 * (π ^ e * π ^ M) := mul_le_mul' hX1 le_rfl
        _ = π ^ e * π ^ M := one_mul _
    have hne0 : QPV.emb (Fp m₁ m₂ m₃) (Polynomial.X - Polynomial.C 0) ≠ 0 :=
      (map_ne_zero_iff _ (QPV.emb_injective _)).2 (Polynomial.X_sub_C_ne_zero 0)
    have hd := QPV.dvd_of_val v (QPV.emb (Fp m₁ m₂ m₃)) 0 h2 h3 hne0 (e + M) _ hval
    refine (Polynomial.map_dvd_map (algebraMap R₀ (Fp m₁ m₂ m₃)) (IsFractionRing.injective R₀ (Fp m₁ m₂ m₃))
      ((Polynomial.monic_X_sub_C _).pow _)).1 ?_
    have hmap : ((Polynomial.X - Polynomial.C (0 : R₀)) ^ (e + M) : Polynomial R₀).map
        (algebraMap R₀ (Fp m₁ m₂ m₃)) = (Polynomial.X - Polynomial.C 0) ^ (e + M) := by
      rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_zero]
    rw [hmap]
    exact hd
  obtain ⟨P₁, hP₁⟩ := hdvd
  have hP₁0 : P₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hP₁; exact hP0 hP₁
  have hdegP : P.natDegree = (e + M) + P₁.natDegree := by
    rw [hP₁, Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 0)) hP₁0,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hdegD : D₂.natDegree = e + B.natDegree := by
    rw [hB, Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 0)) hB0,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  -- the place over `∞`
  have hdeg : P₁.natDegree ≤ m * Δ.card + B.natDegree := by
    obtain ⟨W, k1, k2⟩ := QPV.exists_val_inf (Fp m₁ m₂ m₃)
    set v := W.valuation with hvdef
    have hv : ∀ c : Fp m₁ m₂ m₃, v (alg (cF c)) ≤ 1 := fun c => by rw [← emb_C]; exact k1 _
    set y := v (alg (tF 1)) with hydef
    have hy : 1 < y := by rw [hydef, ← emb_X]; exact k2
    have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (tF_ne_zero 1))
    have hX1 : v X1 ≤ y ^ (m * Δ.card) := by
      have := val_frame QM ED Δ hd1 Q hgrid lo hi c hU ι hι _ v hv (ne_of_gt hy) (m : ℤ) (fun a => ?_)
      · rwa [zpow_natCast, ← pow_mul] at this
      · refine le_max_of_le_right ?_
        have h1 : v (alg (theta QM Q hgrid (fieldXRange QM.T Q lo hi c a))) ≤ y ^ (hi a) :=
          val_field_le QM Q hgrid lo hi c _ v hv a _ fun u hu =>
            zpow_mono' hy0 hy.le (Finset.mem_Icc.1 hu).2
        calc y ^ (-(m : ℤ)) * v (alg (theta QM Q hgrid (fieldXRange QM.T Q lo hi c a)))
            ≤ y ^ (-(m : ℤ)) * y ^ (hi a) := mul_le_mul' le_rfl h1
          _ = y ^ QBun.Ez QM Q a := by
            rw [← zpow_add₀ hy0, hhi a]; congr 1; ring
    have hk2 : 1 < v (QPV.emb (Fp m₁ m₂ m₃) Polynomial.X) := k2
    have hvF : ∀ F : Polynomial (Fp m₁ m₂ m₃), F ≠ 0 → v (QPV.emb (Fp m₁ m₂ m₃) F) = y ^ F.natDegree := by
      intro F hF
      rw [QPV.val_eq_pow_natDegree v (QPV.emb (Fp m₁ m₂ m₃)) k1 hk2 F hF, emb_X]
    have hvP : v (embR P) = y ^ P.natDegree := by
      rw [embR_apply, hvF _ ((Polynomial.map_ne_zero_iff (IsFractionRing.injective R₀ (Fp m₁ m₂ m₃))).2 hP0),
        hmapP]
    have hvD : v (embC D₂) = y ^ D₂.natDegree := by
      rw [embC_apply, hvF _ ((Polynomial.map_ne_zero_iff (algebraMap ℂ (Fp m₁ m₂ m₃)).injective).2 hD₂),
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℂ (Fp m₁ m₂ m₃)).injective]
    have hwtM : v (alg (tF (M : ℤ))) = y ^ M := by
      rw [← tF_zpow, map_zpow₀, map_zpow₀, zpow_natCast]
    have hle : y ^ P.natDegree ≤ y ^ (m * Δ.card + D₂.natDegree + M) := by
      rw [← hvP, hPe, map_mul, map_mul, hvD, hwtM, pow_add, pow_add]
      exact mul_le_mul' (mul_le_mul' hX1 le_rfl) le_rfl
    have := le_of_pow_le hy hle
    omega
  refine ⟨P₁.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hP₁0, fun p₀ hp₀ => ?_⟩
  set A := algebraMap (Polynomial ℂ) (RatFunc ℂ) with hA
  set S := toRat (specP p₀ (substX QM.T Q n)) with hS
  set P₁₀ := P₁.map (MvPolynomial.eval p₀) with hP₁₀
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hAX : A (Polynomial.X - Polynomial.C 0) = RatFunc.X := by
    rw [Polynomial.C_0, sub_zero, hA, RatFunc.algebraMap_X]
  have hSx : S * RatFunc.X ^ M = RatFunc.X ^ (e + M) * A P₁₀ := by
    have h := congrArg (fun F => toRat (specP p₀ F)) hP
    simp only [map_mul, specP_toLaurent, toRat_toLaurent, specP_T, toRat_T, zpow_natCast] at h
    rw [hS, ← h, hP₁, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, map_zero, RingHom.map_mul, RingHom.map_pow, hAX]
  have hSe : S = RatFunc.X ^ e * A P₁₀ := by
    refine mul_right_cancel₀ (pow_ne_zero M hx0) ?_
    rw [hSx, pow_add]; ring
  have hD : A D₂ = RatFunc.X ^ e * A B := by
    rw [hB, RingHom.map_mul, RingHom.map_pow, hAX]
  have hAB : A B ≠ 0 := RatFunc.algebraMap_ne_zero hB0
  have hg : S / A D₂ = A P₁₀ / A B := by
    rw [hSe, hD, mul_div_mul_left _ _ (pow_ne_zero e hx0)]
  have hP₁₀ne : P₁₀ ≠ 0 := by
    intro h0
    have := congrArg (fun q : Polynomial ℂ => q.coeff P₁.natDegree) h0
    simp only [hP₁₀, Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact hp₀ this
  have hAP : A P₁₀ ≠ 0 := RatFunc.algebraMap_ne_zero hP₁₀ne
  rw [hg]
  refine ⟨div_ne_zero hAP hAB, ⟨P₁₀, B, hBξ, rfl⟩, ?_⟩
  have hint : (A P₁₀ / A B).intDegree = (P₁₀.natDegree : ℤ) - B.natDegree := by
    rw [div_eq_mul_inv, RatFunc.intDegree_mul hAP (inv_ne_zero hAB), RatFunc.intDegree_inv,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    ring
  have hint' : (A P₁₀ / A B).intDegree =
      ((A P₁₀ / A B).num.natDegree : ℤ) - (A P₁₀ / A B).denom.natDegree := rfl
  have hle : P₁₀.natDegree ≤ P₁.natDegree := Polynomial.natDegree_map_le
  have hcomm : (Δ.card : ℤ) * m = ((m * Δ.card : ℕ) : ℤ) := by push_cast; ring
  rw [hcomm]
  omega

/-- **`QuarterPolesZeroInf`** -/
theorem quarterPolesZeroInf : QuarterPolesZeroInf := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ ε hε C
  refine ⟨Δ.card * C, ?_⟩
  intro Q _ hgrid lo hi c hc hU ι hι hnz n D₂ hD₂ hn
  have hfl : (0 : ℤ) ≤ ⌊ε * Q⌋ := Int.floor_nonneg.2 (by positivity)
  obtain ⟨c₀, hc₀, H⟩ := zeroInf_core QM ED Δ (fun s hs => (hΔ.2.1 s hs).ge) Q hgrid (⌊ε * Q⌋.toNat + C) lo hi
    (fun a => rfl) (fun a => by
      show ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C = ⌊(Q : ℝ) * QM.T.endOf a⌋ + ((⌊ε * Q⌋.toNat + C : ℕ) : ℤ)
      push_cast
      rw [Int.toNat_of_nonneg hfl]; ring) c hU ι hι hnz n D₂ hD₂ hn
  refine ⟨c₀, hc₀, fun p₀ hp₀ => ?_⟩
  obtain ⟨g0, greg, gdeg⟩ := H p₀ hp₀
  refine ⟨g0, greg, ?_⟩
  have h1 : ((⌊ε * Q⌋.toNat : ℕ) : ℝ) ≤ ε * Q := by
    have : ((⌊ε * Q⌋.toNat : ℕ) : ℤ) = ⌊ε * Q⌋ := Int.toNat_of_nonneg hfl
    calc ((⌊ε * Q⌋.toNat : ℕ) : ℝ) = (((⌊ε * Q⌋.toNat : ℕ) : ℤ) : ℝ) := by push_cast; rfl
      _ = ((⌊ε * Q⌋ : ℤ) : ℝ) := by rw [this]
      _ ≤ ε * Q := Int.floor_le _
  have h2 := (Int.cast_le (R := ℝ)).2 gdeg
  push_cast at h2 ⊢
  have h3 : (0 : ℝ) ≤ Δ.card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

end Circle.QP

