import P.QD.QPLocal
import P.QD.QPVal

/-!
# QD/QPSimple — `QuarterPolesSimple` (`w3-norm.tex` l.143–145, `lem:w3-polar` (c))

**`quarterPolesSimple_of : QuarterPolarExists → QuarterPolarB → QuarterPolesSimple`** (the two hypotheses are
`lem:w3-polar` (a), (b), proved as `S3.QP.quarterPolarExists`, `S3.QP.quarterPolarB`).

Take a valuation ring `V` of `FT̄` over the point `ξ = ζ^k` (`QPV.exists_val_at`). By `QP.val_simple`,
`v((T^Q − 1) θ̄N) ≤ 1`. With `N · D₂(T) = n`, `n(T, Gᵗp) = T^{-M} P`, `P ∈ ℂ[p][T]`, `D₂ = (T − ξ)^e B`, `B(ξ) ≠ 0` and
`T^Q − 1 = (T − ξ) U`, `U(ξ) ≠ 0`: `v(P) ≤ v(T − ξ)^{e−1}`, so `(T − ξ)^{e−1} ∣ P` in `ℂ[p][T]` (`QPV.dvd_of_val`),
and the specialization at any `p₀` has at most a simple pole at `ξ`.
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

/-- `ℂ[X] → FT̄` -/
def embC : Polynomial ℂ →+* FTb :=
  (QPV.emb (Fp m₁ m₂ m₃)).comp (Polynomial.mapRingHom (algebraMap ℂ (Fp m₁ m₂ m₃)))

/-- `ℂ[p][X] → FT̄` -/
def embR : Polynomial R₀ →+* FTb :=
  (QPV.emb (Fp m₁ m₂ m₃)).comp (Polynomial.mapRingHom (algebraMap R₀ (Fp m₁ m₂ m₃)))

theorem embC_apply (g : Polynomial ℂ) :
    (embC g : FTb) = QPV.emb (Fp m₁ m₂ m₃) (g.map (algebraMap ℂ (Fp m₁ m₂ m₃))) := by
  rw [embC, RingHom.comp_apply, Polynomial.coe_mapRingHom]

theorem embR_apply (P : Polynomial R₀) :
    (embR P : FTb) = QPV.emb (Fp m₁ m₂ m₃) (P.map (algebraMap R₀ (Fp m₁ m₂ m₃))) := by
  rw [embR, RingHom.comp_apply, Polynomial.coe_mapRingHom]

theorem emb_C (c : Fp m₁ m₂ m₃) : QPV.emb (Fp m₁ m₂ m₃) (Polynomial.C c) = algebraMap FTT FTb (cF c) := by
  simp [QPV.emb, cF]

theorem emb_X : QPV.emb (Fp m₁ m₂ m₃) Polynomial.X = algebraMap FTT FTb (tF 1) := by
  simp [QPV.emb, tF]

theorem theta0_C (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : ℂ) :
    theta0 T Q (algebraMap ℂ 𝒜 c) = cF (algebraMap ℂ (Fp m₁ m₂ m₃) c) := by
  rw [theta0_apply, AlgHom.commutes]
  show algebraMap Lp FTT (mapP (LaurentPolynomial.C (MvPolynomial.C c : R₀))) = _
  rw [mapP_C]
  rfl

theorem theta0_none (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : theta0 T Q (X none) = tF 1 := by
  rw [theta0_apply]
  have : substX T Q (X none : 𝒜) = LaurentPolynomial.T 1 := by simp [substX]
  rw [this, mapP_T]
  rfl

theorem alg_theta0_aeval (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (g : Polynomial ℂ) :
    algebraMap FTT FTb (theta0 T Q (Polynomial.aeval (X none : 𝒜) g)) = embC g := by
  have : ((algebraMap FTT FTb).comp ((theta0 T Q).comp (Polynomial.aeval (X none : 𝒜)).toRingHom)) =
      embC (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, embC,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [theta0_C, emb_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, embC,
        Polynomial.coe_mapRingHom, Polynomial.map_X]
      rw [theta0_none, emb_X]
  exact congrArg (fun φ => φ g) this

theorem mapP_toLaurent (P : Polynomial R₀) :
    mapP (Polynomial.toLaurent P) = Polynomial.toLaurent (P.map (algebraMap R₀ (Fp m₁ m₂ m₃))) := by
  have : (mapP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp (Polynomial.toLaurent : Polynomial R₀ →+* _) =
      (Polynomial.toLaurent : Polynomial (Fp m₁ m₂ m₃) →+* _).comp
        (Polynomial.mapRingHom (algebraMap R₀ (Fp m₁ m₂ m₃))) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.toLaurent_C, mapP_C]
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.toLaurent_X, mapP_T]
  exact congrArg (fun φ => φ P) this

theorem specP_toLaurent (p₀ : Idx m₁ m₂ m₃ → ℂ) (P : Polynomial R₀) :
    specP p₀ (Polynomial.toLaurent P) = Polynomial.toLaurent (P.map (MvPolynomial.eval p₀)) := by
  have : (specP p₀).comp (Polynomial.toLaurent : Polynomial R₀ →+* _) =
      (Polynomial.toLaurent : Polynomial ℂ →+* _).comp (Polynomial.mapRingHom (MvPolynomial.eval p₀)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.toLaurent_C, specP_C]
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.toLaurent_X, specP_T]
  exact congrArg (fun φ => φ P) this

theorem embR_eq (P : Polynomial R₀) :
    embR P = algebraMap FTT FTb (algebraMap Lp FTT (mapP (Polynomial.toLaurent P))) := by
  rw [mapP_toLaurent, embR_apply]; rfl

theorem embC_eval_ne {ξ : ℂ} (g : Polynomial ℂ) (hg : g.eval ξ ≠ 0) :
    (g.map (algebraMap ℂ (Fp m₁ m₂ m₃))).eval (algebraMap ℂ (Fp m₁ m₂ m₃) ξ) ≠ 0 := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  exact (map_ne_zero _).2 hg

set_option maxHeartbeats 1600000 in
/-- the statement at one section, lift and point -/
theorem simple_core (hE : QuarterPolarExists) (hb : QuarterPolarB)
    (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n))
    (hΔ : IsQuarterActive QM S3 ED Δ) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → R₀)
    (hU : fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q) (ι : 𝕂 →+* 𝕂) (hι : IsSubstLift Q ι)
    (n : 𝒜) (D₂ : Polynomial ℂ) (hD₂ : D₂ ≠ 0)
    (hn : (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) *
      polyBar (Polynomial.aeval (MvPolynomial.X none) D₂) = polyBar n)
    (p₀ : Idx m₁ m₂ m₃ → ℂ) (k : ℕ) :
    RegAt (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C (zeta Q ^ k)) *
      (toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂)) (zeta Q ^ k) := by
  classical
  set ξ : ℂ := zeta Q ^ k with hξ
  have hξ0 : ξ ≠ 0 := zeta_pow_ne_zero Q k
  have hξQ : ξ ^ Q = 1 := by
    rw [hξ, ← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_zeta Q).pow_eq_one, one_pow]
  set a : Fp m₁ m₂ m₃ := algebraMap ℂ (Fp m₁ m₂ m₃) ξ with ha
  have ha0 : a ≠ 0 := (map_ne_zero _).2 hξ0
  obtain ⟨V, h1, h2, h3⟩ := QPV.exists_val_at (Fp m₁ m₂ m₃) a
  set v := V.valuation with hvdef
  set alg := algebraMap FTT FTb with halg
  have hv : ∀ c : Fp m₁ m₂ m₃, v (alg (cF c)) ≤ 1 := fun c => by rw [← emb_C]; exact h1 _
  have hT : v (alg (tF 1)) = 1 := by
    rw [← emb_X]; exact h2 _ (by simpa using ha0)
  have hd1 : ∀ s ∈ Δ, 1 ≤ ED.d s := fun s hs => (hΔ.2.1 s hs).ge
  have main := val_simple hE hb QM S3 ED Δ hd1 Q hgrid lo hi c hU ι hι _ v hv hT
  set X1 := thetaBar QM Q hgrid (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) with hX1
  -- the relation `N · D₂ = n` in `FT̄`
  have hrel : X1 * embC D₂ = alg (theta0 QM.T Q n) := by
    have := congrArg (thetaBar QM Q hgrid) hn
    rw [map_mul, polyBar, polyBar, thetaBar_alg, thetaBar_alg, theta_alg, theta_alg, alg_theta0_aeval] at this
    exact this
  obtain ⟨M, P, hP⟩ := LaurentPolynomial.exists_T_pow (substX QM.T Q n)
  have hwtM : v (alg (tF (M : ℤ))) = 1 := by
    rw [← tF_zpow, map_zpow₀, map_zpow₀, hT, one_zpow]
  have hPe : embR P = alg (theta0 QM.T Q n) * alg (tF (M : ℤ)) := by
    rw [embR_eq, hP, map_mul, mapP_T, map_mul, map_mul]
    rfl
  -- `X^Q − 1 = (X − ξ) U`, `U(ξ) ≠ 0`
  obtain ⟨U, hU1⟩ : (Polynomial.X - Polynomial.C ξ) ∣ (Polynomial.X ^ Q - 1 : Polynomial ℂ) :=
    Polynomial.dvd_iff_isRoot.2 (by simp [hξQ])
  have hUξ : U.eval ξ ≠ 0 := by
    have hder : Polynomial.derivative (Polynomial.X ^ Q - 1 : Polynomial ℂ) =
        Polynomial.derivative ((Polynomial.X - Polynomial.C ξ) * U) := congrArg _ hU1
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul] at hder
    have h := congrArg (Polynomial.eval ξ) hder
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_sub, sub_self, zero_mul, add_zero] at h
    intro h0
    rw [h0] at h
    exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne Q)) (pow_ne_zero _ hξ0) h
  have hunit : ∀ g : Polynomial ℂ, g.eval ξ ≠ 0 → v (embC g) = 1 := fun g hg => by
    rw [embC_apply]; exact h2 _ (embC_eval_ne g hg)
  set π := v (embC (Polynomial.X - Polynomial.C ξ)) with hπdef
  have hembX : (embC (Polynomial.X - Polynomial.C ξ) : FTb) =
      QPV.emb (Fp m₁ m₂ m₃) (Polynomial.X - Polynomial.C a) := by
    rw [embC_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hπ : π < 1 := by rw [hπdef, hembX]; exact h3
  have hne0 : QPV.emb (Fp m₁ m₂ m₃) (Polynomial.X - Polynomial.C a) ≠ 0 :=
    (map_ne_zero_iff _ (QPV.emb_injective _)).2 (Polynomial.X_sub_C_ne_zero a)
  have hQ1 : alg (tF (Q : ℤ) - 1) = embC (Polynomial.X ^ Q - 1 : Polynomial ℂ) := by
    have hX : (embC (Polynomial.X : Polynomial ℂ) : FTb) = alg (tF 1) := by
      rw [embC_apply, Polynomial.map_X, emb_X]
    calc alg (tF (Q : ℤ) - 1) = alg (tF 1 ^ Q - 1) := by rw [← tF_zpow (Q : ℤ), zpow_natCast]
      _ = alg (tF 1) ^ Q - 1 := by rw [map_sub, map_pow, map_one]
      _ = embC (Polynomial.X : Polynomial ℂ) ^ Q - 1 := by rw [hX]
      _ = embC (Polynomial.X ^ Q - 1 : Polynomial ℂ) := by rw [map_sub, map_pow, map_one]
  have hm : π * v X1 ≤ 1 := by
    rw [hQ1, hU1, map_mul, map_mul, map_mul, hunit U hUξ, mul_one] at main
    exact main
  -- `D₂ = (X − ξ)^e B`
  obtain ⟨B, hB, hBn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd D₂ hD₂ ξ
  set e := D₂.rootMultiplicity ξ with he
  have hBξ : B.eval ξ ≠ 0 := fun h => hBn (Polynomial.dvd_iff_isRoot.2 h)
  have hvP : v (embR P) = v X1 * π ^ e := by
    rw [hPe, ← hrel, hB, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hunit B hBξ, hwtM, mul_one, mul_one]
  have hval : v (QPV.emb (Fp m₁ m₂ m₃) (P.map (algebraMap R₀ (Fp m₁ m₂ m₃)))) ≤
      v (QPV.emb (Fp m₁ m₂ m₃) (Polynomial.X - Polynomial.C a)) ^ (e - 1) := by
    rw [← hembX, ← embR_apply P]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · rw [h0, pow_zero, embR_apply]; exact h1 _
    · rw [hvP]
      obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [he', Nat.add_sub_cancel, pow_succ]
      calc v X1 * (π ^ e' * π) = π ^ e' * (π * v X1) := by rw [mul_comm (v X1), mul_assoc]
        _ ≤ π ^ e' * 1 := mul_le_mul' le_rfl hm
        _ = π ^ e' := mul_one _
  have hdvd := QPV.dvd_of_val v (QPV.emb (Fp m₁ m₂ m₃)) a h2 h3 hne0 (e - 1) _ hval
  have hdvd' : ((Polynomial.X - Polynomial.C (MvPolynomial.C ξ : R₀)) ^ (e - 1) : Polynomial R₀) ∣ P := by
    refine (Polynomial.map_dvd_map (algebraMap R₀ (Fp m₁ m₂ m₃)) (IsFractionRing.injective R₀ (Fp m₁ m₂ m₃))
      ((Polynomial.monic_X_sub_C _).pow _)).1 ?_
    have : (algebraMap R₀ (Fp m₁ m₂ m₃)) (MvPolynomial.C ξ) = a := by
      rw [ha, IsScalarTower.algebraMap_apply ℂ R₀ (Fp m₁ m₂ m₃)]; rfl
    have hmap : ((Polynomial.X - Polynomial.C (MvPolynomial.C ξ : R₀)) ^ (e - 1) : Polynomial R₀).map
        (algebraMap R₀ (Fp m₁ m₂ m₃)) = (Polynomial.X - Polynomial.C a) ^ (e - 1) := by
      rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, this]
    rw [hmap]
    exact hdvd
  obtain ⟨P₁, hP₁⟩ := hdvd'
  -- the specialization
  set A := algebraMap (Polynomial ℂ) (RatFunc ℂ) with hA
  set S := toRat (specP p₀ (substX QM.T Q n)) with hS
  have hSx : S * RatFunc.X ^ M = A ((Polynomial.X - Polynomial.C ξ) ^ (e - 1) * P₁.map (MvPolynomial.eval p₀)) := by
    have h := congrArg (fun F => toRat (specP p₀ F)) hP
    simp only [map_mul, specP_toLaurent, toRat_toLaurent, specP_T, toRat_T, zpow_natCast] at h
    rw [hS, ← h, hP₁, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, MvPolynomial.eval_C]
  set r := e - 1 + 1 - e with hr
  have hre : e - 1 + 1 = r + e := by omega
  refine ⟨(Polynomial.X - Polynomial.C ξ) ^ r * P₁.map (MvPolynomial.eval p₀), Polynomial.X ^ M * B, ?_, ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero _ hξ0) hBξ
  · set t := A (Polynomial.X - Polynomial.C ξ) with ht
    have ht0 : t ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero ξ)
    have hb0 : A B ≠ 0 := RatFunc.algebraMap_ne_zero (fun h => hBξ (by rw [h]; simp))
    have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
    have hSx' : S * RatFunc.X ^ M = t ^ (e - 1) * A (P₁.map (MvPolynomial.eval p₀)) := by
      rw [hSx, RingHom.map_mul, RingHom.map_pow A (Polynomial.X - Polynomial.C ξ) (e - 1)]
    have hD : A D₂ = t ^ e * A B := by
      rw [hB, RingHom.map_mul, RingHom.map_pow A (Polynomial.X - Polynomial.C ξ) e]
    have hXM : A (Polynomial.X ^ M * B) = RatFunc.X ^ M * A B := by
      rw [RingHom.map_mul, RingHom.map_pow A Polynomial.X M, hA, RatFunc.algebraMap_X]
    have hnum : A ((Polynomial.X - Polynomial.C ξ) ^ r * P₁.map (MvPolynomial.eval p₀)) =
        t ^ r * A (P₁.map (MvPolynomial.eval p₀)) := by
      rw [RingHom.map_mul, RingHom.map_pow A (Polynomial.X - Polynomial.C ξ) r]
    rw [hD, hXM, hnum, mul_div_assoc',
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ ht0) hb0) (mul_ne_zero (pow_ne_zero _ hx0) hb0)]
    calc t * S * (RatFunc.X ^ M * A B) = t * (S * RatFunc.X ^ M) * A B := by ring
      _ = t ^ (e - 1 + 1) * A (P₁.map (MvPolynomial.eval p₀)) * A B := by rw [hSx']; ring
      _ = t ^ r * A (P₁.map (MvPolynomial.eval p₀)) * (t ^ e * A B) := by rw [hre]; ring

/-- **`QuarterPolesSimple`** from `lem:w3-polar` (a), (b) -/
theorem quarterPolesSimple_of (hE : QuarterPolarExists) (hb : QuarterPolarB) : QuarterPolesSimple :=
  fun QM S3 ED Δ hΔ _ _ _ Q _ hgrid c _ hU ι hι _ n D₂ hD₂ hn p₀ k _ =>
    simple_core hE hb QM S3 ED Δ hΔ Q hgrid _ _ c hU ι hι n D₂ hD₂ hn p₀ k

end Circle.QP

