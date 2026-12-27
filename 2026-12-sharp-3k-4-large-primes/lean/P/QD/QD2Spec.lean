import P.QD.QD2Div
import P.QD.NormZeros

/-!
# QD/QD2Spec — `NormSpecZInput` from the section and its poles (Q29 + "Poles of N")

`QD.NormSpecZInput` (the input left for Q30 by the previous argument) asks, at generic `p₀`, for `g` with
`L̂(·,p₀) ∣ g^b` (cofactor regular at the roots of `L̂(·,p₀)`) and few poles. The source (`w3-norm.tex` l.118–150) takes
`g = N(·,p₀)`, `N = ∏_{λ∈Δ} λ(Y)` for the section `Y` of `lem:w3-section` (c). Here:

* **`QuarterSectionNormInput`** (named input, = `lem:w3-section` (c) (Q29) + "`N ∈ ℂ(T)[p]`" + "Poles of `N`" of the
  proof of `lem:w3-norm`, l.119–121, l.139–145): a polynomial representative `y` (in `T` and `x`) of the section
  `Y = y / Δ₁` with values in `𝒰` after `z = T^Q`, `Δ₁ ∈ ℂ[T]` with roots in `{0} ∪ 𝒮`, the norm `N(y) = n / D₂`
  (`n` polynomial, `D₂ ∈ ℂ[T]` with roots in `{0} ∪ 𝒮`), and, at generic `p₀`, `g = n(T, G(T)ᵗ p₀) / (D₂ Δ₁^{|Δ|})`
  (`= N(Y)(·,p₀)`) is nonzero with at most `aQ + |Δ| ε Q + C` poles on `ℙ¹`.
* **`NoConstantPointS`** (proved in `QD2Grid`): `L̂(T₁, ·) ≢ 0` for `T₁ ∈ 𝒮` ("no constant point", l.133–135).
* **`normSpecZ_of_section`** (proved): `QuarterSectionNormInput → NoConstantPointS → NormSpecZInput`, through the step
  "Divisibility" (`psiL_dvd_norm`, `QD2Div`) and the specialization at `p₀` (`c(p₀) ≠ 0` also keeps `L̂(·,p₀)` away from
  the points of `𝒮`, where the cofactor may have poles).
-/

open MvPolynomial LaurentPolynomial

noncomputable section

namespace Circle.QD2

open QC QD

section Ev

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- evaluation of a Laurent polynomial at a unit -/
def evU (u : Sˣ) : R[T;T⁻¹] →ₐ[R] S :=
  AddMonoidAlgebra.lift R S ℤ ((Units.coeHom S).comp (zpowersHom Sˣ u))

theorem evU_single (u : Sˣ) (n : ℤ) (r : R) :
    evU u (AddMonoidAlgebra.single n r : R[T;T⁻¹]) = algebraMap R S r * ((u ^ n : Sˣ) : S) := by
  rw [evU, AddMonoidAlgebra.lift_single, Algebra.smul_def]
  rfl

theorem evU_T (u : Sˣ) (n : ℤ) : evU (R := R) u (T n) = ((u ^ n : Sˣ) : S) := by
  rw [T, evU_single, map_one, one_mul]

theorem evU_C (u : Sˣ) (r : R) : evU u (LaurentPolynomial.C r) = algebraMap R S r := by
  rw [← single_eq_C, evU_single, zpow_zero, Units.val_one, mul_one]

theorem evU_toLaurent (u : Sˣ) (f : Polynomial R) :
    evU u (Polynomial.toLaurent f) = Polynomial.aeval (u : S) f := by
  have : (evU (R := R) u).comp Polynomial.toLaurentAlg = Polynomial.aeval (u : S) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X, evU_T,
      zpow_one, Polynomial.aeval_X]
  exact congrArg (fun φ => φ f) this

end Ev

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kf" => Kzx m₁ m₂ m₃

/-- `x = G(T)ᵗ p` (and `T ↦ T`) on polynomials in `T` (the variable `none`) and `x` -/
def substX (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : 𝒜 →ₐ[ℂ] LaurentPolynomial R₀ :=
  aeval fun o => Option.elim o (LaurentPolynomial.T 1) (fun a => xs0 T Q (some a))

theorem substX_psi (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : 𝒜) :
    substX T Q (psi Q f) = subst0 T Q f := by
  have : (substX T Q).comp (psi Q) = subst0 T Q := by
    apply MvPolynomial.algHom_ext
    rintro (_ | a)
    · simp [substX, psi, subst0, xs0, T_pow]
    · simp [substX, psi, subst0]
  exact congrArg (fun φ => φ f) this

/-- `ℂ[T, T⁻¹] → ℂ(T)` -/
def toRat : LaurentPolynomial ℂ →ₐ[ℂ] RatFunc ℂ := evU (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- evaluation at `ξ ≠ 0` -/
def evC (ξ : ℂ) (hξ : ξ ≠ 0) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ := evU (Units.mk0 ξ hξ)

/-- evaluation of `T` at `ξ ≠ 0` over `ℂ[p]` -/
def evP (ξ : ℂ) (hξ : ξ ≠ 0) : LaurentPolynomial R₀ →ₐ[R₀] R₀ :=
  evU (Units.map (MvPolynomial.C : ℂ →+* R₀).toMonoidHom (Units.mk0 ξ hξ))

theorem evC_specP (ξ : ℂ) (hξ : ξ ≠ 0) (p₀ : Idx m₁ m₂ m₃ → ℂ) (F : LaurentPolynomial R₀) :
    evC ξ hξ (specP p₀ F) = MvPolynomial.eval p₀ (evP ξ hξ F) := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | C_mul_T n a =>
    rw [← single_eq_C_mul_T]
    have h1 : specP p₀ (AddMonoidAlgebra.single n a : LaurentPolynomial R₀) =
        AddMonoidAlgebra.single n (MvPolynomial.eval p₀ a) := by
      show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single n a) = _
      rw [AddMonoidAlgebra.mapRingHom_single]
    rw [h1, evC, evP, evU_single, evU_single, ← map_zpow, Units.coe_map]
    simp [Units.val_zpow_eq_zpow_val]

/-- the named input: the section of `lem:w3-section` (c) and the poles of its norm (`lem:w3-norm`, Poles of `N`) -/
def QuarterSectionNormInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ C : ℝ, ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧
      ∀ _ : NeZero Q, (∀ l, ListGrid QM Q l) ∧
      ∃ (y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
        (D₂ Δ₁ : Polynomial ℂ) (ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃),
        IsSubstLift Q ι ∧
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (y a)) ∈ quarterUQ ED Δ Q ∧
        D₂ ≠ 0 ∧ Δ₁ ≠ 0 ∧
        (∀ t : ℂ, (D₂ * Δ₁).IsRoot t → t = 0 ∨ ∃ k < Q / 4, t = zeta Q ^ k) ∧
        (∏ s ∈ Δ, lamT ED ι s (fun a => polyBar (y a))) *
            polyBar (Polynomial.aeval (MvPolynomial.X none) D₂) = polyBar n ∧
        ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ p₀ : Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval p₀ c ≠ 0 →
          toRat (specP p₀ (substX QM.T Q n)) /
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (D₂ * Δ₁ ^ Δ.card) ≠ 0 ∧
          (ratDeg (toRat (specP p₀ (substX QM.T Q n)) /
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (D₂ * Δ₁ ^ Δ.card)) : ℝ) ≤
            QM.T.A.mass * Q + Δ.card * ε * Q + C

/-- no point of `𝒮` is a constant point of `L̂` (`w3-norm.tex` l.133–135; proved in `QD2Grid`) -/
def NoConstantPointS : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q], (∀ l, ListGrid QM Q l) →
    ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, aeval genE (atOne L) ≠ 0 →
    ∀ k < Q / 4, evP (zeta Q ^ k) (pow_ne_zero _ (by simp [zeta, Complex.exp_ne_zero])) (subst0 QM.T Q L) ≠ 0

theorem toRat_toLaurent (f : Polynomial ℂ) :
    toRat (Polynomial.toLaurent f) = algebraMap (Polynomial ℂ) (RatFunc ℂ) f := by
  have : toRat.comp Polynomial.toLaurentAlg = IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X, toRat, evU_T,
      zpow_one, Units.val_mk0, IsScalarTower.coe_toAlgHom', RatFunc.algebraMap_X]
  exact congrArg (fun φ => φ f) this

theorem evC_toLaurent (ξ : ℂ) (hξ : ξ ≠ 0) (f : Polynomial ℂ) :
    evC ξ hξ (Polynomial.toLaurent f) = f.eval ξ := by
  rw [evC, evU_toLaurent, Units.val_mk0, Polynomial.coe_aeval_eq_eval]

theorem toRat_T (k : ℤ) : toRat (T k) = RatFunc.X ^ k := by
  rw [toRat, evU_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem evC_T (ξ : ℂ) (hξ : ξ ≠ 0) (k : ℤ) : evC ξ hξ (T k) = ξ ^ k := by
  rw [evC, evU_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem zeta_pow_ne_zero (Q k : ℕ) : zeta Q ^ k ≠ 0 :=
  pow_ne_zero _ (by simp [zeta, Complex.exp_ne_zero])

/-- **`NormSpecZInput` from the section, the poles of its norm, and no constant point at `𝒮`** -/
theorem normSpecZ_of_section (hSN : QuarterSectionNormInput) (hNC : NoConstantPointS) :
    NormSpecZInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ L hL hLE b hdiv
  obtain ⟨η, hη, H⟩ := hSN QM S3 ED Δ hΔ
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, HC⟩ := H ε hε hεη
  refine ⟨C, fun Q₀ => ?_⟩
  obtain ⟨Q, hQ₀, HQ⟩ := HC Q₀
  refine ⟨Q, hQ₀, fun hNZ => ?_⟩
  obtain ⟨hgrid, y, n, D₂, Δ₁, ι, hι, hyU, hD₂, hΔ₁, hroots, hn, c₁, hc₁, Hc₁⟩ := HQ hNZ
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hNZ.out
  -- Divisibility
  obtain ⟨v, hv⟩ := psiL_dvd_norm hΔ hL hdiv hQpos hι y hyU n (Polynomial.aeval (X none) D₂) hn
  have hθ : substX QM.T Q n ^ b = subst0 QM.T Q L * substX QM.T Q v := by
    rw [← map_pow, hv, map_mul, substX_psi]
  -- the generic condition
  set cS : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
    ∏ k ∈ Finset.range (Q / 4), evP (zeta Q ^ k) (zeta_pow_ne_zero Q k) (subst0 QM.T Q L)
  have hcS : cS ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk =>
    hNC QM Q hgrid L hLE k (Finset.mem_range.1 hk)
  refine ⟨hgrid, c₁ * cS, mul_ne_zero hc₁ hcS, ?_⟩
  intro p₀ hp₀ k f₀ hf₀0 hf₀
  rw [map_mul, mul_ne_zero_iff] at hp₀
  obtain ⟨hp1, hp2⟩ := hp₀
  obtain ⟨hg0, hdeg⟩ := Hc₁ p₀ hp1
  set D : Polynomial ℂ := D₂ * Δ₁ ^ Δ.card
  have hD0 : D ≠ 0 := mul_ne_zero hD₂ (pow_ne_zero _ hΔ₁)
  set V : LaurentPolynomial ℂ := specP p₀ (substX QM.T Q v)
  obtain ⟨N, H', hH'⟩ := LaurentPolynomial.exists_T_pow V
  -- the cofactor `h = T^{-k} V / D^b`
  set h : RatFunc ℂ := toRat (T (-k) * V) / algebraMap (Polynomial ℂ) (RatFunc ℂ) (D ^ b)
  refine ⟨_, h, hg0, ?_, ?_, hdeg⟩
  · -- `g^b = f₀ h`
    have h1 : specP p₀ (substX QM.T Q n) ^ b = specP p₀ (subst0 QM.T Q L) * V := by
      rw [← map_pow, hθ, map_mul]
    have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀ * toRat (T (-k)) =
        toRat (specP p₀ (subst0 QM.T Q L)) := by
      rw [← toRat_toLaurent, hf₀, ← map_mul]
      congr 1
      rw [mul_right_comm, show T k * T (-k) = (1 : LaurentPolynomial ℂ) by
        rw [← T_add, add_neg_cancel, T_zero], one_mul]
    rw [div_pow, ← map_pow, h1, map_mul, ← h2]
    show _ = _ * (toRat (T (-k) * V) / algebraMap (Polynomial ℂ) (RatFunc ℂ) (D ^ b))
    simp only [map_mul, map_pow]
    ring
  · -- the cofactor is regular at the roots of `f₀`
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by
      rintro rfl; exact hf₀0 (by rw [← Polynomial.IsRoot.def]; exact hξ)
    -- `D(ξ) ≠ 0`
    have hDξ : D.eval ξ ≠ 0 := by
      intro hD
      have hr : (D₂ * Δ₁).IsRoot ξ := by
        simp only [D, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow, mul_eq_zero] at hD ⊢
        rcases hD with h | h
        · exact Or.inl h
        · exact Or.inr (pow_eq_zero_iff'.1 h).1
      rcases hroots ξ hr with h0 | ⟨k', hk', rfl⟩
      · exact hξ0 h0
      · -- `f₀(ζ^k') = ζ^{k' k} L̂(ζ^k', p₀) ≠ 0`
        have hf := congrArg (evC (zeta Q ^ k') hξ0) hf₀
        rw [evC_toLaurent, map_mul, evC_T, evC_specP] at hf
        apply mul_ne_zero (zpow_ne_zero _ hξ0) _ (hf.symm.trans hξ)
        rw [map_prod] at hp2
        exact Finset.prod_ne_zero_iff.1 hp2 k' (Finset.mem_range.2 hk')
    -- `h = H' X^{-(k+N)} / D^b`
    have hVr : toRat V = algebraMap (Polynomial ℂ) (RatFunc ℂ) H' * RatFunc.X ^ (-(N : ℤ)) := by
      have := congrArg toRat hH'
      rw [toRat_toLaurent, map_mul, toRat_T] at this
      rw [this, mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, mul_one]
    have hX : (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X :=
      (RatFunc.algebraMap_X).symm
    obtain ⟨num, den, hden0, hdenξ, hh⟩ : ∃ num den : Polynomial ℂ, den ≠ 0 ∧ den.eval ξ ≠ 0 ∧
        h = algebraMap _ (RatFunc ℂ) num / algebraMap _ (RatFunc ℂ) den := by
      have hh0 : h = algebraMap (Polynomial ℂ) (RatFunc ℂ) H' * RatFunc.X ^ (-k - N) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (D ^ b) := by
        simp only [h]
        rw [map_mul, toRat_T, hVr, ← mul_assoc, mul_comm (RatFunc.X ^ (-k)), mul_assoc,
          ← zpow_add₀ RatFunc.X_ne_zero]
        ring_nf
      rcases le_or_gt 0 (-k - N) with hj | hj
      · obtain ⟨j, hj'⟩ := Int.eq_ofNat_of_zero_le hj
        refine ⟨H' * Polynomial.X ^ j, D ^ b, pow_ne_zero _ hD0, by
          rw [Polynomial.eval_pow]; exact pow_ne_zero _ hDξ, ?_⟩
        rw [hh0, hj', zpow_natCast, hX]
        simp only [map_mul, map_pow]
      · obtain ⟨j, hj'⟩ := Int.exists_eq_neg_ofNat (le_of_lt hj)
        refine ⟨H', Polynomial.X ^ j * D ^ b,
          mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ hD0), ?_, ?_⟩
        · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X]
          exact mul_ne_zero (pow_ne_zero _ hξ0) (pow_ne_zero _ hDξ)
        · rw [hh0, hj', zpow_neg, zpow_natCast, hX]
          simp only [map_mul, map_pow]
          ring
    have hdvd : h.denom ∣ den := (RatFunc.denom_dvd hden0).2 ⟨num, hh⟩
    intro hz
    obtain ⟨r, hr⟩ := hdvd
    apply hdenξ
    rw [hr, Polynomial.eval_mul, hz, zero_mul]

end Circle.QD2
