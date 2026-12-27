import P.QD.Mixed
import P.QD.Cover
import P.QD.Interp

/-!
# QD/NormBridge — the norm count of Q31 (`QuarterNormCount2`) from Q30

`normCount2_of : NormEstimateInput → QuarterTangentEInput → QuarterNormCount2`.

Given `L ≠ 0` whose prime factors involve `x` and are tangent, dividing `N(Y)²` for every quarter field `Y`:

* `L` is primitive (`laurentPrimitive_of_fac`: a factor `z − c` would give a prime factor without `x`);
* `L(1, ·) ≢ 0` on `E` (`aeval_genE_ne_zero_of_fac`), since every prime factor is tangent and primitive
  (the quarter form of section 4's B4.7 (d), `QuarterTangentEInput`, `lem:w2-tangdiv` (c));
* a polynomial spanning family `Y_j` of `𝒰` exists (`exists_span_family`: a basis with denominators cleared);
* `N(Y)` is a polynomial for every quarter field (`norm_poly`: rational by Galois invariance, section 4's
  `norm_mem_kzx`, and integral, `hint_of`; `ℂ[z,x]` is integrally closed);
* `L ∣ N(c)²` in `ℂ[z,x][c]` for `N(c) = ∏_{λ∈Δ} λ(Σ c_j Y_j)` (`DividesPow … 2`): at every `c₀ ∈ ℂ^r`,
  `N(c₀)² = N(Σ c₀_j Y_j)²` is a polynomial multiple of `L`, and coefficients lie in every `ℂ`-subspace containing all
  values (`coeff_mem_of_eval_mem`).

Then Q30 with `b = 2` gives `w(L) ≤ 2 · 1/4 < 1`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **named input** (B4.7 (d) at the quarter, `lem:w2-tangdiv` (c) read through `lem:w3-Zprops`): a tangent
irreducible primitive `D` involving `x` has `D(1, ·) ≢ 0` on `E` (section 4's `TangentEInput`) -/
def QuarterTangentEInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → LaurentPrimitive D → (∃ a, some a ∈ D.vars) →
      Tangent ED Δ D → aeval genE (atOne D) ≠ 0

theorem sz_ne_zero' (c : ℂ) : (X none - C c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => c + 1)) h
  simp at this

theorem sz_not_unit' (c : ℂ) : ¬ IsUnit (X none - C c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  intro hu
  have := hu.map (MvPolynomial.eval (fun _ => c) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* ℂ)
  simp at this

/-- a divisor of `z − c` involves no `x`-variable -/
theorem no_x_of_dvd_sz {p : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (c : ℂ) (h : p ∣ X none - C c)
    (a : Idx m₁ m₂ m₃) : some a ∉ p.vars := by
  obtain ⟨q, hq⟩ := h
  have hne := sz_ne_zero' (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c
  have hp0 : p ≠ 0 := by rintro rfl; rw [zero_mul] at hq; exact hne hq
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne hq
  have h1 := degreeOf_mul_eq (n := some a) hp0 hq0
  rw [← hq] at h1
  have h2 : degreeOf (some a) (X none - C c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 := by
    by_contra h0
    have hm := (mem_vars_iff_degreeOf_ne_zero).2 h0
    have := vars_sub_subset (p := (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (q := C c) hm
    rw [vars_X, vars_C] at this
    simp at this
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]
  omega

/-- `L` is primitive when all its prime factors involve `x` -/
theorem laurentPrimitive_of_fac {L : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hfac : ∀ p, Irreducible p → p ∣ L → ∃ a, some a ∈ p.vars) : LaurentPrimitive L := by
  have key : ∀ c : ℂ, ¬ (X none - C c ∣ L) := by
    intro c h
    obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor (sz_not_unit' c) (sz_ne_zero' c)
    obtain ⟨a, ha⟩ := hfac p hp (hpd.trans h)
    exact no_x_of_dvd_sz c hpd a ha
  refine ⟨fun h => key 0 ?_, fun c _ => key c⟩
  rwa [C_0, sub_zero]

/-- `L(1, ·) ≢ 0` on `E` when it holds for every prime factor -/
theorem aeval_genE_ne_zero_of_fac {L : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hL0 : L ≠ 0)
    (hfac : ∀ p, Irreducible p → p ∣ L → aeval genE (atOne p) ≠ 0) : aeval genE (atOne L) ≠ 0 := by
  suffices h : ∀ x, x ∣ L → aeval genE (atOne x) ≠ 0 from h L dvd_rfl
  intro x
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact (hL0 (zero_dvd_iff.1 h)).elim
  | h₂ u hu =>
    intro _
    have : IsUnit (aeval genE (aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o 1 (X : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)) u)) :=
      (hu.map _).map _
    exact this.ne_zero
  | h₃ a p _ hp ih =>
    intro h
    rw [atOne, map_mul, map_mul]
    exact mul_ne_zero (by simpa [atOne] using hfac p hp.irreducible (dvd_of_mul_right_dvd h))
      (by simpa [atOne] using ih (dvd_of_mul_left_dvd h))

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}

/-- **the norm of a polynomial kernel field is a polynomial** (`lem:w3-Zprops` (a)) -/
theorem norm_poly (hcl : GalClosed ED Δ) (hd1 : ∀ s ∈ Δ, ED.d s = 1)
    {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hY : PolyKernelField T Y) :
    ∃ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) := by
  have hd : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  obtain ⟨c, hc⟩ := norm_mem_kzx hcl hd (toBar_mem_kerF hY)
  have hprod : (polyBarHom (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).IsIntegralElem
      (∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) := by
    refine Finset.prod_induction _ _ (fun a b ha hb => RingHom.IsIntegralElem.mul _ ha hb) ?_ fun s hs => hint_of ED hd1 hY ⟨s, hs⟩
    rw [← map_one polyBarHom]; exact RingHom.isIntegralElem_map _
  have hint : IsIntegral (MvPolynomial (ZX m₁ m₂ m₃) ℂ) c := by
    obtain ⟨p, hpm, hp⟩ := hprod
    refine ⟨p, hpm, ?_⟩
    apply (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective
    rw [map_zero, Polynomial.hom_eval₂, hc]
    exact hp
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  exact ⟨P, by rw [polyBar, hP, hc]⟩

/-- **a polynomial spanning family of `𝒰`** made of quarter fields -/
theorem exists_span_family (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) :
    ∃ (r : ℕ) (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      SpansWith (quarterU ED Δ) Y ∧ ∀ j, QField QM ED Δ (Y j) := by
  classical
  set 𝒰 := quarterU ED Δ
  let b := Module.finBasis (Kzx m₁ m₂ m₃) 𝒰
  have hint : ∀ j, ∃ (c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Yj : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      c ≠ 0 ∧ (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yj a)) =
        algebraMap _ (Kzx m₁ m₂ m₃) c • (b j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) := by
    intro j
    obtain ⟨⟨c, hc⟩, hcY⟩ := IsLocalization.exist_integer_multiples
      (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (Finset.univ : Finset (Idx m₁ m₂ m₃))
      (fun a => (b j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) a)
    choose Yj hYj using fun a => hcY a (Finset.mem_univ a)
    refine ⟨c, Yj, nonZeroDivisors.ne_zero hc, funext fun a => ?_⟩
    rw [hYj a, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
  choose c Y hc hY using hint
  have hmem : ∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∈ 𝒰 := fun j => by
    rw [hY j]; exact 𝒰.smul_mem _ (b j).2
  refine ⟨_, Y, le_antisymm ?_ ?_, fun j => ⟨quarterU_le_Hgen ED Δ (hmem j), hmem j⟩⟩
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hmem j
  · have h𝒰 : 𝒰 = Submodule.span (Kzx m₁ m₂ m₃) (𝒰.subtype '' Set.range b) := by
      rw [Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    intro h hh
    rw [h𝒰] at hh
    refine (Submodule.span_le.2 ?_) hh
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hc0 : algebraMap _ (Kzx m₁ m₂ m₃) (c j) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (hc j)
    have e : (b j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) =
        (algebraMap _ (Kzx m₁ m₂ m₃) (c j))⁻¹ • fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a) := by
      rw [hY j, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [Submodule.subtype_apply, e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **`L ∣ N(c)^k`** (`DividesPow … k`) from `L ∣ N(Y)^k` for every quarter field `Y` -/
theorem dividesPow_of {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) {r : ℕ}
    (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hYQ : ∀ j, QField QM ED Δ (Y j))
    (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : ℕ)
    (hdiv : ∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ k) :
    DividesPow ED Δ Y L k := by
  classical
  have hd1 := hΔ.2.1
  have hcl : GalClosed ED Δ := galClosed_active (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1
  set N := normPoly ED Δ Y
  let φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₗ[ℂ] Kbar m₁ m₂ m₃ :=
    (polyK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toLinearMap ∘ₗ LinearMap.mulLeft ℂ L
  have hval : ∀ c₀ : Fin r → ℂ,
      eval (fun j => algebraMap ℂ (Kbar m₁ m₂ m₃) (c₀ j)) (N ^ k) ∈ LinearMap.range φ := by
    intro c₀
    set Yc : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun a => ∑ j, C (c₀ j) * Y j a
    have hvec : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yc a)) =
        ∑ j, algebraMap ℂ (Kzx m₁ m₂ m₃) (c₀ j) • fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a) := by
      funext a
      simp only [Yc, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    have hYcQ : QField QM ED Δ Yc := by
      refine ⟨?_, ?_⟩
      · show (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yc a)) ∈ Hgen QM.T
        rw [hvec]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hYQ j).1
      · rw [hvec]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hYQ j).2
    obtain ⟨P, hP⟩ := norm_poly hcl hd1 hYcQ.1
    obtain ⟨q, hq⟩ := hdiv Yc hYcQ P hP
    refine ⟨q, ?_⟩
    show polyK (L * q) = _
    have htb : toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yc a)) =
        ∑ j, algebraMap ℂ (Kbar m₁ m₂ m₃) (c₀ j) •
          toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) := by
      rw [hvec]
      funext a
      simp only [toBar, Finset.sum_apply, Pi.smul_apply, map_sum, smul_eq_mul, map_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← IsScalarTower.algebraMap_apply]
    rw [← hq, map_pow, polyK_apply]
    show polyBar P ^ k = _
    rw [hP, map_pow]
    congr 1
    simp only [N, normPoly, map_prod, map_sum, map_mul, eval_C, eval_X]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [htb, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hcoef := coeff_mem_of_eval_mem (LinearMap.range φ) (N ^ k) hval
  choose q hq using hcoef
  refine ⟨1, ∑ m ∈ (N ^ k).support, monomial m (q m), one_ne_zero, ?_⟩
  have h1 : polyBar (Polynomial.aeval (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (1 : Polynomial ℂ)) = 1 := by
    simp [polyBar]
  rw [h1, C_1, one_mul, map_sum, Finset.mul_sum]
  conv_lhs => rw [(N ^ k).as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, C_mul_monomial, ← hq m]
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul,
    polyK_apply]
  rfl

/-- **Warning: the hypothesis `NormEstimateInput` (Q30) contradicts every active orbit (`QD/Q30False`); use the corrected form (`QD/NormC`).** See `normCount2_of_C`. -/
theorem normCount2_of (hN : NormEstimateInput) (hE : QuarterTangentEInput) : QuarterNormCount2 := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ L hL0 hfac hdiv
  obtain ⟨r, Y, hspan, hYQ⟩ := exists_span_family QM ED Δ
  have hLp : LaurentPrimitive L := laurentPrimitive_of_fac fun p hp hpL => (hfac p hp hpL).1
  have hLE : aeval genE (atOne L) ≠ 0 := aeval_genE_ne_zero_of_fac hL0 fun p hp hpL =>
    hE QM S3 ED Δ hΔ p hp (laurentPrimitive_of_fac fun q hq hqp => (hfac q hq (hqp.trans hpL)).1)
      (hfac p hp hpL).1 (hfac p hp hpL).2
  have hw := hN QA.quarterUnitaryRankBound QM S3 ED Δ hΔ Y hspan L hLp hLE 2
    (dividesPow_of hΔ Y hYQ L 2 hdiv)
  rw [QM.massA] at hw
  norm_num at hw
  linarith

/-- **Warning: the hypothesis `NormEstimateInput` (Q30) contradicts every active orbit (`QD/Q30False`); use the corrected form (`QD/NormC`).** See `quarter_mixed_zero_final`. -/
theorem quarter_mixed_zero_of_Q30 (hD : QuarterDistinguished) (hU : QuarterConormalUnique)
    (hone : QuarterOneInput) (hN : NormEstimateInput) (hE : QuarterTangentEInput) :
    quarter_mixed_zeroStatement :=
  quarter_mixed_zero_proof hD hU hone (normCount2_of hN hE)

end Circle.QD
