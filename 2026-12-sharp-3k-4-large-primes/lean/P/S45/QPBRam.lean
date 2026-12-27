import P.S45.QPBMain
import P.QC.QSHyp
import Mathlib.FieldTheory.KummerPolynomial

/-!
# S45/QPBRam — `P_*` is unramified over `z = 1` (part (b) of `QPerBranchK`)

* `val_poly_pow`, `val_K_zpow`: the chart valuation on `K = ℂ(z, x)` takes the values `val(s)^k`, `s = z − 1`.
* `zm1_not_pow`: `z − 1` is not a `p`-th power in `K` (`p ≥ 2`), so `X^p − (z − 1)` is irreducible.
* `exists_conj_root`: some `σ ∈ Gal(K̄/K)` maps a root `ρ` of `X^p = z − 1` to `ζρ`.
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the chart valuation of a nonzero polynomial in `(s, v, t)` is a power of `val(s)` -/
theorem val_poly_pow (P : MvPolynomial (SV m₁ m₂ m₃) ℂ) (hP : P ≠ 0) :
    ∃ k : ℕ, S3.PV.val (S3.PV.φ (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃) P)) =
      S3.PV.val (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ^ k := by
  induction h : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases h0 : red0 P = 0
    · obtain ⟨q, hq⟩ := QSums.red0_decomp P
      rw [h0, map_zero, zero_add] at hq
      have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hP hq
      have hdeg : q.totalDegree < n := by
        rw [← h, hq, MvPolynomial.totalDegree_mul_of_isDomain (X_ne_zero _) hq0, totalDegree_X]
        omega
      obtain ⟨k, hk⟩ := ih _ hdeg q hq0 rfl
      refine ⟨k + 1, ?_⟩
      rw [hq, map_mul, map_mul, map_mul, hk, pow_succ, mul_comm]
    · exact ⟨0, by rw [pow_zero]; exact S3.PV.val_poly_unit h0⟩

/-- the chart valuation of a nonzero element of `K` is an integral power of `val(s)` -/
theorem val_K_zpow (f : Kzx m₁ m₂ m₃) (hf : f ≠ 0) :
    ∃ k : ℤ, S3.PV.val (S3.PV.φ (S3.PV.ι f)) = S3.PV.val (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ^ k := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hf (by rw [map_zero, zero_div])
  have hpa : Circle.polarSubE a ≠ 0 := by
    intro h; apply ha0; apply S3.PV.polarSubE_injective; rw [h, map_zero]
  have hpb : Circle.polarSubE b ≠ 0 := by
    intro h; apply hb0; apply S3.PV.polarSubE_injective; rw [h, map_zero]
  obtain ⟨ka, hka⟩ := val_poly_pow (Circle.polarSubE a) hpa
  obtain ⟨kb, hkb⟩ := val_poly_pow (Circle.polarSubE b) hpb
  refine ⟨(ka : ℤ) - kb, ?_⟩
  rw [map_div₀, map_div₀, map_div₀, S3.PV.ι_alg, S3.PV.ι_alg, hka, hkb, zpow_sub₀, zpow_natCast,
    zpow_natCast]
  exact (Valuation.ne_zero_iff _).2 S3.PV.sΩ_ne

/-- `z − 1` is not a `p`-th power in `K` for `p ≥ 2` -/
theorem zm1_not_pow {p : ℕ} (hp : 2 ≤ p) (b : Kzx m₁ m₂ m₃) : b ^ p ≠ QP.zm1 m₁ m₂ m₃ := by
  intro h
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h
    have hz : QP.zm1 m₁ m₂ m₃ = (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) - 1 := by
      rw [QP.zm1, map_sub, map_one]; rfl
    exact S3.PV.z_sub_one_ne (hz ▸ h.symm)
  obtain ⟨k, hk⟩ := val_K_zpow b hb0
  have h1 := congrArg (fun f => S3.PV.val (S3.PV.φ (S3.PV.ι f))) h
  simp only [map_pow, hk, QP.φι_zm1] at h1
  rw [← zpow_natCast, ← zpow_mul] at h1
  have hs0 : 0 < S3.PV.val (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 S3.PV.sΩ_ne)
  have := (zpow_right_strictAnti₀ hs0 S3.PV.val_s_lt).injective (h1.trans (zpow_one _).symm)
  have : (k * (p : ℤ)) = 1 := this
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · nlinarith
  · subst hk0; simp at this
  · nlinarith


theorem zm1_ne : QP.zm1 m₁ m₂ m₃ ≠ 0 := by
  have hz : QP.zm1 m₁ m₂ m₃ = (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) - 1 := by
    rw [QP.zm1, map_sub, map_one]; rfl
  rw [hz]; exact S3.PV.z_sub_one_ne

/-- **a Galois conjugate `ζρ`** of a root `ρ` of `X^p = z − 1` -/
theorem exists_conj_root {p : ℕ} (hp : p.Prime) {ρ : 𝕂}
    (hρ : ρ ^ p = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (QP.zm1 m₁ m₂ m₃)) {ζ : ℂ} (hζ : ζ ^ p = 1) :
    ∃ σ : Gal m₁ m₂ m₃, σ ρ = algebraMap ℂ 𝕂 ζ * ρ := by
  have hirr := irreducible_X_pow_sub_C_of_prime hp (zm1_not_pow (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) hp.two_le)
  have hroot : Polynomial.aeval ρ (Polynomial.X ^ p - Polynomial.C (QP.zm1 m₁ m₂ m₃)) = 0 := by
    simp [hρ]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)
  have halg : IsAlgebraic (Kzx m₁ m₂ m₃) ρ := ⟨_, hirr.ne_zero, hroot⟩
  refine minpoly.exists_algEquiv_of_root' halg ?_
  rw [← hmin]
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, mul_pow, hρ]
  rw [← map_pow, hζ, map_one, one_mul, sub_self]

/-- values on `K`: powers of `τ = V(z − 1)` -/
theorem val_K_O {O : ValuationSubring 𝕂} (hO : O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) = OV m₁ m₂ m₃)
    (a : Kzx m₁ m₂ m₃) (ha : a ≠ 0) :
    ∃ k : ℤ, O.valuation (algebraMap _ 𝕂 a) = O.valuation (algebraMap _ 𝕂 (QP.zm1 m₁ m₂ m₃)) ^ k := by
  obtain ⟨k, hk⟩ := val_K_zpow a ha
  refine ⟨k, ?_⟩
  set u := a * QP.zm1 m₁ m₂ m₃ ^ (-k)
  have hu0 : u ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ zm1_ne)
  have hvu : S3.PV.val (S3.PV.φ (S3.PV.ι u)) = 1 := by
    simp only [u, map_mul, map_zpow₀, hk, QP.φι_zm1]
    rw [← zpow_add₀ ((Valuation.ne_zero_iff _).2 S3.PV.sΩ_ne), add_neg_cancel, zpow_zero]
  have h1 : u ∈ O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) := by rw [hO, mem_OV, hvu]
  have h2 : u⁻¹ ∈ O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) := by
    rw [hO, mem_OV, map_inv₀, map_inv₀, map_inv₀, hvu, inv_one]
  rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff] at h1 h2
  rw [map_inv₀, map_inv₀] at h2
  have hU : O.valuation (algebraMap _ 𝕂 u) = 1 := by
    refine le_antisymm h1 ?_
    have h0 : O.valuation (algebraMap _ 𝕂 u) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hu0)
    exact (inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2
  have e : algebraMap _ 𝕂 a = algebraMap _ 𝕂 u * algebraMap _ 𝕂 (QP.zm1 m₁ m₂ m₃) ^ k := by
    simp only [u, map_mul, map_zpow₀, mul_assoc]
    rw [← zpow_add₀ ((map_ne_zero _).2 zm1_ne), neg_add_cancel, zpow_zero, mul_one]
  rw [e, map_mul, hU, one_mul, map_zpow₀]

/-- a constant `ζ ≠ 0` is a unit for a valuation subring over the chart's trace -/
theorem val_const {O : ValuationSubring 𝕂} (hO : O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) = OV m₁ m₂ m₃)
    {ζ : ℂ} (hζ : ζ ≠ 0) : O.valuation (algebraMap ℂ 𝕂 ζ) = 1 := by
  have h1 := (ValuationSubring.valuation_le_one_iff _ _).2 (const_mem hO ζ)
  have h2 := (ValuationSubring.valuation_le_one_iff _ _).2 (const_mem hO ζ⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : O.valuation (algebraMap ℂ 𝕂 ζ) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hζ)
  exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2)

/-- **the max formula on `K(ρ)`**: `V(r(ρ)) = V(r(ζρ))` for `deg r < p` -/
theorem val_aeval_eq {p : ℕ} (hp : p.Prime) {ρ : 𝕂}
    (hρ : ρ ^ p = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (QP.zm1 m₁ m₂ m₃)) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    {O : ValuationSubring 𝕂} (hO : O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) = OV m₁ m₂ m₃)
    (r : Polynomial (Kzx m₁ m₂ m₃)) (hr : r.natDegree < p) :
    O.valuation (Polynomial.aeval ρ r) = O.valuation (Polynomial.aeval (algebraMap ℂ 𝕂 ζ * ρ) r) := by
  classical
  set V := O.valuation
  set τ := V (algebraMap _ 𝕂 (QP.zm1 m₁ m₂ m₃))
  have hz𝕂 : algebraMap _ 𝕂 (QP.zm1 m₁ m₂ m₃) ≠ 0 := (map_ne_zero _).2 zm1_ne
  have hτ0 : 0 < τ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hz𝕂)
  have hτ1 : τ < 1 := by
    by_contra hc
    push Not at hc
    have h1 : (QP.zm1 m₁ m₂ m₃)⁻¹ ∈ O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) := by
      rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff, map_inv₀, map_inv₀]
      exact inv_le_one_of_one_le₀ hc
    rw [hO, mem_OV, map_inv₀, map_inv₀, QP.φι_zm1] at h1
    have hs0 : 0 < S3.PV.val (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 S3.PV.sΩ_ne)
    exact absurd S3.PV.val_s_lt (not_lt.2 ((inv_le_one₀ hs0).1 h1))
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [zero_pow hp.ne_zero] at hρ; exact hz𝕂 hρ.symm
  have hVρ : V ρ ^ p = τ := by rw [← map_pow, hρ]
  have hζ1 : V (algebraMap ℂ 𝕂 ζ) = 1 := val_const hO hζ0
  set f : ℕ → 𝕂 := fun i => algebraMap _ 𝕂 (r.coeff i) * ρ ^ i
  set g : ℕ → 𝕂 := fun i => algebraMap _ 𝕂 (r.coeff i) * (algebraMap ℂ 𝕂 ζ * ρ) ^ i
  have hfg : ∀ i, V (g i) = V (f i) := fun i => by
    simp only [g, f, map_mul, map_pow, hζ1, one_mul]
  have hsf : Polynomial.aeval ρ r = ∑ i ∈ Finset.range p, f i := by
    rw [Polynomial.aeval_eq_sum_range' hr]; simp [f, Algebra.smul_def]
  have hsg : Polynomial.aeval (algebraMap ℂ 𝕂 ζ * ρ) r = ∑ i ∈ Finset.range p, g i := by
    rw [Polynomial.aeval_eq_sum_range' hr]; simp [g, Algebra.smul_def]
  rw [hsf, hsg]
  -- distinct values
  have hdist : ∀ i j, i < p → j < p → V (f i) ≠ 0 → V (f i) = V (f j) → i = j := by
    intro i j hi hj h0 hij
    have hci : r.coeff i ≠ 0 := fun hc => h0 (by simp [f, hc])
    have hcj : r.coeff j ≠ 0 := fun hc => h0 (by rw [hij]; simp [f, hc])
    obtain ⟨ki, hki⟩ := val_K_O hO _ hci
    obtain ⟨kj, hkj⟩ := val_K_O hO _ hcj
    have key : ∀ (l : ℕ) (k : ℤ), V (algebraMap _ 𝕂 (r.coeff l)) = τ ^ k → V (f l) ^ p = τ ^ (k * p + l) := by
      intro l k hk
      simp only [f, map_mul, map_pow, hk]
      rw [mul_pow, ← pow_mul, mul_comm l p, pow_mul, hVρ, ← zpow_natCast (τ ^ k) p, ← zpow_mul,
        ← zpow_natCast τ l, ← zpow_add₀ hτ0.ne']
    have hp' : V (f i) ^ p = V (f j) ^ p := by rw [hij]
    rw [key i ki hki, key j kj hkj] at hp'
    have := (zpow_right_strictAnti₀ hτ0 hτ1).injective hp'
    have hii : ((i : ℤ) : ℤ) < p := by exact_mod_cast hi
    have hjj : ((j : ℤ) : ℤ) < p := by exact_mod_cast hj
    have hpi : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have : (ki - kj) * (p : ℤ) = (j : ℤ) - i := by linarith
    have hdvd : (p : ℤ) ∣ (j : ℤ) - i := ⟨ki - kj, by rw [← this]; ring⟩
    have h3 : (j : ℤ) - i = 0 := by
      rcases hdvd with ⟨c, hc⟩
      rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
      · nlinarith
      · rw [hc, hc0, mul_zero]
      · nlinarith
    omega
  by_cases hall : ∀ i ∈ Finset.range p, V (f i) = 0
  · have h1 : ∀ i ∈ Finset.range p, f i = 0 := fun i hi => (Valuation.zero_iff _).1 (hall i hi)
    have h2 : ∀ i ∈ Finset.range p, g i = 0 := fun i hi => (Valuation.zero_iff _).1 ((hfg i).trans (hall i hi))
    rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h2]
  push Not at hall
  obtain ⟨i₁, hi₁, hne⟩ := hall
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range p) (fun i => V (f i)) ⟨i₁, hi₁⟩
  have hj0 : V (f j) ≠ 0 := fun h0 => hne (le_antisymm ((hjmax i₁ hi₁).trans h0.le) zero_le)
  have hlt : ∀ i ∈ Finset.range p \ {j}, V (f i) < V (f j) := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    refine lt_of_le_of_ne (hjmax i hi.1) fun h => hi.2 ?_
    exact (hdist j i (Finset.mem_range.1 hj) (Finset.mem_range.1 hi.1) hj0 h.symm).symm
  rw [Valuation.map_sum_eq_of_lt V hj hlt, Valuation.map_sum_eq_of_lt V hj
    (fun i hi => by rw [hfg, hfg]; exact hlt i hi), hfg]


set_option maxHeartbeats 1000000 in
/-- **a decomposition element moving `ρ` to `ζρ`** (conjugacy of extensions over `K(ρ)`, transported from
`AlgebraicClosure K(ρ)` to `K̄`) -/
theorem exists_dec_root {p : ℕ} (hp : p.Prime) {ρ : 𝕂}
    (hρ : ρ ^ p = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (QP.zm1 m₁ m₂ m₃)) {ζ : ℂ} (hζ : ζ ^ p = 1)
    {O : ValuationSubring 𝕂} (hO : O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) = OV m₁ m₂ m₃) :
    ∃ σ : Gal m₁ m₂ m₃, σ ρ = algebraMap ℂ 𝕂 ζ * ρ ∧ ∀ x, σ x ∈ O ↔ x ∈ O := by
  classical
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hp.ne_zero] at hζ; exact zero_ne_one hζ
  obtain ⟨σ₀, hσ₀⟩ := exists_conj_root hp hρ hζ
  set g : Polynomial (Kzx m₁ m₂ m₃) := Polynomial.X ^ p - Polynomial.C (QP.zm1 m₁ m₂ m₃)
  have hgm : g.Monic := Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  have hgρ : Polynomial.aeval ρ g = 0 := by simp [g, hρ]
  have hg1 : g ≠ 1 := fun h => by
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_one] at this
    exact hp.ne_zero this
  have halg : IsAlgebraic (Kzx m₁ m₂ m₃) ρ := ⟨g, hgm.ne_zero, hgρ⟩
  set K₁ := IntermediateField.adjoin (Kzx m₁ m₂ m₃) {ρ}
  -- agreement on `K(ρ)`
  have hagree : ∀ c : K₁, ((c : 𝕂) ∈ O ↔ σ₀ (c : 𝕂) ∈ O) := by
    intro c
    have hc : (c : 𝕂) ∈ K₁.toSubalgebra := c.2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
      Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨f, hf⟩ := hc
    set r := f %ₘ g
    have hr : (c : 𝕂) = Polynomial.aeval ρ r := by
      rw [Polynomial.aeval_modByMonic_eq_self_of_root hgρ]; exact hf.symm
    have hrd : r.natDegree < p := by
      have := Polynomial.natDegree_modByMonic_lt f hgm hg1
      rwa [Polynomial.natDegree_X_pow_sub_C] at this
    have hσr : σ₀ (c : 𝕂) = Polynomial.aeval (algebraMap ℂ 𝕂 ζ * ρ) r := by
      rw [hr, ← hσ₀, Polynomial.aeval_algEquiv]; rfl
    rw [hσr, hr, ← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff,
      val_aeval_eq hp hρ hζ0 hO r hrd]
  -- transport to `AlgebraicClosure K(ρ)`
  have : CharZero K₁ := (algebraMap K₁ 𝕂).charZero
  have : Algebra.IsAlgebraic K₁ 𝕂 := Algebra.IsAlgebraic.tower_top (K := Kzx m₁ m₂ m₃) K₁
  have : IsAlgClosure K₁ 𝕂 := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure K₁ ≃ₐ[K₁] 𝕂 := IsAlgClosure.equiv K₁ (AlgebraicClosure K₁) 𝕂
  let O₁ : ValuationSubring (AlgebraicClosure K₁) := O.comap (φ : AlgebraicClosure K₁ →+* 𝕂)
  let O₂ : ValuationSubring (AlgebraicClosure K₁) :=
    O.comap ((σ₀ : 𝕂 →+* 𝕂).comp (φ : AlgebraicClosure K₁ →+* 𝕂))
  have hφc : ∀ c : K₁, φ (algebraMap K₁ (AlgebraicClosure K₁) c) = (c : 𝕂) := fun c => φ.commutes c
  obtain ⟨γ, hγ⟩ := CirclePlan.Curve.exists_conj_valuationSubring O₁ O₂ (by
    ext y
    rw [CirclePlan.Curve.mem_ringA, CirclePlan.Curve.mem_ringA]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      obtain ⟨c, rfl⟩ := CirclePlan.Curve.mem_Kr.mp h2
      show σ₀ (φ (algebraMap K₁ (AlgebraicClosure K₁) c)) ∈ O
      have : φ (algebraMap K₁ (AlgebraicClosure K₁) c) ∈ O := h1
      rw [hφc] at this ⊢; exact (hagree c).1 this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      obtain ⟨c, rfl⟩ := CirclePlan.Curve.mem_Kr.mp h2
      show φ (algebraMap K₁ (AlgebraicClosure K₁) c) ∈ O
      have : σ₀ (φ (algebraMap K₁ (AlgebraicClosure K₁) c)) ∈ O := h1
      rw [hφc] at this ⊢; exact (hagree c).2 this)
  -- `τ = φ γ⁻¹ φ⁻¹` fixes `K(ρ)`
  let τ : Gal m₁ m₂ m₃ := ((φ.symm.trans (γ⁻¹)).trans φ).restrictScalars (Kzx m₁ m₂ m₃)
  have hτ : ∀ x, τ x ∈ O ↔ σ₀ x ∈ O := by
    intro x
    have h1 := congrArg (fun S : ValuationSubring (AlgebraicClosure K₁) => φ.symm x ∈ S) hγ
    have h2 : φ (CirclePlan.Curve.ginv γ (φ.symm x)) ∈ O ↔ σ₀ (φ (φ.symm x)) ∈ O := Iff.of_eq h1
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2
  have hτρ : τ ρ = ρ := by
    have hρK : ρ ∈ K₁ := IntermediateField.mem_adjoin_simple_self _ ρ
    show φ (γ⁻¹ (φ.symm ρ)) = ρ
    have e1 : φ.symm ρ = algebraMap K₁ (AlgebraicClosure K₁) ⟨ρ, hρK⟩ := by
      rw [AlgEquiv.symm_apply_eq]; exact (hφc ⟨ρ, hρK⟩).symm
    rw [e1, AlgEquiv.commutes, hφc]
  have hτρ' : τ⁻¹ ρ = ρ := by
    rw [AlgEquiv.aut_inv]
    conv_lhs => rw [← hτρ]
    exact τ.symm_apply_apply ρ
  refine ⟨σ₀ * τ⁻¹, ?_, fun x => ?_⟩
  · rw [AlgEquiv.mul_apply, hτρ', hσ₀]
  · rw [AlgEquiv.mul_apply, ← hτ, AlgEquiv.aut_inv, τ.apply_symm_apply]


/-- `z − 1` in `K̄` -/
theorem zL_sub_one_eq {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) :
    ((zL ED s - 1 : LField ED s) : 𝕂) = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (QP.zm1 m₁ m₂ m₃) := by
  have hz : QP.zm1 m₁ m₂ m₃ = (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) - 1 := by
    rw [QP.zm1, map_sub, map_one]; rfl
  rw [hz, map_sub, map_one]
  rfl

/-- **a decomposition element of the refinement fixes `K(λ_s)`** (it preserves the polar vector, so it fixes the
polar eigenform: `relabel_i₀` twice) -/
theorem dec_fixes (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀)
    {O : ValuationSubring 𝕂} {g : Gal m₁ m₂ m₃} (hg : ∀ x, x ∈ O ↔ (g⁻¹ : Gal m₁ m₂ m₃) x ∈ Och m₁ m₂ m₃)
    {s : Fin ED.n} (hr : ∀ h ∈ Hgen QM.T, (g⁻¹ : Gal m₁ m₂ m₃) (ED.lam s (toBar h)) = ED.lam i₀ (toBar h))
    {Yb : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hYb : Yb ∈ Hgen QM.T)
    (hint : ∀ a, S3.PV.val (S3.PV.φ (S3.PV.ι (Yb a))) ≤ 1) (hnot : ED.lam s (toBar Yb) ∉ O)
    {σ : Gal m₁ m₂ m₃} (hσ : ∀ x, σ x ∈ O ↔ x ∈ O) : ∀ x ∈ eigenField ED s, σ x = x := by
  obtain ⟨t, ht⟩ := QInt.conj_perm ED hd σ s
  have hnot' : ED.lam t (toBar Yb) ∉ O := by
    rw [← ht Yb hYb]; intro h; exact hnot ((hσ _).1 h)
  have hr' := relabel_i₀ QM SD ED hd i₀ hpol hg hYb hint hnot'
  have hfix : ∀ c ∈ {c | ∃ h ∈ Hgen QM.T, c = ED.lam s (toBar h)}, σ c = (1 : Gal m₁ m₂ m₃) c := by
    rintro _ ⟨h, hh, rfl⟩
    rw [ht h hh, AlgEquiv.one_apply]
    apply (g⁻¹ : Gal m₁ m₂ m₃).injective
    rw [hr' h hh, hr h hh]
  intro x hx
  exact agree_adjoin σ 1 _ hfix x hx

/-- membership in the maximal ideal is preserved by a decomposition element -/
theorem val_lt_one_iff_of_dec {O : ValuationSubring 𝕂} {σ : Gal m₁ m₂ m₃} (hσ : ∀ x, σ x ∈ O ↔ x ∈ O)
    (x : 𝕂) : O.valuation (σ x) < 1 ↔ O.valuation x < 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have hσx : σ x ≠ 0 := fun h => hx (σ.injective (h.trans (map_zero σ).symm))
  rw [CirclePlan.Curve.valuation_lt_one_iff_inv O hσx, CirclePlan.Curve.valuation_lt_one_iff_inv O hx,
    ← map_inv₀, hσ]


set_option maxHeartbeats 2000000 in
/-- **(b)**: at a datum at which `λ_s` has a pole, every nonzero element of `𝕃_s` has a power of `w(z − 1)` as
value (`P_*` is unramified over `z = 1`) -/
theorem perBranch_b (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀) (Δ : Finset (Fin ED.n))
    (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) (hQ4 : ⌊QM.T.A.mass * Q⌋₊ = Q / 4)
    (hdet : (GA QM.T Q clC).det ≠ 0) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hU : fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q)
    {κ : Trio.KT m₁ m₂ m₃ →+* 𝕂} {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : 𝕂 →+* Ω}
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation Ω Γ} (hD : SDatum QM.T Q κ ι ψb w)
    (s : Fin ED.n) (hpole : 1 < w (ψb (lamT ED s κ (fieldXRange QM.T Q lo hi c))))
    (x : LField ED s) (hx : x ≠ 0) :
    ∃ k : ℤ, w (ψb (x : 𝕂)) = w (ψb ((zL ED s - 1 : LField ED s) : 𝕂)) ^ k := by
  classical
  obtain ⟨O, g, hO, hg, hr, hL, Yb, hYb, hint, hnot⟩ :=
    datum_setup QM SD ED hd i₀ hpol Δ Q hG hQ4 hdet lo hi c hU hD s hpole
  set tL : LField ED s := zL ED s - 1 with htLdef
  have htL0 : tL ≠ 0 := by
    intro h0
    apply zL_transcendental ED s
    rw [sub_eq_zero.1 h0]; exact isAlgebraic_one
  have hzw := zL_inv_not_mem ED s Q hD
  have hcoeinv : ∀ y : LField ED s, ((y⁻¹ : LField ED s) : 𝕂) = (y : 𝕂)⁻¹ := fun y => by simp
  have htinv : ((tL⁻¹ : LField ED s) : 𝕂) ∉ O := by
    rw [hL]; intro h; apply hzw
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ← hcoeinv]; exact h
  let i : LField ED s →+* 𝕂 := (LField ED s).val.toRingHom
  let A : ValuationSubring (LField ED s) := O.comap i
  let P : CirclePlan.Curve.Place (LField ED s) := ⟨A, fun c' => by
      show i (algebraMap ℂ (LField ED s) c') ∈ O
      rw [show i (algebraMap ℂ (LField ED s) c') = algebraMap ℂ 𝕂 c' from (LField ED s).val.commutes c']
      exact const_mem hO c',
    fun htop => htinv (show tL⁻¹ ∈ A from htop ▸ ValuationSubring.mem_top _)⟩
  have := LField_finite ED s
  obtain ⟨v, hv, hvA⟩ := CirclePlan.Curve.exists_normalized (zL_transcendental ED s) P
  have hvmem : ∀ y : LField ED s, v y ≤ 1 ↔ (y : 𝕂) ∈ O := fun y => by
    rw [← Valuation.mem_valuationSubring_iff, hvA]; rfl
  have hv0 : ∀ y : LField ED s, y ≠ 0 → v y ≠ 0 := fun y hy => (Valuation.ne_zero_iff v).2 hy
  -- `v`-units are `O`-units and `W`-units
  have hunitO : ∀ y : LField ED s, v y = 1 → O.valuation (y : 𝕂) = 1 := by
    intro y hy
    have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact zero_ne_one hy
    have h1 := (hvmem y).1 hy.le
    have h2 := (hvmem y⁻¹).1 (by rw [map_inv₀, hy, inv_one])
    rw [hcoeinv] at h2
    rw [← ValuationSubring.valuation_le_one_iff] at h1 h2
    rw [map_inv₀] at h2
    have h0 : O.valuation (y : 𝕂) ≠ 0 := (Valuation.ne_zero_iff _).2 (by exact_mod_cast hy0)
    exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2)
  have hunitW : ∀ y : LField ED s, v y = 1 → w (ψb (y : 𝕂)) = 1 := by
    intro y hy
    have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact zero_ne_one hy
    have h1 := (hL y).1 ((hvmem y).1 hy.le)
    have h2 := (hL y⁻¹).1 ((hvmem y⁻¹).1 (by rw [map_inv₀, hy, inv_one]))
    rw [hcoeinv, map_inv₀, map_inv₀] at h2
    have h0 : w (ψb (y : 𝕂)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero ψb).2 (by exact_mod_cast hy0))
    exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2)
  -- `e = ord(z − 1)`
  set e : ℤ := -WithZero.log (v tL) with hedef
  have hvt : v tL = WithZero.exp (-e) := by rw [hedef, neg_neg, WithZero.exp_log (hv0 _ htL0)]
  have htO : (tL : 𝕂) ∈ O := by
    rw [hL]
    by_contra hc
    push Not at hc
    apply hzw
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hc.le
  have he1 : 1 ≤ e := by
    have h1 : v tL ≤ 1 := (hvmem tL).2 htO
    have h2 : ¬ v tL⁻¹ ≤ 1 := fun h => htinv ((hvmem _).1 h)
    rw [map_inv₀, hvt, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_one_iff] at h2
    omega
  have he : e = 1 := by
    by_contra hne
    have he2 : 2 ≤ e.toNat := by omega
    have heN : (e.toNat : ℤ) = e := Int.toNat_of_nonneg (by omega)
    set p := e.toNat.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨n, hn⟩ : p ∣ e.toNat := Nat.minFac_dvd _
    obtain ⟨π, hπ⟩ := hv (WithZero.exp (-1))
    have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq ((tL : 𝕂)) hp.pos
    have hρ' : ρ ^ p = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (QP.zm1 m₁ m₂ m₃) := hρ.trans (zL_sub_one_eq ED s)
    set y : 𝕂 := ρ / (π : 𝕂) ^ n with hydef
    have hu : v (tL / π ^ e.toNat) = 1 := by
      rw [map_div₀, map_pow, hvt, hπ, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_eq_one,
        nsmul_eq_mul, heN]
      ring
    have hyp : y ^ p = ((tL / π ^ e.toNat : LField ED s) : 𝕂) := by
      rw [hydef, div_pow, hρ, ← pow_mul]
      push_cast
      rw [hn, mul_comm n p]
    have hVy : O.valuation y = 1 := by
      have h1 : O.valuation y ^ p = 1 := by rw [← map_pow, hyp, hunitO _ hu]
      exact (pow_eq_one_iff.1 h1).resolve_right hp.ne_zero
    have hyO : y ∈ O := (ValuationSubring.valuation_le_one_iff _ _).1 hVy.le
    have hyalg : IsAlgebraic (Rz m₁ m₂ m₃) y := by
      have hzR : (zBar m₁ m₂ m₃ - 1) ∈ Rz m₁ m₂ m₃ :=
        sub_mem (Algebra.subset_adjoin rfl) (one_mem _)
      have hρalg : IsAlgebraic (Rz m₁ m₂ m₃) ρ := by
        refine ⟨Polynomial.X ^ p - Polynomial.C ⟨_, hzR⟩, Polynomial.X_pow_sub_C_ne_zero hp.pos _, ?_⟩
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        rw [hρ]
        show ((zL ED s - 1 : LField ED s) : 𝕂) - (zBar m₁ m₂ m₃ - 1) = 0
        rw [sub_eq_zero]; rfl
      have hπalg : IsAlgebraic (Rz m₁ m₂ m₃) (π : 𝕂) := (mem_LField.1 π.2).2
      rw [hydef, div_eq_mul_inv]
      exact hρalg.mul (hπalg.pow n).inv
    have hz : O.valuation (zBar m₁ m₂ m₃ - 1) < 1 := by
      have e1 : zBar m₁ m₂ m₃ - 1 = (tL : 𝕂) := rfl
      rw [e1, CirclePlan.Curve.valuation_lt_one_iff_inv O (by exact_mod_cast htL0), ← hcoeinv]
      exact htinv
    obtain ⟨c₀, hc₀⟩ := exists_const_near O (const_mem hO) (zBar_transcendental (m₁ := m₁) (m₂ := m₂)
      (m₃ := m₃)) hz hyO hyalg
    have hc0 : c₀ ≠ 0 := by
      rintro rfl; rw [map_zero, sub_zero, hVy] at hc₀; exact lt_irrefl _ hc₀
    have hprim := Complex.isPrimitiveRoot_exp p hp.ne_zero
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
    obtain ⟨σ, hσρ, hσO⟩ := exists_dec_root hp hρ' hprim.pow_eq_one hO
    have hfix := dec_fixes QM SD ED hd i₀ hpol hg hr hYb hint hnot hσO
    have hσπ : σ (π : 𝕂) = π := hfix _ (mem_LField.1 π.2).1
    have hσc : σ (algebraMap ℂ 𝕂 c₀) = algebraMap ℂ 𝕂 c₀ := by
      rw [IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂, AlgEquiv.commutes]
    have hσy : σ (y - algebraMap ℂ 𝕂 c₀) = algebraMap ℂ 𝕂 ζ * y - algebraMap ℂ 𝕂 c₀ := by
      rw [map_sub, hσc, hydef, map_div₀, map_pow, hσρ, hσπ, mul_div_assoc]
    have h1 : O.valuation (algebraMap ℂ 𝕂 ζ * y - algebraMap ℂ 𝕂 c₀) < 1 := by
      rw [← hσy]; exact (val_lt_one_iff_of_dec hσO _).2 hc₀
    have h2 : O.valuation (algebraMap ℂ 𝕂 ζ * (y - algebraMap ℂ 𝕂 c₀)) < 1 := by
      rw [map_mul, val_const hO hζ0, one_mul]; exact hc₀
    have h3 : algebraMap ℂ 𝕂 ((ζ - 1) * c₀) =
        (algebraMap ℂ 𝕂 ζ * y - algebraMap ℂ 𝕂 c₀) - algebraMap ℂ 𝕂 ζ * (y - algebraMap ℂ 𝕂 c₀) := by
      rw [map_mul, map_sub, map_one]; ring
    have h4 : O.valuation (algebraMap ℂ 𝕂 ((ζ - 1) * c₀)) < 1 := by
      rw [h3]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
    have hζ1 : ζ ≠ 1 := hprim.ne_one hp.one_lt
    rw [val_const hO (mul_ne_zero (sub_ne_zero.2 hζ1) hc0)] at h4
    exact lt_irrefl _ h4
  -- the conclusion
  set m := WithZero.log (v x)
  have hvx : v x = WithZero.exp m := (WithZero.exp_log (hv0 _ hx)).symm
  refine ⟨-m, ?_⟩
  have hvu : v (x * tL ^ m) = 1 := by
    rw [map_mul, map_zpow₀, hvx, hvt, he, ← WithZero.exp_zsmul, ← WithZero.exp_add, WithZero.exp_eq_one,
      smul_eq_mul]
    ring
  have hW := hunitW _ hvu
  have ecoe : ((x * tL ^ m : LField ED s) : 𝕂) = (x : 𝕂) * (tL : 𝕂) ^ m := by push_cast; rfl
  rw [ecoe, map_mul, map_mul, map_zpow₀, map_zpow₀] at hW
  have ht0 : w (ψb (tL : 𝕂)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero ψb).2 (by exact_mod_cast htL0))
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left hW

end Sep

end S45

end Circle
