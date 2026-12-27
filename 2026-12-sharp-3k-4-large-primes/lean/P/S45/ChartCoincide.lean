import P.S45.PoleAtS0
import P.S3.PolarIIGeneric
import P.S3.PolarIIEps
import P.S3.PolarI2

/-!
# S45/ChartCoincide — "the local lattices coincide" (`ChartCoincideAt0`, clause (c) of `PolarPairVal0`)

Source: w2-a6.tex, proof of `lem:w2-polar` (a), l.866–867 ("As `z − 1` is a local parameter at `T_n`, this lattice
is the same for all `n ∈ 𝒮` after identifying the parameter `s`"); w2-a7.tex l.659.

* `val_substA_eq`: for a datum `(ι, w)` on `F = ℂ(p)(T)` trivial on `ℂ(p)` and centred at `ζ^n`, the value of a
  substituted polynomial is `w(T − ζ^n)` to the root multiplicity at `ζ^n` of (the polynomial part of) `f(T^Q, Gᵀp)`;
  so the valuation-ring test on `ℂ(z,x)` depends only on `n` (`val_le_iff_of_data`).
* `jN`: the datum built from the polar chart (`S3.PII`): `T ↦ τ` (`τ^Q = 1 + s`, `τ ≡ ζ^n`), `p ↦ P = ε(p(T,x))`;
  `jN_substA`: `jN (f(T^Q, Gᵀp)) = φ(ι f)`, independent of `n` (`eps_pOfX`; injectivity from `P_generic`).
* **`chartCoincideAt0_of`**: under the digit bound for the points of `𝒮` (`hn`), `ChartCoincideAt0 T Q L`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

/-! ### the substitution at the level of Laurent polynomials -/

section laurent

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)

/-- `f ↦ f(T^Q, Gᵀp)` with values in `ℂ(p)[T, T⁻¹]` -/
def substL : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* LaurentPolynomial (Fp m₁ m₂ m₃) :=
  eval₂Hom ((LaurentPolynomial.C).comp (algebraMap ℂ (Fp m₁ m₂ m₃))) fun o =>
    Option.elim o (LaurentPolynomial.T 1 ^ Q) fun a =>
      ∑ a', LaurentPolynomial.C (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) (X a')) *
        gridL T Q cl a' a

theorem substA_eq_substL (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    substA T Q cl f = algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃) (substL T Q cl f) := by
  have : substA T Q cl = (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)).comp (substL T Q cl) := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
    · simp [substA, substL, cC, cF]
    · rcases o with _ | a
      · simp [substA, substL, TF]
        rw [← map_pow, LaurentPolynomial.T_pow, mul_one]
      · simp [substA, substL, xA, pF, GA, cF, map_sum]
  rw [this]; rfl

end laurent

/-! ### a datum centred at `ζ^n` reads off root multiplicities -/

section datum

variable {Ω : Type} [Field Ω] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {Q : ℕ} [NeZero Q] {n : ℕ}

theorem val_TF_eq (ι : FTA m₁ m₂ m₃ →+* Ω) (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) :
    w (ι TF) = 1 := by
  have e : ι TF = ι (cF (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n))) + ι (TF - cC (zeta Q ^ n)) := by
    rw [← ι.map_add]; congr 1; show _ = cC _ + (_ - cC _); ring
  have h1 : w (ι (cF (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n)))) = 1 :=
    ht _ ((map_ne_zero _).2 (pow_ne_zero _ zeta_ne))
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact hn), h1]

/-- **the value of a substituted polynomial** -/
theorem val_substL_eq (ι : FTA m₁ m₂ m₃ →+* Ω) (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1)
    {ℓ : LaurentPolynomial (Fp m₁ m₂ m₃)} {N : ℕ} {A : Polynomial (Fp m₁ m₂ m₃)}
    (hA : Polynomial.toLaurent A = ℓ * LaurentPolynomial.T N) (hA0 : A ≠ 0) :
    w (ι (algebraMap _ (FTA m₁ m₂ m₃) ℓ)) =
      w (ι (TF - cC (zeta Q ^ n))) ^ A.rootMultiplicity (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n)) := by
  have h := CirclePlan.Curve.val_poly_eq_pow (phiP ι) w (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n))
    (fun x hx => by rw [phiP_C]; exact ht x hx) (by rw [phiP_sub]; exact hn) A hA0
  rw [phiP_sub] at h
  have e : phiP ι A = ι (algebraMap _ (FTA m₁ m₂ m₃) ℓ) * ι TF ^ N := by
    have hT : (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃) (LaurentPolynomial.T N)) = TF ^ N := by
      rw [TF, ← map_pow, LaurentPolynomial.T_pow, mul_one]
    show ι (algebraMap _ _ (Polynomial.toLaurent A)) = _
    rw [hA, map_mul, map_mul, hT, map_pow]
  rw [e, map_mul, map_pow, val_TF_eq ι w ht hn, one_pow, mul_one] at h
  exact h

theorem TF_sub_ne (z : ℂ) : (TF - cC z : FTA m₁ m₂ m₃) ≠ 0 := by
  rw [TF_sub]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ?_
  rw [show (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) z) :
      LaurentPolynomial (Fp m₁ m₂ m₃)) = Polynomial.toLaurent (Polynomial.X - Polynomial.C (algebraMap ℂ _ z)) by
    simp]
  exact (map_ne_zero_iff _ Polynomial.toLaurent_injective).2 (Polynomial.X_sub_C_ne_zero _)

/-- one datum: the comparison of two substituted polynomials is that of their root multiplicities -/
theorem val_le_iff_rm (T : Trio m₁ m₂ m₃) (ι : FTA m₁ m₂ m₃ →+* Ω) (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1)
    {f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {Nf Ng : ℕ} {Af Ag : Polynomial (Fp m₁ m₂ m₃)}
    (hAf : Polynomial.toLaurent Af = substL T Q clA f * LaurentPolynomial.T Nf) (hAf0 : Af ≠ 0)
    (hAg : Polynomial.toLaurent Ag = substL T Q clA g * LaurentPolynomial.T Ng) (hAg0 : Ag ≠ 0) :
    w (ι (substA T Q clA f)) ≤ w (ι (substA T Q clA g)) ↔
      Ag.rootMultiplicity (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n)) ≤
        Af.rootMultiplicity (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n)) := by
  rw [substA_eq_substL, substA_eq_substL, val_substL_eq ι w ht hn hAf hAf0, val_substL_eq ι w ht hn hAg hAg0]
  have h0 : 0 < w (ι (TF - cC (zeta Q ^ n))) :=
    pos_iff_ne_zero.2 ((map_ne_zero w).2 ((map_ne_zero ι).2 (TF_sub_ne _)))
  exact pow_le_pow_iff_right_of_lt_one₀ h0 hn

/-- two data centred at the same point give the same comparison of substituted polynomials -/
theorem val_le_iff_of_data (T : Trio m₁ m₂ m₃) {Ω' : Type} [Field Ω'] {Γ' : Type}
    [LinearOrderedCommGroupWithZero Γ']
    (ι : FTA m₁ m₂ m₃ →+* Ω) (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1)
    (ι' : FTA m₁ m₂ m₃ →+* Ω') (w' : Valuation Ω' Γ')
    (ht' : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w' (ι' (cF x)) = 1) (hn' : w' (ι' (TF - cC (zeta Q ^ n))) < 1)
    (f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : substL T Q clA f ≠ 0) (hg : substL T Q clA g ≠ 0) :
    w (ι (substA T Q clA f)) ≤ w (ι (substA T Q clA g)) ↔
      w' (ι' (substA T Q clA f)) ≤ w' (ι' (substA T Q clA g)) := by
  obtain ⟨Nf, Af, hAf⟩ := LaurentPolynomial.exists_T_pow (substL T Q clA f)
  obtain ⟨Ng, Ag, hAg⟩ := LaurentPolynomial.exists_T_pow (substL T Q clA g)
  have hAf0 : Af ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero] at hAf
    exact hAf.elim hf (LaurentPolynomial.isUnit_T _).ne_zero
  have hAg0 : Ag ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero] at hAg
    exact hAg.elim hg (LaurentPolynomial.isUnit_T _).ne_zero
  rw [val_le_iff_rm T ι w ht hn hAf hAf0 hAg hAg0, val_le_iff_rm T ι' w' ht' hn' hAf hAf0 hAg hAg0]

end datum

/-! ### the datum of the polar chart at `T_n` -/

section chart

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]


/-- the inputs at `τ`: `P = ε(p(T, x))` -/
def Ptau {τ : (S3.PV.Ω m₁ m₂ m₃)} (hτ : τ ^ Q = 1 + (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))) : Idx m₁ m₂ m₃ → (S3.PV.Ω m₁ m₂ m₃) :=
  fun a => S3.PII.eps Q hτ (T.pOfX Q S3.IK.cl a)

variable {T Q}
variable {n : ℕ} (hne : ∀ a, (T.digitsOfArc Q S3.IK.cl a).Nonempty)
  (hn : ∀ l, n + Fintype.card (S3.PII.Al m₁ m₂ m₃ l) < (T.digitsOfList Q S3.IK.cl l).card)
  {τ : (S3.PV.Ω m₁ m₂ m₃)} (hτ : τ ^ Q = 1 + (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))) (hτn : (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (τ - algebraMap ℂ (S3.PV.Ω m₁ m₂ m₃) (zeta Q ^ n)) < 1)

include hne hn hτn in
theorem val_aeval_Ptau {F : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hF : F ≠ 0) : (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (aeval (Ptau T Q hτ) F) = 1 :=
  (S3.PII.P_generic T Q hne hn hτ hτn (Ptau T Q hτ) (S3.PII.eps_pOfX T Q hne hn hτ hτn)).2 F hF

include hne hn hτn in
theorem aeval_Ptau_injective :
    Function.Injective ((aeval (Ptau T Q hτ) : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] (S3.PV.Ω m₁ m₂ m₃)) :
      MvPolynomial (Idx m₁ m₂ m₃) ℂ →+* (S3.PV.Ω m₁ m₂ m₃)) := by
  refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
  by_contra h0
  have := val_aeval_Ptau hne hn hτ hτn h0
  have hF' : aeval (Ptau T Q hτ) F = 0 := hF
  rw [hF', map_zero] at this
  exact zero_ne_one this


/-- `ℂ(p) → Ω`, `p ↦ P` -/
def pHom : Fp m₁ m₂ m₃ →+* (S3.PV.Ω m₁ m₂ m₃) :=
  IsFractionRing.lift (aeval_Ptau_injective hne hn hτ hτn)

theorem pHom_alg (F : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    pHom hne hn hτ hτn (algebraMap _ (Fp m₁ m₂ m₃) F) = aeval (Ptau T Q hτ) F :=
  IsFractionRing.lift_algebraMap _ _

theorem pHom_C (z : ℂ) : pHom hne hn hτ hτn (algebraMap ℂ (Fp m₁ m₂ m₃) z) = algebraMap ℂ (S3.PV.Ω m₁ m₂ m₃) z := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃), pHom_alg,
    MvPolynomial.algebraMap_eq, aeval_C]

theorem val_pHom {x : Fp m₁ m₂ m₃} (hx : x ≠ 0) : (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (pHom hne hn hτ hτn x) = 1 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Idx m₁ m₂ m₃) ℂ) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  rw [map_div₀, pHom_alg, pHom_alg, map_div₀, val_aeval_Ptau hne hn hτ hτn ha0,
    val_aeval_Ptau hne hn hτ hτn hb0, div_one]

include hτ in
theorem tau_ne_zero : τ ≠ 0 := by
  rintro rfl
  have h := S3.PI.one_add_unit (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  rw [← hτ, zero_pow (NeZero.ne Q), map_zero] at h
  exact zero_ne_one h

include hτ in
theorem tau_sub_ne (z : ℂ) (hz : z ^ Q = 1) : τ - algebraMap ℂ (S3.PV.Ω m₁ m₂ m₃) z ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  have : (1 : (S3.PV.Ω m₁ m₂ m₃)) + (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 1 := by rw [← hτ, h, ← map_pow, hz, map_one]
  exact S3.PV.sΩ_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (by linear_combination this)

/-- `ℂ(p)[T,T⁻¹] → Ω`, `T ↦ τ` -/
def lN : LaurentPolynomial (Fp m₁ m₂ m₃) →+* (S3.PV.Ω m₁ m₂ m₃) :=
  LaurentPolynomial.eval₂ (pHom hne hn hτ hτn) (Units.mk0 τ (tau_ne_zero hτ))

theorem lN_C (x : Fp m₁ m₂ m₃) : lN hne hn hτ hτn (LaurentPolynomial.C x) = pHom hne hn hτ hτn x := by
  simp [lN]

theorem lN_T : lN hne hn hτ hτn (LaurentPolynomial.T 1) = τ := by
  simp [lN]

theorem lN_injective : Function.Injective (lN hne hn hτ hτn) := by
  refine (injective_iff_map_eq_zero _).2 fun ℓ hℓ => ?_
  by_contra h0
  obtain ⟨N, A, hA⟩ := LaurentPolynomial.exists_T_pow ℓ
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero] at hA
    exact hA.elim h0 (LaurentPolynomial.isUnit_T _).ne_zero
  set φ' : Polynomial (Fp m₁ m₂ m₃) →+* (S3.PV.Ω m₁ m₂ m₃) := (lN hne hn hτ hτn).comp Polynomial.toLaurent
  have hc : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (φ' (Polynomial.C x)) = 1 := fun x hx => by
    simp only [φ', RingHom.comp_apply, Polynomial.toLaurent_C, lN_C]; exact val_pHom hne hn hτ hτn hx
  have hφX : φ' (Polynomial.X - Polynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n))) =
      τ - algebraMap ℂ (S3.PV.Ω m₁ m₂ m₃) (zeta Q ^ n) := by
    simp only [φ', RingHom.comp_apply, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, lN_C, lN_T,
      pHom_C]
  have h := CirclePlan.Curve.val_poly_eq_pow φ' (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n)) hc
    (by rw [hφX]; exact hτn) A hA0
  have hne0 : (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (φ' A) ≠ 0 := by
    rw [h, hφX]
    refine pow_ne_zero _ ((map_ne_zero _).2 (tau_sub_ne hτ _ ?_))
    rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
  apply hne0
  show (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (lN hne hn hτ hτn (Polynomial.toLaurent A)) = 0
  rw [hA, map_mul, hℓ, zero_mul, map_zero]

/-- **the datum of the polar chart at `T_n`**: `ℂ(p)(T) → Ω`, `T ↦ τ`, `p ↦ P` -/
def jN : FTA m₁ m₂ m₃ →+* (S3.PV.Ω m₁ m₂ m₃) := IsFractionRing.lift (lN_injective hne hn hτ hτn)

theorem jN_alg (ℓ : LaurentPolynomial (Fp m₁ m₂ m₃)) :
    jN hne hn hτ hτn (algebraMap _ (FTA m₁ m₂ m₃) ℓ) = lN hne hn hτ hτn ℓ :=
  IsFractionRing.lift_algebraMap _ _

theorem jN_cF (x : Fp m₁ m₂ m₃) : jN hne hn hτ hτn (cF x) = pHom hne hn hτ hτn x := by
  rw [cF, RingHom.comp_apply, jN_alg, lN_C]

theorem jN_TF : jN hne hn hτ hτn TF = τ := by rw [TF, jN_alg, lN_T]

theorem jN_ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (jN hne hn hτ hτn (cF x)) = 1 := fun x hx => by
  rw [jN_cF]; exact val_pHom hne hn hτ hτn hx

theorem jN_hn : (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (jN hne hn hτ hτn (TF - cC (zeta Q ^ n))) < 1 := by
  rw [(jN hne hn hτ hτn).map_sub, jN_TF, cC, RingHom.comp_apply, jN_cF, pHom_C]; exact hτn

theorem lN_T_int (u : ℤ) : lN hne hn hτ hτn (LaurentPolynomial.T u) = τ ^ u := by
  simp [lN, Units.val_zpow_eq_zpow_val]

theorem jN_GA (a' a : Idx m₁ m₂ m₃) :
    jN hne hn hτ hτn (GA T Q clA a' a) = if listOf a' = listOf a then
      ∑ u ∈ T.digitsOfArc Q S3.IK.cl a, algebraMap ℂ (S3.PV.Ω m₁ m₂ m₃) (S3.PII.gam T Q a' a u) * τ ^ u
      else 0 := by
  rw [GA, Matrix.of_apply, jN_alg, gridL]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, lN_C, pHom_C, lN_T_int]; rfl
  · exact map_zero _

set_option synthInstance.maxHeartbeats 400000 in
/-- **the chart datum on substituted polynomials is the chart map**, independent of `n` -/
theorem jN_substA (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    jN hne hn hτ hτn (substA T Q clA f) = S3.PV.φ (S3.PV.ι (algebraMap _ (Kzx m₁ m₂ m₃) f)) := by
  classical
  have key : (jN hne hn hτ hτn).comp (substA T Q clA) =
      S3.PV.φ.comp (S3.PV.ι.comp (algebraMap _ (Kzx m₁ m₂ m₃))) := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
    · rw [RingHom.comp_apply, substA, eval₂Hom_C, cC, RingHom.comp_apply, jN_cF, pHom_C,
        RingHom.comp_apply, RingHom.comp_apply, S3.PV.ι_alg]
      rw [show Circle.polarSubE (C z : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = algebraMap ℂ _ z from by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]]
      show _ = algebraMap (Kst m₁ m₂ m₃) (S3.PV.Ω m₁ m₂ m₃)
        (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) _ (algebraMap ℂ _ z))
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    · rcases o with _ | a
      · rw [RingHom.comp_apply, substA, eval₂Hom_X', Option.elim, map_pow, jN_TF, hτ,
          RingHom.comp_apply, RingHom.comp_apply, S3.PV.ι_alg]
        exact (S3.PI.φ_zsE).symm
      · rw [RingHom.comp_apply, substA, eval₂Hom_X', Option.elim, RingHom.comp_apply, RingHom.comp_apply,
          S3.PV.ι_alg]
        show jN hne hn hτ hτn (xA T Q clA a) = S3.PV.φ (S3.xsE a)
        rw [← S3.PII.eps_pOfX T Q hne hn hτ hτn (listOf a) ⟨a, rfl⟩, xA, map_sum]
        simp only [map_mul, jN_GA]
        have hp : ∀ a', jN hne hn hτ hτn (pF a') = Ptau T Q hτ a' := fun a' => by
          rw [pF, jN_cF, pHom_alg, aeval_X]
        simp only [hp, mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        rw [Finset.sum_subtype (Finset.univ.filter fun a' : Idx m₁ m₂ m₃ => listOf a' = listOf a)
          (p := fun a' => listOf a' = listOf a) (by simp)]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [mul_comm]; rfl
  exact congrArg (fun F : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* S3.PV.Ω m₁ m₂ m₃ => F f) key

end chart

/-! ### the valuation rings coincide -/

section main

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {L : ℕ}

theorem polyBar_ne_zero {h : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hh : h ≠ 0) : polyBar h ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective).2
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hh)

set_option synthInstance.maxHeartbeats 400000 in
/-- **a datum centred at a point of `𝒮` induces the chart's valuation ring on `ℂ(z,x)`** -/
theorem val_le_one_iff_chart (hne : ∀ a, (T.digitsOfArc Q S3.IK.cl a).Nonempty)
    (hS : ∀ n ∈ Finset.Icc 0 (⌊T.A.mass * Q⌋₊ - L), ∀ l,
      n + Fintype.card (S3.PII.Al m₁ m₂ m₃ l) < (T.digitsOfList Q S3.IK.cl l).card)
    {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f))
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (hn : ∃ n ∈ Finset.Icc 0 (⌊T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1)
    (y : Kzx m₁ m₂ m₃) :
    w (ψb (algebraMap _ (Kbar m₁ m₂ m₃) y)) ≤ 1 ↔ S3.PV.val (S3.PV.φ (S3.PV.ι y)) ≤ 1 := by
  obtain ⟨n, hnS, hn⟩ := hn
  obtain ⟨τ, hτ, hτn⟩ := S3.PII.exists_tau (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n
  have hnb := hS n hnS
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) y
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  by_cases hf0 : f = 0
  · subst hf0; simp
  have hpb : ∀ h : MvPolynomial (ZX m₁ m₂ m₃) ℂ, h ≠ 0 → substL T Q clA h ≠ 0 := by
    intro h hh h0
    have : ψb (polyBar h) = 0 := by rw [hc, substA_eq_substL, h0, map_zero, map_zero]
    exact polyBar_ne_zero hh ((map_eq_zero_iff ψb ψb.injective).1 this)
  have hιg : ι (substA T Q clA g) ≠ 0 := by
    rw [← hc]; exact (map_ne_zero_iff ψb ψb.injective).2 (polyBar_ne_zero hg0)
  have hjg : jN hne hnb hτ hτn (substA T Q clA g) ≠ 0 := by
    rw [substA_eq_substL, jN_alg]; exact (map_ne_zero_iff _ (lN_injective hne hnb hτ hτn)).2 (hpb g hg0)
  have e1 : ψb (algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) f / algebraMap _ _ g)) =
      ι (substA T Q clA f) / ι (substA T Q clA g) := by
    rw [map_div₀, map_div₀, ← hc, ← hc]; rfl
  have e2 : S3.PV.φ (S3.PV.ι (algebraMap _ (Kzx m₁ m₂ m₃) f / algebraMap _ _ g)) =
      jN hne hnb hτ hτn (substA T Q clA f) / jN hne hnb hτ hτn (substA T Q clA g) := by
    rw [map_div₀, map_div₀, jN_substA, jN_substA]
  rw [e1, e2, map_div₀, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero w).2 hιg)),
    div_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hjg))]
  exact val_le_iff_of_data T ι w ht hn (jN hne hnb hτ hτn) S3.PV.val (jN_ht hne hnb hτ hτn)
    (jN_hn hne hnb hτ hτn) f g (hpb f hf0) (hpb g hg0)

/-- **G1: "the local lattices coincide"** (`ChartCoincideAt0`), under the digit bound at the points of `𝒮` -/
theorem chartCoincideAt0_of (hne : ∀ a, (T.digitsOfArc Q S3.IK.cl a).Nonempty)
    (hS : ∀ n ∈ Finset.Icc 0 (⌊T.A.mass * Q⌋₊ - L), ∀ l,
      n + Fintype.card (S3.PII.Al m₁ m₂ m₃ l) < (T.digitsOfList Q S3.IK.cl l).card) :
    ChartCoincideAt0 T Q L := by
  intro Ω _ ι ψb hc Γ _ w ht hn Ω' _ ι' ψb' hc' Γ' _ w' ht' hn' y
  rw [val_le_one_iff_chart hne hS ι ψb hc w ht hn y, val_le_one_iff_chart hne hS ι' ψb' hc' w' ht' hn' y]

end main

end Sep

end S45

end Circle
