import P.QD.NormBridge
import P.QD.QD2Descent
import P.QD.QD2Minor
import P.Circle.Q29Statements

/-!
# QD/QD2Div — the step "Divisibility" of `lem:w3-norm`

`w3-norm.tex` l.123–129: *`L̂` divides `N^b` in `ℂ(T)[p]`. … The Plücker vector of `𝒰` stays primitive after the
substitution …; so some coordinate is a unit at `ϖ`, and the corresponding `r_U` fields among the `Z_κ` have a maximal
minor that is a unit at `ϖ`; by Cramer's rule `Y` is a combination of them with coefficients regular at `ϖ`.
Substituting these coefficients for the `γ_κ` in `(∏ λ(Z))^b = L·𝖰` … gives `ord_ϖ L̂ ≤ b ord_ϖ N`.*

**`psiL_dvd_norm`** (proved here): let `L` be Laurent-primitive with `L ∣ N(Y')^b` for every quarter field `Y'`
(the hypothesis of `QD.NormEstimateC`). Let `y` be a polynomial vector (in `T` and `x`; `T` is the variable `none`)
with values in `𝒰` after `z = T^Q` (`(algebraMap ∘ y) ∈ quarterUQ`), `ι` a lift of `z ↦ T^Q` to `K̄`, and
`N(y) = ∏_{s∈Δ} ℓ_s^ι(y) = n / Δ₂` with `n, Δ₂` polynomials. Then **`L(T^Q, x) ∣ n^b`** in `ℂ[T, x]`.

Proof (the source's, with every step made explicit):
* a polynomial basis `B` of `𝒰` (from `QD.exists_span_family`), its maximal minors `m κ` (Plücker coordinates), their
  gcd `g`, and `P κ = m κ / g`: the `P κ` have no common factor (`QD2Descent`'s hypothesis), hence neither have the
  `P κ(T^Q, x)` up to factors without `x` (`xfree_of_dvd_psi_family`, the conjugates under `T ↦ qT`);
* Cramer (`cramer_identity`): `P κ(T^Q,x) · y = Σ_i y_{κ i} · Z_{κ,i}(T^Q,x)` with `Z_{κ,i} = (k ↦ P (κ[i↦k]))`, a
  quarter field;
* `F(γ) = (∏_{s∈Δ} Σ_i γ_i λ_s(Z_{κ,i}))^b` has all its values at `γ ∈ ℂ^ρ` in `L·ℂ[z,x]` (the hypothesis, applied to
  the quarter field `Σ γ_i Z_{κ,i}`, with `QD.norm_poly`), hence all its coefficients (`QD.coeff_mem_of_eval_mem`);
* substituting `γ = y ∘ κ` after `ι`: `P κ(T^Q,x)^{|Δ| b} · n^b = L(T^Q,x) · (polynomial) · Δ₂^b`;
* a prime factor of `L(T^Q,x)` involves `x` (Laurent-primitivity, `isUnit_of_dvd_psi_of_xfree`), so it misses some
  `P κ(T^Q,x)`, and `dvd_of_dvd_mul_family` concludes.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD2

open QD S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kf" => Kzx m₁ m₂ m₃

theorem psi_eq_substTQ (Q : ℕ) (f : 𝒜) : psi Q f = substTQ Q f := rfl

theorem psi_injective {σ : Type*} {Q : ℕ} (hQ : 0 < Q) :
    Function.Injective (psi (σ := σ) Q) := by
  intro f g h
  apply (optionEquivLeft ℂ σ).injective
  apply Polynomial.expand_injective hQ
  rw [← psi_optionEquivLeft, ← psi_optionEquivLeft, h]

/-- the field map of `z ↦ T^Q` on `ℂ(z,x)` -/
def psiK (Q : ℕ) (hQ : 0 < Q) : Kf →+* Kf :=
  IsFractionRing.lift (A := 𝒜) (g := (algebraMap 𝒜 Kf).comp (psi Q).toRingHom)
    ((IsFractionRing.injective 𝒜 Kf).comp (psi_injective hQ))

theorem psiK_algebraMap {Q : ℕ} (hQ : 0 < Q) (f : 𝒜) :
    psiK Q hQ (algebraMap 𝒜 Kf f) = algebraMap 𝒜 Kf (psi Q f) := by
  rw [psiK, IsFractionRing.lift_algebraMap]
  rfl

/-- a lift of `z ↦ T^Q` restricts to `psiK` on `ℂ(z,x)` -/
theorem subst_lift_algebraMap {Q : ℕ} (hQ : 0 < Q) {ι : 𝕂 →+* 𝕂} (hι : IsSubstLift Q ι) (u : Kf) :
    ι (algebraMap Kf 𝕂 u) = algebraMap Kf 𝕂 (psiK Q hQ u) := by
  have : (ι.comp (algebraMap Kf 𝕂)) = (algebraMap Kf 𝕂).comp (psiK Q hQ) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors 𝒜)
    ext f
    · simp only [RingHom.comp_apply]
      have := hι (C f)
      simp only [polyBar] at this
      rw [this, psiK_algebraMap]
      rfl
    · simp only [RingHom.comp_apply]
      have := hι (X f)
      simp only [polyBar] at this
      rw [this, psiK_algebraMap]
      rfl
  exact congrArg (fun φ => φ u) this

/-- a linear form on `K̄^D` is the sum of its values on the unit vectors -/
theorem lam_eq_sum (l : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) (v : Idx m₁ m₂ m₃ → 𝕂) :
    l v = ∑ a, v a * l (Pi.single a 1) := by
  conv_lhs => rw [show v = ∑ a, v a • (Pi.single a 1 : Idx m₁ m₂ m₃ → 𝕂) by
    ext k; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp [map_smul]

/-- the transported form `ℓ^ι_s` -/
def lamT {T : Trio m₁ m₂ m₃} (ED : EigenData T) (ι : 𝕂 →+* 𝕂) (s : Fin ED.n) (v : Idx m₁ m₂ m₃ → 𝕂) : 𝕂 :=
  ∑ a, ι (ED.lam s (Pi.single a 1)) * v a

theorem lamT_add {T : Trio m₁ m₂ m₃} (ED : EigenData T) (ι : 𝕂 →+* 𝕂) (s : Fin ED.n) (v w : Idx m₁ m₂ m₃ → 𝕂) :
    lamT ED ι s (v + w) = lamT ED ι s v + lamT ED ι s w := by
  simp [lamT, mul_add, Finset.sum_add_distrib]

theorem lamT_smul {T : Trio m₁ m₂ m₃} (ED : EigenData T) (ι : 𝕂 →+* 𝕂) (s : Fin ED.n) (c : 𝕂)
    (v : Idx m₁ m₂ m₃ → 𝕂) : lamT ED ι s (c • v) = c * lamT ED ι s v := by
  simp only [lamT, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

theorem lamT_sum {T : Trio m₁ m₂ m₃} (ED : EigenData T) (ι : 𝕂 →+* 𝕂) (s : Fin ED.n) {J : Type*}
    (t : Finset J) (v : J → Idx m₁ m₂ m₃ → 𝕂) :
    lamT ED ι s (∑ j ∈ t, v j) = ∑ j ∈ t, lamT ED ι s (v j) := by
  simp only [lamT, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- on a substituted polynomial field, `ℓ^ι_s` is `ι ∘ λ_s` -/
theorem lamT_psi {T : Trio m₁ m₂ m₃} (ED : EigenData T) {Q : ℕ} {ι : 𝕂 →+* 𝕂} (hι : IsSubstLift Q ι)
    (s : Fin ED.n) (V : Idx m₁ m₂ m₃ → 𝒜) :
    lamT ED ι s (fun a => polyBar (psi Q (V a))) =
      ι (ED.lam s (toBar fun a => algebraMap 𝒜 Kf (V a))) := by
  rw [lam_eq_sum (ED.lam s), map_sum, lamT]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, psi_eq_substTQ, ← hι, mul_comm]
  rfl


/-- a polynomial basis of `𝒰` made of quarter fields -/
theorem exists_poly_basis (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) :
    ∃ (ρ : ℕ) (B : Fin ρ → Idx m₁ m₂ m₃ → 𝒜),
      Submodule.span Kf (Set.range fun j a => algebraMap 𝒜 Kf (B j a)) = quarterU ED Δ ∧
      LinearIndependent Kf (fun j a => algebraMap 𝒜 Kf (B j a)) ∧ ∀ j, QField QM ED Δ (B j) := by
  obtain ⟨r, Y, hspan, hYQ⟩ := exists_span_family QM ED Δ
  set v : Fin r → Idx m₁ m₂ m₃ → Kf := fun j a => algebraMap 𝒜 Kf (Y j a)
  obtain ⟨κ', a', ha', hsp, hli⟩ := exists_linearIndependent' Kf v
  have : Finite κ' := Finite.of_injective a' ha'
  obtain ⟨ρ, ⟨e⟩⟩ := Finite.exists_equiv_fin κ'
  refine ⟨ρ, fun j => Y (a' (e.symm j)), ?_, ?_, fun j => hYQ _⟩
  · have : (Set.range fun j a => algebraMap 𝒜 Kf (Y (a' (e.symm j)) a)) = Set.range (v ∘ a') := by
      ext w; constructor
      · rintro ⟨j, rfl⟩; exact ⟨e.symm j, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨e k, by simp [v]⟩
    rw [this, hsp]; exact hspan
  · exact hli.comp _ e.symm.injective

theorem xfree_aeval_X_none (g : Polynomial ℂ) : XFree (Polynomial.aeval (X none : 𝒜) g) := by
  classical
  intro a ha
  rw [Polynomial.aeval_eq_sum_range] at ha
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ ha)
  rw [MvPolynomial.smul_eq_C_mul] at hi
  rcases Finset.mem_union.1 (vars_mul _ _ hi) with h1 | h1
  · rw [vars_C] at h1; simp at h1
  · have := vars_pow (X none : 𝒜) i h1
    rw [vars_X] at this
    simp at this

theorem aeval_X_none_ne_zero {g : Polynomial ℂ} (hg : g ≠ 0) : Polynomial.aeval (X none : 𝒜) g ≠ 0 := by
  intro h
  apply hg
  apply Polynomial.funext
  intro t
  have := congrArg (MvPolynomial.aeval (R := ℂ) (fun _ : ZX m₁ m₂ m₃ => t)) h
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, map_zero, Polynomial.coe_aeval_eq_eval] at this
  rw [this, Polynomial.eval_zero]

/-- **the step "Divisibility" of `lem:w3-norm`**: `L(T^Q, x) ∣ n^b` for the norm `n / Δ₂` of a polynomial section
`y` with values in `𝒰` after the substitution -/
theorem psiL_dvd_norm {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) {L : 𝒜} (hL : LaurentPrimitive L) {b : ℕ}
    (hdiv : ∀ Y, QField QM ED Δ Y → ∀ P : 𝒜,
      polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap 𝒜 Kf (Y a)) → L ∣ P ^ b)
    {Q : ℕ} (hQ : 0 < Q) {ι : 𝕂 →+* 𝕂} (hι : IsSubstLift Q ι)
    (y : Idx m₁ m₂ m₃ → 𝒜) (hy : (fun a => algebraMap 𝒜 Kf (y a)) ∈ quarterUQ ED Δ Q)
    (n Δ₂ : 𝒜) (hn : (∏ s ∈ Δ, lamT ED ι s (fun a => polyBar (y a))) * polyBar Δ₂ = polyBar n) :
    psi Q L ∣ n ^ b := by
  classical
  have hL0 : L ≠ 0 := by rintro rfl; exact hL.1 (dvd_zero _)
  obtain ⟨ρ, B, hBspan, hBli, hBQ⟩ := exists_poly_basis QM ED Δ
  -- the Plücker coordinates `m κ`, their gcd `g`, and `P κ = m κ / g`
  set m : (Fin ρ → Idx m₁ m₂ m₃) → 𝒜 := minorAt B with hm_def
  have hmK : ∀ κ, algebraMap 𝒜 Kf (m κ) = minorAt (fun j a => algebraMap 𝒜 Kf (B j a)) κ :=
    fun κ => minorAt_map (algebraMap 𝒜 Kf) B κ
  obtain ⟨κ₀, hκ₀⟩ := exists_minorAt_ne_zero _ hBli
  have hm0 : m κ₀ ≠ 0 := by
    intro h; apply hκ₀; rw [← hmK, h, map_zero]
  obtain ⟨g, hg, hg'⟩ := exists_gcd_family Finset.univ m
  have hg0 : g ≠ 0 := by rintro rfl; exact hm0 (zero_dvd_iff.1 (hg κ₀ (Finset.mem_univ _)))
  choose P hP using fun κ => hg κ (Finset.mem_univ κ)
  have hP0 : P κ₀ ≠ 0 := by rintro h; apply hm0; rw [hP, h, mul_zero]
  have hPcop : ∀ d, (∀ κ, d ∣ P κ) → XFree d := by
    intro d hd
    have h1 : d * g ∣ g := hg' _ fun κ _ => by
      rw [hP κ, mul_comm d g]; exact mul_dvd_mul_left g (hd κ)
    obtain ⟨c, hc⟩ := h1
    have h2 : d * c = 1 := by
      apply mul_left_cancel₀ hg0
      rw [mul_one]
      calc g * (d * c) = d * g * c := by ring
        _ = g := hc.symm
    obtain ⟨r, -, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 (isUnit_iff_exists_inv.2 ⟨c, h2⟩)
    intro a ha; rw [vars_C] at ha; simp at ha
  have hdesc := xfree_of_dvd_psi_family hQ P ⟨κ₀, hP0⟩ hPcop
  -- the contracted fields `Z κ i`
  set Z : (Fin ρ → Idx m₁ m₂ m₃) → Fin ρ → Idx m₁ m₂ m₃ → 𝒜 :=
    fun κ i k => P (Function.update κ i k) with hZ_def
  have hgK : algebraMap 𝒜 Kf g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective 𝒜 Kf)).2 hg0
  have hZK : ∀ κ i, (fun k => algebraMap 𝒜 Kf (Z κ i k)) = (algebraMap 𝒜 Kf g)⁻¹ •
      ∑ j, algebraMap 𝒜 Kf (Matrix.adjugate (Matrix.of fun j i => B j (κ i)) i j) •
        (fun k => algebraMap 𝒜 Kf (B j k)) := by
    intro κ i; funext k
    have h1 := minorAt_update_eq_sum B κ i k
    have h2 := hP (Function.update κ i k)
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ hgK, ← map_mul]
    simp only [Z]
    rw [← h2, hm_def, h1, map_sum]
    simp [map_mul]
  have hZQ : ∀ κ i, QField QM ED Δ (Z κ i) := by
    intro κ i
    have hmem : (fun k => algebraMap 𝒜 Kf (Z κ i k)) ∈ quarterU ED Δ := by
      rw [hZK]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
      rw [← hBspan]; exact Submodule.subset_span ⟨j, rfl⟩
    exact ⟨quarterU_le_Hgen ED Δ hmem, hmem⟩
  -- the section lies in the span of the substituted basis
  set Bp : Fin ρ → Idx m₁ m₂ m₃ → Kf := fun j a => algebraMap 𝒜 Kf (psi Q (B j a)) with hBp_def
  have hyspan : (fun a => algebraMap 𝒜 Kf (y a)) ∈ Submodule.span Kf (Set.range Bp) := by
    refine Submodule.span_le.2 ?_ hy
    rintro _ ⟨Yp, hYp, rfl⟩
    rw [← hBspan, Submodule.mem_span_range_iff_exists_fun] at hYp
    obtain ⟨β, hβ⟩ := hYp
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun j => psiK Q hQ (β j), funext fun a => ?_⟩
    have := congrFun hβ a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [← psi_eq_substTQ, ← psiK_algebraMap hQ, ← this, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, psiK_algebraMap hQ]
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun Kf).1 hyspan
  have hyα : ∀ k, (∑ j, α j * Bp j k) = algebraMap 𝒜 Kf (y k) := fun k => by
    have := congrFun hα k
    simpa [Finset.sum_apply, smul_eq_mul] using this
  have hBpm : ∀ κ, minorAt Bp κ = algebraMap 𝒜 Kf (psi Q (m κ)) := fun κ => by
    have := minorAt_map ((algebraMap 𝒜 Kf).comp (psi Q).toRingHom) B κ
    simp only [RingHom.comp_apply] at this
    exact this.symm
  -- Cramer, then division by `g`
  have hpg : algebraMap 𝒜 Kf (psi Q g) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝒜 Kf)).2
      (fun h => hg0 (psi_injective hQ (by rw [h, map_zero])))
  have hcr : ∀ κ k, algebraMap 𝒜 Kf (psi Q (P κ)) * algebraMap 𝒜 Kf (y k) =
      ∑ i, algebraMap 𝒜 Kf (y (κ i)) * algebraMap 𝒜 Kf (psi Q (Z κ i k)) := by
    intro κ k
    have h := cramer_identity Bp α κ k
    simp only [hyα, hBpm, hP, map_mul] at h
    apply mul_left_cancel₀ hpg
    rw [← mul_assoc, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Z]; ring
  -- transport to `K̄` and apply the forms
  set yb : Idx m₁ m₂ m₃ → 𝕂 := fun a => polyBar (y a) with hyb_def
  have hlam : ∀ κ (s : Fin ED.n), polyBar (psi Q (P κ)) * lamT ED ι s yb =
      ∑ i, yb (κ i) * ι (ED.lam s (toBar fun k => algebraMap 𝒜 Kf (Z κ i k))) := by
    intro κ s
    have hvec : polyBar (psi Q (P κ)) • yb =
        ∑ i, yb (κ i) • (fun k => polyBar (psi Q (Z κ i k))) := by
      funext k
      have := congrArg (algebraMap Kf 𝕂) (hcr κ k)
      simp only [map_mul, map_sum] at this
      rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact this
    have := congrArg (lamT ED ι s) hvec
    rw [lamT_smul, lamT_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lamT_smul, lamT_psi ED hι]
  -- the identity `N(Z)^b · g(z) = L · R` (interpolation, `QD.dividesPow_of`), transported by `ι`
  have hfam : ∀ κ, ∃ c₁ : 𝒜, XFree c₁ ∧ c₁ ≠ 0 ∧
      psi Q L ∣ (c₁ * psi Q (P κ) ^ (Δ.card * b)) * n ^ b := by
    intro κ
    obtain ⟨g₁, R, hg₁, hR⟩ := dividesPow_of hΔ (Z κ) (hZQ κ) L b hdiv
    set g₁' : 𝒜 := Polynomial.aeval (X none : 𝒜) g₁
    have hev := congrArg (fun F => MvPolynomial.eval (fun i => yb (κ i)) (MvPolynomial.map ι F)) hR
    simp only [map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, map_pow] at hev
    have hι' : ∀ f : 𝒜, ι (polyBar f) = polyBar (psi Q f) := fun f => by
      rw [psi_eq_substTQ]; exact hι f
    rw [hι', hι'] at hev
    have hN : MvPolynomial.eval (fun i => yb (κ i)) (MvPolynomial.map ι (normPoly ED Δ (Z κ))) =
        polyBar (psi Q (P κ)) ^ Δ.card * ∏ s ∈ Δ, lamT ED ι s yb := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      simp only [normPoly, map_prod, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [hlam κ s]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hRw : MvPolynomial.eval (fun i => yb (κ i)) (MvPolynomial.map ι (MvPolynomial.map
        ((algebraMap Kf 𝕂).comp (algebraMap 𝒜 Kf)) R)) =
        polyBar (MvPolynomial.eval₂ (psi Q).toRingHom (fun i => y (κ i)) R) := by
      rw [MvPolynomial.map_map, MvPolynomial.eval_map]
      have hc : ι.comp ((algebraMap Kf 𝕂).comp (algebraMap 𝒜 Kf)) =
          (polyBarHom (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp (psi Q).toRingHom := by
        ext f
        · simp only [RingHom.comp_apply]; exact hι' (C f)
        · simp only [RingHom.comp_apply]; exact hι' (X _)
      rw [hc, ← polyBarHom_apply, MvPolynomial.eval₂_comp_left]
      rfl
    rw [hN, hRw] at hev
    set w : 𝒜 := MvPolynomial.eval₂ (psi Q).toRingHom (fun i => y (κ i)) R
    have hg₁'0 : g₁' ≠ 0 := aeval_X_none_ne_zero hg₁
    refine ⟨psi Q g₁', xfree_psi Q (xfree_aeval_X_none g₁),
      fun h => hg₁'0 (psi_injective hQ (by rw [h, map_zero])), ⟨w * Δ₂ ^ b, ?_⟩⟩
    apply polyBar_injective
    simp only [polyBar_mul, polyBar_pow]
    rw [← hn]
    calc polyBar (psi Q g₁') * polyBar (psi Q (P κ)) ^ (Δ.card * b) *
          ((∏ s ∈ Δ, lamT ED ι s yb) * polyBar Δ₂) ^ b
        = polyBar (psi Q g₁') * (polyBar (psi Q (P κ)) ^ Δ.card *
            ∏ s ∈ Δ, lamT ED ι s yb) ^ b * polyBar Δ₂ ^ b := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ = polyBar (psi Q L) * polyBar w * polyBar Δ₂ ^ b := by rw [hev]
      _ = polyBar (psi Q L) * (polyBar w * polyBar Δ₂ ^ b) := by ring
  choose c₁ hc₁x hc₁0 hc₁ using hfam
  have hψL0 : psi Q L ≠ 0 := fun h => hL0 (psi_injective hQ (by rw [h, map_zero]))
  refine dvd_of_dvd_mul_family (fun κ => c₁ κ * psi Q (P κ) ^ (Δ.card * b)) hψL0 ?_ hc₁
  intro π hπ hπL
  have hπx : ¬ XFree π := fun hx =>
    hπ.not_isUnit (isUnit_of_dvd_psi_of_xfree hQ hL.1 hL.2 hπL hx)
  have : ¬ ∀ κ, π ∣ psi Q (P κ) := fun h => hπx (hdesc π h)
  push_neg at this
  obtain ⟨κ, hκ⟩ := this
  refine ⟨κ, fun h => ?_⟩
  rcases hπ.dvd_or_dvd h with h1 | h1
  · exact hπx (xfree_of_dvd (hc₁x κ) (hc₁0 κ) h1)
  · exact hκ (hπ.dvd_of_dvd_pow h1)

end Circle.QD2
