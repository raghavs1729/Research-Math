import P.QC.QC2CPStep3A

/-!
# QC/QC2CPStep3B — step 3 of `lem:w3-cp`: from the recurrence `T ↦ qT` to the limits at `0` and `∞`

Rings: `Λ = ℂ[T, T⁻¹]`, `W = Λ[P]` (polynomials in the coordinates `P` over `Λ`), embedded in `ℂ(P)[T, T⁻¹]` by
`JW` (injective). The substitution `σ f = f(T^Q, G(T)ᵗP)` takes values in `W` (`sigW`), `T ↦ qT` acts on `W`
coefficientwise (`tauW`), and substitutions of `P` over `Λ` are `subW`.

* `intertw` — if `s · G(qT) = M(T) G(T)` then `σ(f)(qT, sP) = σ(f)(T, Mᵗ P)`;
* `relW` — the relation `CPRel` as an identity in `W` for numerators and denominators;
* `crossW` — the cross-multiplied identity `N(sP) D(MᵗP) τ(𝒫₁) 𝒫₂ = D(sP) N(MᵗP) τ(𝒫₂) 𝒫₁`;
* `descend` — the value at `X = 0` when `s`, `M` and the prefactors are polynomials in `X` (`X = T` or `X = T⁻¹`);
* `semiInv_of` — `SemiInv` from the polynomial identity;
* `core0`, `coreInf` — the two limits, from the recurrence `(1 − cT) G(qT) = (A − c T E) G(T)`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "Fq" => Fp m₁ m₂ m₃
local notation "ι" => Idx m₁ m₂ m₃
local notation "PR" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Λ" => LaurentPolynomial ℂ
local notation "W" => MvPolynomial (Idx m₁ m₂ m₃) (LaurentPolynomial ℂ)
local notation "LC" => LaurentPolynomial.C
local notation "LT" => LaurentPolynomial.T

/-! ## `Λ`, `W` and the embedding into `ℂ(P)[T, T⁻¹]` -/

theorem zeta_ne_zero (Q : ℕ) [NeZero Q] : zeta Q ≠ 0 :=
  (QC.isPrimitiveRoot_zeta Q).ne_zero (NeZero.ne Q)

/-- `T ↦ ζT` on `ℂ[T, T⁻¹]` -/
abbrev tauZ (Q : ℕ) [NeZero Q] : Λ →+* Λ := tauL (zeta Q) (zeta_ne_zero Q)

/-- entry `(a', a)` of `G(T)`, over `ℂ` -/
def gLam (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : ι) : Λ :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q (fun _ => true) a,
      LC (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q (fun _ => true) (listOf a) u) * LT u
  else 0

/-- `ℂ[T, T⁻¹] → ℂ(P)[T, T⁻¹]` -/
def jLam : Λ →+* Lp := AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℂ Fq)

theorem jLam_C (r : ℂ) : jLam (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (LC r) = LC (algebraMap ℂ Fq r) := by
  show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 _
  rw [AddMonoidAlgebra.mapRingHom_single]

theorem jLam_T (n : ℤ) : jLam (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (LT n) = LT n := by
  show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single n 1) = AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

theorem jLam_coeff (p : Λ) (n : ℤ) :
    (jLam (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) p).coeff n = algebraMap ℂ Fq (p.coeff n) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

theorem jLam_gLam (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : ι) :
    jLam (gLam T Q a' a) = gLaurent T Q a' a := by
  simp only [gLam, gLaurent]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, jLam_C, jLam_T]
  · rw [map_zero]

/-- `Λ[P] → ℂ(P)[T, T⁻¹]` -/
def JW : W →+* Lp := eval₂Hom jLam (fun a => LC (pvec a))

theorem JW_C (x : Λ) : JW (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (C x) = jLam x := eval₂Hom_C _ _ _

theorem JW_X (a : ι) : JW (X a : W) = LC (pvec a) := eval₂Hom_X' _ _ _

theorem JW_apply (p : W) :
    JW p = ∑ d ∈ p.support, jLam (p.coeff d) * LC (algebraMap PR Fq (monomial d 1)) := by
  rw [JW, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  rfl

theorem JW_coeff (p : W) (n : ℤ) :
    (JW p).coeff n = algebraMap PR Fq (∑ d ∈ p.support, monomial d ((p.coeff d).coeff n)) := by
  rw [JW_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_comm, ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply, jLam_coeff, smul_eq_mul,
    mul_comm, algC_eq, ← map_mul, C_mul_monomial, mul_one]

theorem JW_injective : Function.Injective (JW (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine MvPolynomial.ext _ _ fun d => ?_
  refine LaurentPolynomial.ext fun n => ?_
  show (p.coeff d).coeff n = 0
  have h := JW_coeff p n
  rw [hp] at h
  have h0 : ∑ d ∈ p.support, monomial d ((p.coeff d).coeff n) = 0 :=
    (IsFractionRing.injective PR Fq) (by rw [← h, map_zero]; rfl)
  have h1 := congrArg (fun x : PR => x.coeff d) h0
  simp only [coeff_sum, coeff_monomial] at h1
  rw [Finset.sum_ite_eq] at h1
  by_cases hd : d ∈ p.support
  · rw [if_pos hd] at h1
    exact h1
  · rw [notMem_support_iff.1 hd]; rfl

/-- `ℂ[P] → Λ[P]` -/
def iotaW : PR →+* W := MvPolynomial.map (LC : ℂ →+* Λ)

theorem JW_iotaW (N : PR) : JW (iotaW N) = LC (algebraMap PR Fq N) := by
  have : (JW (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp iotaW =
      (LC : Fq →+* Lp).comp (algebraMap PR Fq) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun a => ?_)
    · simp only [RingHom.comp_apply, iotaW, map_C, JW_C, jLam_C]
      rfl
    · simp only [RingHom.comp_apply, iotaW, map_X, JW_X]
      rfl
  exact RingHom.congr_fun this N

/-- `T ↦ ζT` on `Λ[P]` -/
def tauW (Q : ℕ) [NeZero Q] : W →+* W := MvPolynomial.map (tauZ Q)

theorem tauW_C (Q : ℕ) [NeZero Q] (x : Λ) : tauW (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (C x) = C (tauZ Q x) :=
  map_C _ _

theorem tauW_X (Q : ℕ) [NeZero Q] (a : ι) : tauW Q (X a : W) = X a := map_X _ _

theorem tauW_iotaW (Q : ℕ) [NeZero Q] (N : PR) : tauW Q (iotaW N) = iotaW N := by
  have h : (tauZ Q).comp (LC : ℂ →+* Λ) = LC := RingHom.ext fun r => tauL_C _ _ r
  rw [tauW, iotaW, map_map, h]

theorem tauW_injective (Q : ℕ) [NeZero Q] : Function.Injective (tauW (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q) :=
  map_injective _ (tauL_injective _ _)

/-- substitution of `P` over `Λ` -/
def subW (g : ι → W) : W →ₐ[Λ] W := aeval g

/-- substitution of `P`, on `ℂ[P]` -/
def subP (g : ι → W) : PR →ₐ[ℂ] W := aeval g

theorem subW_C (g : ι → W) (x : Λ) : subW g (C x) = C x := by
  rw [subW, aeval_C]; rfl

theorem subW_X (g : ι → W) (a : ι) : subW g (X a) = g a := aeval_X _ _

theorem subW_iotaW (g : ι → W) (N : PR) : subW g (iotaW N) = subP g N := by
  have : (subW g).toRingHom.comp iotaW = (subP g).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun a => ?_)
    · simp only [RingHom.comp_apply, iotaW, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, subW_C, subP,
        aeval_C]
      rfl
    · simp only [RingHom.comp_apply, iotaW, map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, subW_X, subP,
        aeval_X]
  exact RingHom.congr_fun this N

/-- `P ↦ sP` is injective for `s ≠ 0` -/
theorem scale_injective (s : Λ) (hs : s ≠ 0) :
    Function.Injective (subW (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) fun a => C s * X a) := by
  classical
  have key : ∀ (p : W) (d : ι →₀ ℕ), (subW (fun a => C s * X a) p).coeff d =
      s ^ (d.sum fun _ k => k) * p.coeff d := by
    intro p d
    induction p using MvPolynomial.induction_on' with
    | monomial u a =>
      have h1 : (u.prod fun i k => (C s : W) ^ k) = C (s ^ (u.sum fun _ k => k)) := by
        rw [Finsupp.prod, Finsupp.sum, map_pow, Finset.prod_pow_eq_pow_sum]
      have h2 : subW (fun a => C s * X a) (monomial u a) = monomial u (s ^ (u.sum fun _ k => k) * a) := by
        rw [subW, aeval_monomial, monomial_eq (s := u)]
        simp only [mul_pow, Finsupp.prod_mul]
        rw [h1, algebraMap_eq, C_mul]
        ring
      rw [h2, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h]
      · rw [mul_zero]
    | add p q hp hq =>
      have hadd : ∀ x y : W, (x + y).coeff d = x.coeff d + y.coeff d := fun x y => rfl
      rw [map_add, hadd, hadd, hp, hq, mul_add]
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine MvPolynomial.ext _ _ fun d => ?_
  have h := key p d
  rw [hp] at h
  have h' : s ^ (d.sum fun _ k => k) * p.coeff d = 0 := h.symm
  exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ hs)

/-! ## the substitution `σ` with values in `Λ[P]` -/

/-- `σ f = f(T^Q, G(T)ᵗP)` -/
def sigW (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : SZ →ₐ[ℂ] W :=
  aeval fun o => Option.elim o (C (LT (Q : ℤ))) fun a => ∑ a', X a' * C (gLam T Q a' a)

theorem sigW_C (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (r : ℂ) : sigW T Q (C r) = C (LC r) := by
  rw [sigW, aeval_C]; rfl

theorem JW_sigW (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : SZ) :
    JW (sigW QM.T Q f) = QC.sigmaH QM.T Q f := by
  have : (JW (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp (sigW QM.T Q).toRingHom = QC.sigmaH QM.T Q := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sigW_C, JW_C, jLam_C]
      show _ = (aeval _ : SZ →ₐ[ℂ] Lp) (C r)
      rw [aeval_C, LaurentPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rcases o with _ | a
      · rw [sigmaH_none, sigW, aeval_X]
        show JW (C (LT (Q : ℤ))) = _
        rw [JW_C, jLam_T]
      · rw [sigmaH_some, sigW, aeval_X]
        show JW (∑ a', X a' * C (gLam QM.T Q a' a)) = _
        simp only [map_sum, map_mul, JW_X, JW_C, jLam_gLam, gvec]
  exact RingHom.congr_fun this f

/-- **intertwining** -/
theorem intertw (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (s : Λ) (M : Matrix ι ι Λ)
    (h : ∀ a' a, s * tauZ Q (gLam T Q a' a) = ∑ a'', M a' a'' * gLam T Q a'' a) (f : SZ) :
    subW (fun a => C s * X a) (tauW Q (sigW T Q f)) = subW (fun a => ∑ a', C (M a' a) * X a') (sigW T Q f) := by
  have hQ : zeta Q ^ ((Q : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact (QC.isPrimitiveRoot_zeta Q).pow_eq_one
  have : ((subW (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (fun a => C s * X a)).toRingHom.comp (tauW Q)).comp
        (sigW T Q).toRingHom =
      (subW (fun a => ∑ a', C (M a' a) * X a')).toRingHom.comp (sigW T Q).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sigW_C, tauW_C, subW_C]
      rw [tauL_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rcases o with _ | a
      · have e : sigW T Q (X none) = C (LT (Q : ℤ)) := by rw [sigW, aeval_X]; rfl
        rw [e, tauW_C, subW_C, subW_C, tauL_T, hQ, map_one, one_mul]
      · have e : sigW T Q (X (some a)) = ∑ a', X a' * C (gLam T Q a' a) := by rw [sigW, aeval_X]; rfl
        rw [e]
        simp only [map_sum, map_mul, tauW_X, tauW_C, subW_X, subW_C]
        have e2 : ∀ a', C s * X a' * C (tauZ Q (gLam T Q a' a)) =
            ∑ a'', C (M a' a'') * X a' * C (gLam T Q a'' a) := by
          intro a'
          have := congrArg (fun x : Λ => (X a' : W) * C x) (h a' a)
          simp only [map_mul, map_sum, Finset.mul_sum] at this
          rw [show C s * X a' * C (tauZ Q (gLam T Q a' a)) = X a' * (C s * C (tauZ Q (gLam T Q a' a))) by ring,
            this]
          refine Finset.sum_congr rfl fun a'' _ => ?_
          ring
        rw [Finset.sum_congr rfl fun a' _ => e2 a', Finset.sum_comm]
        refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [Finset.sum_mul]
  exact RingHom.congr_fun this f

/-! ## the relation in `Λ[P]` -/

/-- `∏_{k < Q/4} (T − ζ^k)` -/
def PLam (Q : ℕ) [NeZero Q] : Λ := ∏ k ∈ Finset.range (Q / 4), (LT 1 - LC (zeta Q ^ k))

theorem relW (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) (c₀ : Kz) (b₀ : ℕ)
    (F : Fq) (hc₀ : c₀ ≠ 0) (hrel : CPRel QM Q hG c₀ b₀ F) :
    ∃ (N D : PR) (f₁ f₂ : SZ), D ≠ 0 ∧ F * algebraMap PR Fq D = algebraMap PR Fq N ∧
      sigW QM.T Q f₁ ≠ 0 ∧ sigW QM.T Q f₂ ≠ 0 ∧
      iotaW N * sigW QM.T Q f₂ * C (PLam Q ^ b₀) =
        iotaW D * sigW QM.T Q f₁ * C (LT (∑ a : ι, ⌈(Q : ℝ) * QM.T.startOf a⌉) ^ b₀) := by
  obtain ⟨f₁, f₂, hf₂, rfl⟩ := IsFractionRing.div_surjective (A := SZ) c₀
  obtain ⟨N, D, hD, rfl⟩ := IsFractionRing.div_surjective (A := PR) F
  have hf₂0 : f₂ ≠ 0 := nonZeroDivisors.ne_zero hf₂
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hD
  have hf₁0 : f₁ ≠ 0 := by
    rintro rfl
    apply hc₀
    rw [map_zero, zero_div]
  have hpsi : ∀ f : SZ, f ≠ 0 → psiK QM Q hG (algebraMap SZ Kz f) ≠ 0 := by
    intro f hf h1
    have h2 : algebraMap SZ Kz f = 0 := (psiK QM Q hG).injective (h1.trans (map_zero _).symm)
    exact hf ((IsFractionRing.injective SZ Kz) (h2.trans (map_zero _).symm))
  have hsig : ∀ f : SZ, f ≠ 0 → sigW QM.T Q f ≠ 0 := by
    intro f hf h0
    apply hpsi f hf
    rw [psiK_alg, ← JW_sigW, h0, map_zero, map_zero]
  have hDK : algebraMap PR Fq D ≠ 0 := fun h => hD0 ((IsFractionRing.injective PR Fq) (h.trans (map_zero _).symm))
  refine ⟨N, D, f₁, f₂, hD0, div_mul_cancel₀ _ hDK, hsig f₁ hf₁0, hsig f₂ hf₂0, ?_⟩
  apply JW_injective
  apply IsFractionRing.injective Lp FTT
  unfold CPRel at hrel
  have hP : jLam (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (PLam Q) = ∏ k ∈ Finset.range (Q / 4),
      (LT 1 - LC (algebraMap ℂ Fq (zeta Q ^ k))) := by
    rw [PLam, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, jLam_T, jLam_C]
  simp only [map_mul, JW_iotaW, JW_sigW, JW_C]
  rw [map_pow, map_pow, hP, map_pow, map_pow, jLam_T]
  have h1 : algebraMap Lp FTT (LC (algebraMap PR Fq N / algebraMap PR Fq D)) *
      algebraMap Lp FTT (LC (algebraMap PR Fq D)) = algebraMap Lp FTT (LC (algebraMap PR Fq N)) := by
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hDK]
  have h2 : psiK QM Q hG (algebraMap SZ Kz f₁ / algebraMap SZ Kz f₂) *
      algebraMap Lp FTT (QC.sigmaH QM.T Q f₂) = algebraMap Lp FTT (QC.sigmaH QM.T Q f₁) := by
    rw [map_div₀, ← psiK_alg QM Q hG, ← psiK_alg QM Q hG, div_mul_cancel₀ _ (hpsi f₂ hf₂0)]
  linear_combination (-(algebraMap Lp FTT (QC.sigmaH QM.T Q f₂) *
      algebraMap Lp FTT (∏ k ∈ Finset.range (Q / 4), (LT 1 - LC (algebraMap ℂ Fq (zeta Q ^ k)))) ^ b₀)) * h1 +
    (algebraMap Lp FTT (LC (algebraMap PR Fq D)) * algebraMap Lp FTT (QC.sigmaH QM.T Q f₂)) * hrel +
    (algebraMap Lp FTT (LC (algebraMap PR Fq D)) *
      algebraMap Lp FTT (LT (∑ a : ι, ⌈(Q : ℝ) * QM.T.startOf a⌉)) ^ b₀) * h2

theorem crossW (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (gs gM : ι → W)
    (hint : ∀ f : SZ, subW gs (tauW Q (sigW T Q f)) = subW gM (sigW T Q f))
    (hinj : Function.Injective (subW gs)) (N D : PR) (f₁ f₂ : SZ) (h1 : sigW T Q f₁ ≠ 0)
    (h2 : sigW T Q f₂ ≠ 0) (P₁ P₂ : Λ)
    (hI : iotaW N * sigW T Q f₂ * C P₁ = iotaW D * sigW T Q f₁ * C P₂) :
    subP gs N * subP gM D * C (tauZ Q P₁ * P₂) = subP gs D * subP gM N * C (tauZ Q P₂ * P₁) := by
  have e1 := congrArg (fun x => subW gs (tauW Q x)) hI
  simp only [map_mul, tauW_iotaW, tauW_C, hint, subW_iotaW, subW_C] at e1
  have e2 := congrArg (subW gM) hI
  simp only [map_mul, subW_iotaW, subW_C] at e2
  have hx : ∀ f : SZ, sigW T Q f ≠ 0 → subW gM (sigW T Q f) ≠ 0 := by
    intro f hf
    rw [← hint]
    exact (map_ne_zero_iff _ hinj).2 ((map_ne_zero_iff _ (tauW_injective Q)).2 hf)
  apply mul_left_cancel₀ (mul_ne_zero (hx f₁ h1) (hx f₂ h2))
  rw [map_mul, map_mul]
  linear_combination (subP gM D * subW gM (sigW T Q f₁) * C P₂) * e1 -
    (subP gs D * subW gM (sigW T Q f₁) * C (tauZ Q P₂)) * e2

/-! ## the value at `X = 0` -/

/-- the substitution `P_a ↦ ∑_{a'} M_{a'a} P_{a'}` of `ℂ[P]` -/
def linP (M : Matrix ι ι ℂ) : PR →ₐ[ℂ] PR := aeval fun a => ∑ a', C (M a' a) * X a'

theorem linP_X (M : Matrix ι ι ℂ) (a : ι) : linP M (X a) = ∑ a', C (M a' a) * X a' := aeval_X _ _

theorem linP_C (M : Matrix ι ι ℂ) (r : ℂ) : linP M (C r) = C r := aeval_C _ _

theorem descend (jX : Polynomial ℂ →ₐ[ℂ] Λ) (hj : Function.Injective jX) (s0 : Polynomial ℂ)
    (M0 : Matrix ι ι (Polynomial ℂ)) (hs : s0.eval 0 = 1) (M : Matrix ι ι ℂ)
    (hM : ∀ a' a, (M0 a' a).eval 0 = M a' a) (N D : PR) (U V : Polynomial ℂ)
    (h : subP (fun a => C (jX s0) * X a) N * subP (fun a => ∑ a', C (jX (M0 a' a)) * X a') D * C (jX U) =
      subP (fun a => C (jX s0) * X a) D * subP (fun a => ∑ a', C (jX (M0 a' a)) * X a') N * C (jX V)) :
    N * linP M D * C (U.eval 0) = D * linP M N * C (V.eval 0) := by
  set Φ : MvPolynomial ι (Polynomial ℂ) →ₐ[ℂ] W := mapAlgHom jX with hΦ
  have hΦi : Function.Injective Φ := map_injective _ hj
  set gs0 : ι → MvPolynomial ι (Polynomial ℂ) := fun a => C s0 * X a with hgs0
  set gM0 : ι → MvPolynomial ι (Polynomial ℂ) := fun a => ∑ a', C (M0 a' a) * X a' with hgM0
  have e1 : ∀ p : PR, subP (fun a => C (jX s0) * X a) p = Φ (aeval gs0 p) := by
    intro p
    rw [comp_aeval_apply, subP]
    congr 2
    funext a
    simp only [hΦ, hgs0, mapAlgHom_apply, map_mul, map_C, map_X, RingHom.coe_coe]
  have e2 : ∀ p : PR, subP (fun a => ∑ a', C (jX (M0 a' a)) * X a') p = Φ (aeval gM0 p) := by
    intro p
    rw [comp_aeval_apply, subP]
    congr 2
    funext a
    simp only [hΦ, hgM0, mapAlgHom_apply, map_sum, map_mul, map_C, map_X, RingHom.coe_coe]
  have e3 : ∀ u : Polynomial ℂ, (C (jX u) : W) = Φ (C u) := by
    intro u
    simp only [hΦ, mapAlgHom_apply, map_C, RingHom.coe_coe]
  rw [e1, e1, e2, e2, e3, e3, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at h
  have hV := hΦi h
  set Ev : MvPolynomial ι (Polynomial ℂ) →ₐ[ℂ] PR := mapAlgHom (Polynomial.aeval (0 : ℂ)) with hEv
  have h3 := congrArg Ev hV
  simp only [map_mul, comp_aeval_apply] at h3
  have f1 : (fun a => Ev (gs0 a)) = (X : ι → PR) := by
    funext a
    simp only [hEv, hgs0, mapAlgHom_apply, map_mul, map_C, map_X, RingHom.coe_coe, Polynomial.coe_aeval_eq_eval,
      hs, C_1, one_mul]
  have f2 : (fun a => Ev (gM0 a)) = fun a => ∑ a', C (M a' a) * X a' := by
    funext a
    simp only [hEv, hgM0, mapAlgHom_apply, map_sum, map_mul, map_C, map_X, RingHom.coe_coe,
      Polynomial.coe_aeval_eq_eval, hM]
  have f3 : ∀ u : Polynomial ℂ, Ev (C u) = C (u.eval 0) := by
    intro u
    simp only [hEv, mapAlgHom_apply, map_C, RingHom.coe_coe, Polynomial.coe_aeval_eq_eval]
  rw [f1, f2, f3, f3, aeval_X_left_apply, aeval_X_left_apply] at h3
  exact h3

theorem semiInv_of (M M' : Matrix ι ι ℂ) (hM : M' * M = 1) (N D : PR) (hD : D ≠ 0) (F : Fq)
    (hF : F * algebraMap PR Fq D = algebraMap PR Fq N) (k₁ k₂ : ℂ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (h : N * linP M D * C k₁ = D * linP M N * C k₂) : SemiInv F M := by
  classical
  have hcomp : (linP M').comp (linP M) = AlgHom.id ℂ PR := by
    refine MvPolynomial.algHom_ext fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, linP_X, map_sum]
    have e : ∀ a', linP M' (C (M a' a) * X a') = ∑ a'', C (M' a'' a' * M a' a) * X a'' := by
      intro a'
      rw [map_mul, linP_X, linP_C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [← mul_assoc, ← C_mul, mul_comm (M a' a)]
    rw [Finset.sum_congr rfl fun a' _ => e a', Finset.sum_comm]
    have e2 : ∀ a'', ∑ a', C (M' a'' a' * M a' a) * X a'' = C ((1 : Matrix ι ι ℂ) a'' a) * X a'' := by
      intro a''
      rw [← Finset.sum_mul, ← map_sum, ← hM, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun a'' _ => e2 a'', Finset.sum_eq_single a]
    · rw [Matrix.one_apply_eq, C_1, one_mul]
    · intro b _ hb
      rw [Matrix.one_apply_ne hb, C_0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hinj : Function.Injective (linP M) := by
    intro f g hfg
    have := congrArg (linP M') hfg
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp] at this
  have hinj' : Function.Injective ((algebraMap PR Fq).comp (linP M).toRingHom) :=
    (IsFractionRing.injective PR Fq).comp hinj
  set θ : Fq →+* Fq := IsFractionRing.lift hinj' with hθ
  have hθa : ∀ f : PR, θ (algebraMap PR Fq f) = algebraMap PR Fq (linP M f) :=
    fun f => IsFractionRing.lift_algebraMap _ _
  refine ⟨k₁ / k₂, div_ne_zero hk₁ hk₂, θ, ⟨fun a => ?_, fun a => ?_⟩, ?_⟩
  · rw [algC_eq, hθa]
    congr 1
    exact (linP M).commutes a
  · rw [pvec, hθa, linP_X, map_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_mul]
    rfl
  · have hLD : algebraMap PR Fq (linP M D) ≠ 0 := by
      intro h0
      exact hD (hinj ((IsFractionRing.injective PR Fq) (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
    have hDK : algebraMap PR Fq D ≠ 0 :=
      fun h => hD ((IsFractionRing.injective PR Fq) (h.trans (map_zero _).symm))
    have h1 := congrArg θ hF
    rw [map_mul, hθa, hθa] at h1
    have h2 := congrArg (algebraMap PR Fq) h
    simp only [map_mul] at h2
    have hk : algebraMap PR Fq (C k₂) ≠ 0 := by
      rw [← algC_eq]
      exact (map_ne_zero_iff _ (algebraMap ℂ Fq).injective).2 hk₂
    have hkk : algebraMap ℂ Fq (k₁ / k₂) * algebraMap PR Fq (C k₂) = algebraMap PR Fq (C k₁) := by
      rw [← algC_eq, ← algC_eq, ← map_mul, div_mul_cancel₀ _ hk₂]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hLD hDK) hk)
    linear_combination (algebraMap PR Fq D * algebraMap PR Fq (C k₂)) * h1 - h2 -
      (algebraMap PR Fq (linP M D) * algebraMap PR Fq (C k₁)) * hF -
      (F * algebraMap PR Fq D * algebraMap PR Fq (linP M D)) * hkk

/-- the general limit -/
theorem limit_generic (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (jX : Polynomial ℂ →ₐ[ℂ] Λ) (hj : Function.Injective jX) (s0 : Polynomial ℂ)
    (M0 : Matrix ι ι (Polynomial ℂ)) (hs : s0.eval 0 = 1) (M M' : Matrix ι ι ℂ)
    (hM : ∀ a' a, (M0 a' a).eval 0 = M a' a) (hM' : M' * M = 1)
    (hrec : ∀ a' a, jX s0 * tauZ Q (gLam QM.T Q a' a) = ∑ a'', jX (M0 a' a'') * gLam QM.T Q a'' a)
    (u v : Polynomial ℂ) (w : Λ) (hu : tauZ Q (PLam Q) * w = jX u) (hv : PLam Q * w = jX v)
    (hu0 : u.eval 0 ≠ 0) (hv0 : v.eval 0 ≠ 0)
    (c₀ : Kz) (b₀ : ℕ) (F : Fq) (hc₀ : c₀ ≠ 0) (hrel : CPRel QM Q hG c₀ b₀ F) : SemiInv F M := by
  obtain ⟨N, D, f₁, f₂, hD, hF, h1, h2, hI⟩ := relW QM Q hG c₀ b₀ F hc₀ hrel
  have hs0 : jX s0 ≠ 0 := by
    intro h
    have h0 : s0 = 0 := hj (h.trans (map_zero _).symm)
    rw [h0, Polynomial.eval_zero] at hs
    exact zero_ne_one hs
  have hint := intertw QM.T Q (jX s0) (fun a' a => jX (M0 a' a)) hrec
  have hc := crossW QM.T Q _ _ hint (scale_injective _ hs0) N D f₁ f₂ h1 h2 _ _ hI
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ∑ a : ι, ⌈(Q : ℝ) * QM.T.startOf a⌉ := ⟨_, rfl⟩
  rw [← hS] at hc
  have hT : (LT S : Λ) * LT (-S) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have jXC : ∀ z : ℂ, jX (Polynomial.C z) = LC z := fun z => by
    rw [Polynomial.C_eq_algebraMap, AlgHom.commutes, LaurentPolynomial.C_eq_algebraMap]
  have hU : tauZ Q (PLam Q ^ b₀) * LT S ^ b₀ * (LT (-S) * w) ^ b₀ = jX (u ^ b₀) := by
    have e : ∀ x : Λ, x * LT S * (LT (-S) * w) = x * w := fun x => by
      linear_combination (x * w) * hT
    rw [map_pow, map_pow, ← hu, ← mul_pow, ← mul_pow, e]
  have hV : tauZ Q (LT S ^ b₀) * PLam Q ^ b₀ * (LT (-S) * w) ^ b₀ =
      jX (Polynomial.C (zeta Q ^ S) ^ b₀ * v ^ b₀) := by
    have e : ∀ x y : Λ, x * LT S * y * (LT (-S) * w) = x * (y * w) := fun x y => by
      linear_combination (x * y * w) * hT
    rw [map_pow, tauL_T, map_mul, map_pow, map_pow, ← hv, jXC, ← mul_pow, ← mul_pow, ← mul_pow, e]
  have hc' := congrArg (fun x : W => x * C ((LT (-S) * w) ^ b₀)) hc
  rw [mul_assoc, ← C_mul, hU, mul_assoc (subP _ D * _), ← C_mul, hV] at hc'
  have hd := descend jX hj s0 M0 hs M hM N D _ _ hc'
  refine semiInv_of M M' hM' N D hD F hF _ _ ?_ ?_ hd
  · rw [Polynomial.eval_pow]
    exact pow_ne_zero _ hu0
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_C]
    exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ (zeta_ne_zero Q))) (pow_ne_zero _ hv0)

/-- **the limit at `0`** -/
theorem core0 (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (c : ℂ) (A Einf A' : Matrix ι ι ℂ) (hA : A' * A = 1)
    (H1 : ∀ a' a, (1 - LC c * LT 1) * tauZ Q (gLam QM.T Q a' a) =
      ∑ a'', (LC (A a' a'') - LC c * LC (Einf a' a'') * LT 1) * gLam QM.T Q a'' a)
    (c₀ : Kz) (b₀ : ℕ) (F : Fq) (hc₀ : c₀ ≠ 0) (hrel : CPRel QM Q hG c₀ b₀ F) : SemiInv F A := by
  have hj : Function.Injective (Polynomial.toLaurentAlg : Polynomial ℂ →ₐ[ℂ] Λ) := fun x y h =>
    Polynomial.toLaurent_injective (by simpa only [Polynomial.toLaurentAlg_apply] using h)
  refine limit_generic QM Q hG Polynomial.toLaurentAlg hj (1 - Polynomial.C c * Polynomial.X)
    (fun a' a => Polynomial.C (A a' a) - Polynomial.C (c * Einf a' a) * Polynomial.X) (by simp) A A'
    (fun a' a => by simp) hA ?_
    (∏ k ∈ Finset.range (Q / 4), (Polynomial.C (zeta Q) * Polynomial.X - Polynomial.C (zeta Q ^ k)))
    (∏ k ∈ Finset.range (Q / 4), (Polynomial.X - Polynomial.C (zeta Q ^ k))) 1 ?_ ?_ ?_ ?_ c₀ b₀ F hc₀ hrel
  · intro a' a
    simp only [Polynomial.toLaurentAlg_apply, map_sub, map_mul, map_one, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X]
    exact H1 a' a
  · rw [mul_one, PLam, map_prod, Polynomial.toLaurentAlg_apply, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, tauL_T, tauL_C, zpow_one, map_sub, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      Polynomial.toLaurent_C]
  · rw [mul_one, PLam, Polynomial.toLaurentAlg_apply, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
  · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro k _
    simp [zeta_ne_zero]
  · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro k _
    simp [zeta_ne_zero]

/-- `X ↦ T⁻¹` -/
def jInv : Polynomial ℂ →ₐ[ℂ] Λ :=
  (LaurentPolynomial.invert : Λ ≃ₐ[ℂ] Λ).toAlgHom.comp Polynomial.toLaurentAlg

theorem jInv_apply (p : Polynomial ℂ) : jInv p = LaurentPolynomial.invert (Polynomial.toLaurent p) := rfl

theorem jInv_X : jInv Polynomial.X = LT (-1) := by
  rw [jInv_apply, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]

theorem jInv_C (z : ℂ) : jInv (Polynomial.C z) = LC z := by
  rw [jInv_apply, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]

theorem jInv_injective : Function.Injective jInv := fun x y h =>
  Polynomial.toLaurent_injective ((LaurentPolynomial.invert : Λ ≃ₐ[ℂ] Λ).injective h)

/-- **the limit at `∞`** -/
theorem coreInf (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (c : ℂ) (hc : c ≠ 0) (A Einf E' : Matrix ι ι ℂ) (hE : E' * Einf = 1)
    (H1 : ∀ a' a, (1 - LC c * LT 1) * tauZ Q (gLam QM.T Q a' a) =
      ∑ a'', (LC (A a' a'') - LC c * LC (Einf a' a'') * LT 1) * gLam QM.T Q a'' a)
    (c₀ : Kz) (b₀ : ℕ) (F : Fq) (hc₀ : c₀ ≠ 0) (hrel : CPRel QM Q hG c₀ b₀ F) : SemiInv F Einf := by
  have hT : (LT (-1) : Λ) * LT 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  have hcc : (LC c⁻¹ : Λ) * LC c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hk : (LC c⁻¹ : Λ) * LC c * (LT (-1) * LT 1) = 1 := by rw [hcc, hT, mul_one]
  refine limit_generic QM Q hG jInv jInv_injective (1 - Polynomial.C c⁻¹ * Polynomial.X)
    (fun a' a => Polynomial.C (Einf a' a) - Polynomial.C (c⁻¹ * A a' a) * Polynomial.X) (by simp) Einf E'
    (fun a' a => by simp) hE ?_
    (∏ k ∈ Finset.range (Q / 4), (Polynomial.C (zeta Q) - Polynomial.C (zeta Q ^ k) * Polynomial.X))
    (∏ k ∈ Finset.range (Q / 4), (1 - Polynomial.C (zeta Q ^ k) * Polynomial.X)) (LT (-1) ^ (Q / 4))
    ?_ ?_ ?_ ?_ c₀ b₀ F hc₀ hrel
  · intro a' a
    simp only [map_sub, map_mul, map_one, jInv_C, jInv_X]
    have e : ∑ a'', (LC (Einf a' a'') - LC c⁻¹ * LC (A a' a'') * LT (-1)) * gLam QM.T Q a'' a =
        -(LC c⁻¹ * LT (-1)) * ∑ a'', (LC (A a' a'') - LC c * LC (Einf a' a'') * LT 1) * gLam QM.T Q a'' a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      linear_combination (-(LC (Einf a' a'') * gLam QM.T Q a'' a)) * hk
    rw [e, ← H1 a' a]
    linear_combination (-(tauZ Q (gLam QM.T Q a' a))) * hk
  · have hw : (LT (-1) : Λ) ^ (Q / 4) = ∏ _k ∈ Finset.range (Q / 4), LT (-1) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hw, PLam, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, tauL_T, tauL_C, zpow_one, map_sub, map_mul, jInv_C, jInv_C, jInv_X]
    linear_combination (LC (zeta Q)) * hT
  · have hw : (LT (-1) : Λ) ^ (Q / 4) = ∏ _k ∈ Finset.range (Q / 4), LT (-1) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hw, PLam, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, map_mul, map_one, jInv_C, jInv_X]
    linear_combination hT
  · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro k _
    simp [zeta_ne_zero]
  · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro k _
    simp

end Circle.QC2.CP
