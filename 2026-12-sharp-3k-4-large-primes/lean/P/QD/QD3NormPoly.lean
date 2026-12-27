import P.QD.QD3Poles
import P.QD.QD3Gal
import P.QD.QD3Abs
import P.S45.IntegralLam
import P.S45.GspSat

/-!
# QD/QD3NormPoly — `QuarterNormPolyInput` (proved): `N = ∏_{s∈Δ} ℓ^ι_s(Y)` is `n / D₂(T)`

Source: `w3-norm.tex` l.119–121 ("`N ∈ ℂ(T)[p]`", as in `lem:w3-Zprops` (a), l.21–24, proof l.33–35): the eigenvalues
`λ(Y)` are integral (roots of the characteristic polynomial of the polynomial Jacobian), the product over `Δ` is
Galois invariant, hence rational, and the polynomial ring is integrally closed.

Proof here, for a section `Y ∈ 𝒰_Q` of form and a lift `ι` of `z ↦ T^Q`:
* **rationality** (`norm_rat`): for `ρ ∈ Gal(K̄/ℂ(T,x))`, `γ = ι⁻¹ρι` fixes `ℂ(z,x)`; `transport` gives
  `ρ(ℓ^ι_t(Y)) = ℓ^ι_u(Y)` with `γ λ_t = λ_u` on `H`, `u ∈ Δ` (`crel_exists`); `t ↦ u` is injective on `Δ`, so `ρ`
  permutes the factors and fixes `N`; `S45.fixed_mem_bot` puts `N` in `ℂ(T,x)`;
* **integrality** (`integral_lamT`): for a polynomial representative `y = Δ₁(T) Y ∈ ℂ[T,x]^D` (`exists_rep`),
  write `y = Σ_{k<Q} T^k ψ(w_k)` (`exists_psi_decomp`); `ψ(M) y = 0` (`M` the polynomial generic matrix) splits by the
  residue of the `T`-exponent mod `Q` (`eq_zero_of_sum_psi`), so each `w_k` is a polynomial kernel field over
  `ℂ[z,x]`; then `ℓ^ι_s(y) = Σ_k T^k ι(λ_s(w_k))` and each `ι(λ_s(w_k))` is integral over `ψ(ℂ[z,x]) ⊆ ℂ[T,x]`
  (`S45.integral_lam`, `d_s = 1`);
* `ℂ[T,x]` is integrally closed: `Δ₁^{|Δ|} N ∈ ℂ[T,x]`, so `D₂ = Δ₁^{|Δ|}` (roots in `{0} ∪ 𝒮`).

The statement is `QuarterNormPolyInput` verbatim (no padding premise is needed: only `d_s = 1` for `s ∈ Δ`, part
of `IsQuarterActive`, is used).
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle.QD3

open QC QD QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kf" => Kzx m₁ m₂ m₃

/-! ### rationality -/

theorem crel_inj {T : Trio m₁ m₂ m₃} {ED : EigenData T} {γ : 𝕂 →+* 𝕂} {t t' u : Fin ED.n}
    (h : Crel ED γ t u) (h' : Crel ED γ t' u) : t = t' := by
  by_contra hne
  obtain ⟨h₀, hh₀, hne'⟩ := ED.distinct t t' hne
  exact hne' (γ.injective (by rw [h h₀ hh₀, h' h₀ hh₀]))

/-- **`N` is fixed by `Gal(K̄/ℂ(T,x))`, hence rational** -/
theorem norm_rat {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T} {Δ : Finset (Fin ED.n)}
    (hΔ : IsQuarterActive QM S3 ED Δ) {Q : ℕ} [NeZero Q] {ι : 𝕂 →+* 𝕂} (hι : IsSubstLift Q ι)
    {Y : Idx m₁ m₂ m₃ → Kf} (hY : Y ∈ quarterUQ ED Δ Q) :
    ∃ c : Kf, algebraMap Kf 𝕂 c = ∏ s ∈ Δ, lamT ED ι s (toBar Y) := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  apply S45.fixed_mem_bot
  intro ρ
  set ιe : 𝕂 ≃+* 𝕂 := RingEquiv.ofBijective ι (lift_bijective hQ hι)
  have hιk : ∀ k : Kf, ιe (algebraMap _ _ k) = algebraMap _ _ (psiK Q hQ k) :=
    fun k => subst_lift_algebraMap hQ hι k
  have hg : ∀ k : Kf, ιe.symm (ρ.toRingEquiv (ιe (algebraMap Kf 𝕂 k))) = algebraMap Kf 𝕂 k := fun k => by
    rw [hιk]
    show ιe.symm (ρ (algebraMap Kf 𝕂 (psiK Q hQ k))) = _
    rw [AlgEquiv.commutes, RingEquiv.symm_apply_eq, hιk]
  set γ : S45.Gal m₁ m₂ m₃ := gammaOf ιe ρ.toRingEquiv hg
  have hργ : ∀ y, (ρ : 𝕂 →+* 𝕂) (ι y) = ι ((γ : 𝕂 →+* 𝕂) y) := by
    intro y
    show ρ (ι y) = ιe (ιe.symm (ρ (ιe y)))
    rw [RingEquiv.apply_symm_apply]; rfl
  have hγ : ∀ k : Kf, (γ : 𝕂 →+* 𝕂) (algebraMap Kf 𝕂 k) = algebraMap Kf 𝕂 k := fun k => AlgEquiv.commutes _ k
  have hfix : (fun a => (ρ : 𝕂 →+* 𝕂) (toBar Y a)) = toBar Y := by
    funext a; exact AlgEquiv.commutes ρ (Y a)
  -- the conjugate index map on `Δ`
  have hex : ∀ t : Δ, ∃ u : Δ, Crel ED (γ : 𝕂 →+* 𝕂) t u := fun t => by
    obtain ⟨u, hu, hc⟩ := crel_exists hΔ γ t.2
    exact ⟨⟨u, hu⟩, hc⟩
  choose F hF using hex
  have hFi : Function.Injective F := fun t t' h => Subtype.ext (crel_inj (hF t) (h ▸ hF t'))
  have hFb : Function.Bijective F := ⟨hFi, Finite.injective_iff_surjective.1 hFi⟩
  have hfac : ∀ t : Δ, ρ (lamT ED ι t (toBar Y)) = lamT ED ι (F t) (toBar Y) := fun t => by
    have := transport ED Δ hQ hι (ρ : 𝕂 →+* 𝕂) (γ : 𝕂 →+* 𝕂) hργ hγ (hF t) hY
    rw [hfix] at this
    exact this
  rw [map_prod, ← Finset.prod_coe_sort Δ, ← Finset.prod_coe_sort Δ]
  simp only [hfac]
  exact Equiv.prod_comp (Equiv.ofBijective F hFb) (fun u : Δ => lamT ED ι u (toBar Y))

/-! ### integrality -/

/-- `ψ(M) v = 0` on `𝒰_Q` (`M` the polynomial generic matrix) -/
theorem mpsi_mulVec_eq_zero {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (Q : ℕ)
    {v : Idx m₁ m₂ m₃ → Kf} (hv : v ∈ quarterUQ ED Δ Q) :
    T.Mpoly.map (fun f => algebraMap 𝒜 Kf (psi Q f)) *ᵥ v = 0 := by
  set g : 𝒜 →+* Kf := (algebraMap 𝒜 Kf).comp (psi Q).toRingHom
  have hle : quarterUQ ED Δ Q ≤ LinearMap.ker (T.Mpoly.map g).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Y, hY, rfl⟩
    have h0 := S45.Mpoly_mulVec (quarterU_le_Hgen ED Δ hY)
    show (T.Mpoly.map g) *ᵥ (g ∘ Y) = 0
    funext i
    rw [← RingHom.map_mulVec, h0]
    simp
  exact hle hv

/-- a polynomial field killed by `M` is a kernel field -/
theorem mem_Hgen_of_Mpoly {T : Trio m₁ m₂ m₃} {W : Idx m₁ m₂ m₃ → 𝒜} (h : T.Mpoly *ᵥ W = 0) :
    (fun a => algebraMap 𝒜 Kf (W a)) ∈ Hgen T := by
  have h1 := RingHom.map_mulVec (algebraMap 𝒜 Kf) T.Mpoly W
  rw [Trio.Mpoly_map] at h1
  set z : Kf := genPt (none : ZX m₁ m₂ m₃)
  have hz : z ≠ 0 := by
    intro h0
    have : (MvPolynomial.X (none : ZX m₁ m₂ m₃) : 𝒜) = 0 :=
      IsFractionRing.injective 𝒜 Kf (by rw [map_zero]; exact h0)
    exact MvPolynomial.X_ne_zero _ this
  show omegaGen T *ᵥ (fun a => algebraMap 𝒜 Kf (W a)) = 0
  funext b
  have hb := h1 b
  rw [h, Pi.zero_apply, map_zero, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hb
  show _ = (0 : Kf)
  exact (mul_eq_zero.1 hb.symm).resolve_left (pow_ne_zero _ hz)

/-- `ι(λ_s(w))` is integral over `ℂ[T,x]` for a polynomial kernel field `w` over `ℂ[z,x]` -/
theorem integral_iota_lam {T : Trio m₁ m₂ m₃} (ED : EigenData T) {Q : ℕ} {ι : 𝕂 →+* 𝕂} (hι : IsSubstLift Q ι)
    {W : Idx m₁ m₂ m₃ → 𝒜} (hW : (fun a => algebraMap 𝒜 Kf (W a)) ∈ Hgen T) {s : Fin ED.n} (hds : ED.d s ≠ 0) :
    IsIntegral 𝒜 (ι (ED.lam s (toBar fun a => algebraMap 𝒜 Kf (W a)))) := by
  obtain ⟨p, hpm, hp⟩ := S45.integral_lam ED hW hds
  have hR : algebraMap 𝒜 𝕂 = S45.polyBarHom := by
    rw [IsScalarTower.algebraMap_eq 𝒜 Kf 𝕂]; rfl
  have hcomp : ι.comp S45.polyBarHom = S45.polyBarHom.comp (psi Q).toRingHom := by
    ext f
    · simp only [RingHom.comp_apply, S45.polyBarHom_apply]
      rw [hι]; rfl
    · simp only [RingHom.comp_apply, S45.polyBarHom_apply]
      rw [hι]; rfl
  refine ⟨p.map (psi Q).toRingHom, hpm.map _, ?_⟩
  rw [hR, Polynomial.eval₂_map, ← hcomp, ← Polynomial.hom_eval₂, hp, map_zero]

/-- **`ℓ^ι_s(y)` is integral over `ℂ[T,x]`** for a polynomial field `y ∈ 𝒰_Q` and `d_s ≠ 0` -/
theorem integral_lamT {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) {Q : ℕ} [NeZero Q]
    {ι : 𝕂 →+* 𝕂} (hι : IsSubstLift Q ι) {y : Idx m₁ m₂ m₃ → 𝒜}
    (hy : (fun a => algebraMap 𝒜 Kf (y a)) ∈ quarterUQ ED Δ Q) {s : Fin ED.n} (hds : ED.d s ≠ 0) :
    IsIntegral 𝒜 (lamT ED ι s (toBar fun a => algebraMap 𝒜 Kf (y a))) := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  -- the decomposition `y = Σ_{k<Q} T^k ψ(w_k)`
  have H := fun a => exists_psi_decomp (σ := Idx m₁ m₂ m₃) hQ (y a)
  choose w hw using H
  -- each `w_k` is a kernel field
  have hM := mpsi_mulVec_eq_zero ED Δ Q hy
  have hMy : T.Mpoly.map (psi Q) *ᵥ y = 0 := by
    have e := RingHom.map_mulVec (algebraMap 𝒜 Kf) (T.Mpoly.map (psi Q)) y
    funext b
    apply IsFractionRing.injective 𝒜 Kf
    rw [e b, Pi.zero_apply, map_zero, Matrix.map_map]
    exact congrFun hM b
  have hWk : ∀ k < Q, T.Mpoly *ᵥ (fun a => w a k) = 0 := by
    intro k hk
    funext b
    have hb := congrFun hMy b
    have e : (T.Mpoly.map (psi Q) *ᵥ y) b =
        ∑ j ∈ Finset.range Q, (X none : 𝒜) ^ j * psi Q ((T.Mpoly *ᵥ fun a => w a j) b) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      conv_lhs => arg 2; ext a; rw [hw a, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e] at hb
    exact eq_zero_of_sum_psi hQ (fun j => (T.Mpoly *ᵥ fun a => w a j) b) hb k hk
  -- the transported value
  have hval : lamT ED ι s (toBar fun a => algebraMap 𝒜 Kf (y a)) =
      ∑ k ∈ Finset.range Q, polyBar (X none : 𝒜) ^ k *
        ι (ED.lam s (toBar fun a => algebraMap 𝒜 Kf (w a k))) := by
    have e1 : (toBar fun a => algebraMap 𝒜 Kf (y a)) =
        ∑ k ∈ Finset.range Q, polyBar (X none : 𝒜) ^ k • fun a => polyBar (psi Q (w a k)) := by
      funext a
      rw [Finset.sum_apply]
      show polyBar (y a) = _
      conv_lhs => rw [hw a]
      simp only [polyBar, map_sum, map_mul, map_pow, Pi.smul_apply, smul_eq_mul]
    rw [e1, lamT_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lamT_smul, lamT_psi ED hι]
  rw [hval]
  refine IsIntegral.sum _ fun k hk => ?_
  have hX : IsIntegral 𝒜 (polyBar (X none : 𝒜)) := by
    have : polyBar (X none : 𝒜) = algebraMap 𝒜 𝕂 (X none) := by
      rw [IsScalarTower.algebraMap_eq 𝒜 Kf 𝕂]; rfl
    rw [this]; exact isIntegral_algebraMap
  exact (hX.pow k).mul (integral_iota_lam ED hι (mem_Hgen_of_Mpoly (hWk k (Finset.mem_range.1 hk))) hds)

/-! ### the input -/

/-- **`QuarterNormPolyInput` (proved)** -/
theorem quarterNormPolyInput : QuarterNormPolyInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ ε hε C Q _ hgrid lo hi c hc hU ι hι _
  classical
  set Y := fieldXRange QM.T Q lo hi c with hYdef
  obtain ⟨y, Δ₁, hΔ₁, hΔ₁r, hy⟩ := exists_rep QM Q hgrid lo hi c hc
  set δ : (Kzx m₁ m₂ m₃) := Polynomial.aeval (Trio.varT : (Kzx m₁ m₂ m₃)) Δ₁ with hδ
  have hyY : (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (y a)) = δ • Y := by funext a; rw [hy a]; rfl
  have hyU : (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (y a)) ∈ quarterUQ ED Δ Q := by
    rw [hyY]; exact Submodule.smul_mem _ _ hU
  -- rationality of `N`
  obtain ⟨cN, hcN⟩ := norm_rat hΔ hι hU
  -- `∏ ℓ^ι_s(y) = δ^{|Δ|} N`
  have hprod : ∏ s ∈ Δ, lamT ED ι s (toBar fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (y a)) =
      algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (δ ^ Δ.card * cN) := by
    rw [map_mul, hcN, map_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    have : (toBar fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (y a)) = algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) δ • toBar Y := by
      funext a; simp only [toBar, Pi.smul_apply, smul_eq_mul]; rw [hy a, map_mul]
    rw [this, lamT_smul]
  have hint : IsIntegral (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (δ ^ Δ.card * cN)) := by
    rw [← hprod]
    refine IsIntegral.prod _ fun s hs => integral_lamT ED Δ hι hyU ?_
    rw [hΔ.2.1 s hs]; exact one_ne_zero
  rw [isIntegral_algebraMap_iff] at hint
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨n, Δ₁ ^ Δ.card, pow_ne_zero _ hΔ₁, ?_, ?_⟩
  · intro t ht
    exact hΔ₁r t (Polynomial.IsRoot.def.2 (pow_eq_zero_iff'.1 (by
      rw [Polynomial.IsRoot.def, Polynomial.eval_pow] at ht; exact ht)).1)
  · rw [← hcN]
    have e : polyBar (Polynomial.aeval (X none : (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (Δ₁ ^ Δ.card)) = algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (δ ^ Δ.card) := by
      rw [polyBar, algebraMap_aeval_X_none, map_pow]
    rw [e, ← map_mul, mul_comm, polyBar, hn]
