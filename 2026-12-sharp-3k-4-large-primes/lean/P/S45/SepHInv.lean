import P.S45.SepHCD
import P.S45.TangentE
import P.S45.CoverWidth

/-!
# S45/SepHInv — prop:w2-sep (d), first part: the factors of `S_*` are invariant along the positive plane

Source: w2-a7.tex l.779–780 ("Each factor `D_0` satisfies `D_0(x+cY) = D_0(x)`: `Λ(x+cY) = Λ(x)` by
`lem:w2-tangdiv`(b), and a product of polynomials in `c` is constant only if each factor is").

**`invAlongAt_of`**: `InvAlongAt inp (posFields 𝒰)` for every positive plane `𝒰` (`PosPlaneAt`), from
`TangentGraphInput` and `ActiveGraphInput` (as in `tangentE_of`). Steps:
1. a factor `q` of `Num·Den` other than the `F_l`, involving `x`, divides the `𝒟` of `sepBQ_of` (applied to `A' = q`),
   so the irreducible factors of `Λ = normDown d 𝒟` are tangent and Laurent-primitive;
2. each such factor is invariant on `x + 𝒰` (`tangent_b_planner`, the two graph inputs, `evalAt_add_eq`), hence so
   is `Λ` (`evalAt_dvd_eq`);
3. for `Y ∈ 𝒰` polynomial, with `ψ_Y : x_a ↦ x_a + c·Y_a` into `ℂ[z,x][c]`: `ψ_Y Λ = Λ` (`psi_const`). After
   `z = w^d`: `ψ'(Λ(w^d,x)) = ∏_j ψ'(𝒟(ζ^j w, x))` is constant in `c`, so `ψ' 𝒟` and `ψ' q` are (degrees add);
4. the coefficient of `c` in `ψ' q` is `Σ_a ∂_a q · Y_a(w^d,x)` (`psi_coeff_one`), so `dq(Y) = 0`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ### The substitution `x_a ↦ x_a + c·Y_a` -/

/-- `ψ_Y : ℂ[w,x] → ℂ[w,x][c]`, `w ↦ w`, `x_a ↦ x_a + c·Y_a` -/
def psiY (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) : Pwx m₁ m₂ m₃ →ₐ[ℂ] Polynomial (Pwx m₁ m₂ m₃) :=
  aeval fun o => Option.elim o (Polynomial.C (X none)) fun a =>
    Polynomial.C (X (some a)) + Polynomial.C (Y a) * Polynomial.X

theorem psiY_coeff_zero (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) (q : Pwx m₁ m₂ m₃) : (psiY Y q).coeff 0 = q := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have : (Polynomial.evalRingHom (0 : Pwx m₁ m₂ m₃)).comp (psiY Y).toRingHom = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [psiY]
    · rcases o with _ | a <;> simp [psiY]
  exact congrArg (fun φ : Pwx m₁ m₂ m₃ →+* Pwx m₁ m₂ m₃ => φ q) this

theorem derivative_psiY_X (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) (o : ZX m₁ m₂ m₃) :
    Polynomial.derivative (psiY Y (X o)) =
      ∑ a, psiY Y (pderiv (some a) (X o)) * Polynomial.C (Y a) := by
  classical
  rcases o with _ | b
  · simp [psiY, pderiv_X]
  · rw [Finset.sum_eq_single b]
    · simp [psiY, pderiv_X]
    · intro a _ hab
      rw [pderiv_X, Pi.single_apply, if_neg (fun h => hab (Option.some_injective _ h).symm), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ b) h

/-- the chain rule for `ψ_Y` -/
theorem derivative_psiY (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) (q : Pwx m₁ m₂ m₃) :
    Polynomial.derivative (psiY Y q) = ∑ a, psiY Y (pderiv (some a) q) * Polynomial.C (Y a) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [psiY]
  | add p r hp hr =>
    rw [map_add, Polynomial.derivative_add, hp, hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, derivative_psiY_X, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring

theorem psiY_coeff_one (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) (q : Pwx m₁ m₂ m₃) :
    (psiY Y q).coeff 1 = ∑ a, pderiv (some a) q * Y a := by
  have h := congrArg (fun P : Polynomial (Pwx m₁ m₂ m₃) => P.coeff 0) (derivative_psiY Y q)
  simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    psiY_coeff_zero] at h
  simpa using h

/-- `ψ_Y` after `z = w^d` is `ψ_{Y(w^d,x)}` -/
theorem map_cover_psiY (d : ℕ) (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) (q : Pwx m₁ m₂ m₃) :
    Polynomial.map (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom (psiY Y q) =
      psiY (fun a => coverSubst d (Y a)) (coverSubst d q) := by
  have : (Polynomial.mapAlgHom (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃)).comp (psiY Y) =
      (psiY (fun a => coverSubst d (Y a))).comp (coverHom d) := by
    refine MvPolynomial.algHom_ext fun o => ?_
    rcases o with _ | a
    · simp [psiY, coverHom]
    · simp [psiY, coverHom]; rfl
  exact congrArg (fun φ : Pwx m₁ m₂ m₃ →ₐ[ℂ] Polynomial (Pwx m₁ m₂ m₃) => φ q) this

/-- invariance on `x + 𝒰` as a polynomial identity in `c` -/
theorem psi_const (D : Pwx m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)
    (h : ∀ c : Kzx m₁ m₂ m₃, evalAtVec D (xK + c • fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) =
      algebraMap _ (Kzx m₁ m₂ m₃) D) :
    psiY Y D = Polynomial.C D := by
  haveI : Infinite (Kzx m₁ m₂ m₃) := Infinite.of_injective (Nat.cast : ℕ → Kzx m₁ m₂ m₃) Nat.cast_injective
  have hinj : Function.Injective (algebraMap (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃)) := IsFractionRing.injective _ _
  apply Polynomial.map_injective _ hinj
  refine Polynomial.funext fun c => ?_
  rw [Polynomial.map_C, Polynomial.eval_C, Polynomial.eval_map, ← h c]
  have : (Polynomial.eval₂RingHom (algebraMap (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃)) c).comp (psiY Y).toRingHom =
      (aeval (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃))
        ((xK + c • fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) :
          Pwx m₁ m₂ m₃ →ₐ[ℂ] Kzx m₁ m₂ m₃).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        Polynomial.coe_eval₂RingHom, MvPolynomial.algebraMap_eq]
      rw [show (psiY Y) (C r) = Polynomial.C (C r) from by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl, Polynomial.eval₂_C, aeval_C,
        IsScalarTower.algebraMap_apply ℂ (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃), MvPolynomial.algebraMap_eq]
    · rcases o with _ | a
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, psiY, aeval_X, Option.elim,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, genPt]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, psiY, aeval_X, Option.elim,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
          Polynomial.eval₂_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, xK, genPt]
        ring
  exact congrArg (fun φ : Pwx m₁ m₂ m₃ →+* Kzx m₁ m₂ m₃ => φ D) this

/-- invariance passes to divisors (prime factors invariant ⟹ every divisor invariant) -/
theorem evalAt_dvd_eq {N : Pwx m₁ m₂ m₃} (hN : N ≠ 0) (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
    (hp : ∀ p, Irreducible p → p ∣ N → evalAtVec p (xK + h) = algebraMap _ (Kzx m₁ m₂ m₃) p) :
    ∀ P, P ∣ N → evalAtVec P (xK + h) = algebraMap _ (Kzx m₁ m₂ m₃) P := by
  intro P
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd (zero_dvd_iff.1 h0) hN
  | h₂ u hu =>
    intro _
    obtain ⟨c, -, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu
    simp only [evalAtVec, aeval_C]
    rw [IsScalarTower.algebraMap_apply ℂ (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃), MvPolynomial.algebraMap_eq]
  | h₃ a p _ hpr ih =>
    intro hpa
    rw [show evalAtVec (p * a) (xK + h) = evalAtVec p (xK + h) * evalAtVec a (xK + h) from map_mul _ _ _,
      hp p hpr.irreducible (dvd_trans (dvd_mul_right p a) hpa), ih (dvd_trans (dvd_mul_left a p) hpa), map_mul]

theorem rot_one' (f : Pwx m₁ m₂ m₃) : rot 1 f = f := by
  have : (aeval fun o => Option.elim o (C 1 * X none) (fun a => X (some a)) : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃) =
      AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun o => ?_
    rcases o with _ | a <;> simp
  exact congrArg (fun φ : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃ => φ f) this

/-! ### (d) -/

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the polynomial fields of a plane `𝒰` -/
def posFields (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) :
    Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) :=
  {Y | (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰}

/-- **(d)**: `InvAlongAt` on the polynomial fields of every positive plane -/
theorem invAlongAt_of (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ)
    (inp : SepInputs MM S3 ED Δ Dx) (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (h𝒰 : PosPlaneAt MM S3 ED Δ 𝒰) : InvAlongAt inp (posFields 𝒰) := by
  classical
  intro Num Den hDen hrat hcop q hq hqd hqF Y hY
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h𝒰H, hact⟩ := h𝒰
  set inq := (inp.toPreE.toPre hΔ).toIn hDx
  obtain ⟨hwE, hw, hch⟩ := inp.w_spec
  have hFs := sepF_spec (inp.hfac _ hwE hw hch)
  -- a factor free of `x` has `dq = 0`
  by_cases hqx : InvolvesX q
  swap
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [pderiv_eq_zero_of_notMem_vars fun hv => hqx ⟨a, hv⟩, map_zero, zero_mul]
  -- step 1: `𝒟` with tangent factors
  obtain ⟨e, τ, hτw, hτc⟩ := exists_e_tau hΔ inq
  let src : SepSource MM S3 ED Δ Dx := ⟨inq.s₀, inq.hs₀, inq.AF, inq.hS, inq.hi, inq.hii, inq.hiii,
    inq.d, inq.hd, inq.w, inq.hw, e, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, pol_of hΔ inq, inq.F,
    inq.sepA⟩
  have hq1 : q * 1 ≠ 0 := by rw [mul_one]; exact hq.ne_zero
  obtain ⟨sb⟩ := sepBQ_of hΔ hDx src q 1 hq1 fun p hp hpq => by
    rw [mul_one] at hpq
    have hass := hp.associated_of_dvd hq hpq
    refine ⟨hass.dvd.trans hqd, ?_, fun i hpF => ?_⟩
    · obtain ⟨a, ha⟩ := hqx
      obtain ⟨u, hu⟩ := hass
      exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩
    · exact hqF i (hass.symm.trans (hp.associated_of_dvd (hFs i).1 hpF))
  have hd : 0 < inq.d := inq.hd
  have hq𝒟 : q ∣ sb.𝒟 := sb.𝒟_fac q hq (by rw [mul_one])
  set Λ := normDown inq.d sb.𝒟 with hΛdef
  have hΛ0 : Λ ≠ 0 := (isNormOf_normDown hd sb.𝒟).ne_zero hd sb.𝒟_ne
  -- step 2: the factors of `Λ`, hence `Λ`, are invariant on `x + 𝒰`
  have hfac : ∀ p, Irreducible p → p ∣ Λ → ∀ h ∈ 𝒰,
      evalAtVec p (xK + h) = algebraMap _ (Kzx m₁ m₂ m₃) p := by
    intro p hp hpd h hh
    have htan := sb.tangent p hp hpd
    have hprim := prim_of_dvd_prim sb.prim hpd
    have hpx := involvesX_of_dvd_prim hp sb.prim hpd
    obtain ⟨-, n, hn⟩ := tangent_b_planner MM S3 ED Δ hΔ p hp hpx htan
    have hnΔ : ∀ s ∈ Δ, n s = 0 := by
      by_contra hc
      push_neg at hc
      obtain ⟨pt, hpt, hne⟩ := hA p hp hprim hpx htan
      exact hne (hL p n hn hc pt hpt)
    exact evalAt_add_eq ED Δ 𝒰 h𝒰H hact (x_mem_Hgen MM.T) p n hn hnΔ h hh
  have hΛinv : ∀ c : Kzx m₁ m₂ m₃, evalAtVec Λ (xK + c • fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) =
      algebraMap _ (Kzx m₁ m₂ m₃) Λ := fun c =>
    evalAt_dvd_eq hΛ0 _ (fun p hp hpd => hfac p hp hpd _ (𝒰.smul_mem c hY)) Λ dvd_rfl
  -- step 3: constancy in `c`, after `z = w^d`
  have hψΛ := psi_const Λ Y hΛinv
  set Y' : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃ := fun a => coverSubst inq.d (Y a)
  have hcov := map_cover_psiY inq.d Y Λ
  rw [hψΛ, Polynomial.map_C] at hcov
  have hCne : Polynomial.C ((coverHom inq.d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom Λ) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]
    exact coverSubst_ne_zero hd hΛ0
  have h𝒟cov : sb.𝒟 ∣ coverSubst inq.d Λ := by
    rw [hΛdef, coverSubst_normDown hd]
    have h1 : rot (zetaPow inq.d ((⟨0, hd⟩ : Fin inq.d) : ℕ)) sb.𝒟 = sb.𝒟 := by
      simp only [zetaPow, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
      exact rot_one' _
    exact (dvd_of_eq h1.symm).trans
      (Finset.dvd_prod_of_mem (fun j : Fin inq.d => rot (zetaPow inq.d j) sb.𝒟) (Finset.mem_univ (⟨0, hd⟩ : Fin inq.d)))
  have hdvd : psiY Y' q ∣ Polynomial.C ((coverHom inq.d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom Λ) := by
    rw [hcov]
    exact map_dvd _ (hq𝒟.trans h𝒟cov)
  have hdeg : (psiY Y' q).natDegree = 0 := by
    have := Polynomial.natDegree_le_of_dvd hdvd hCne
    rwa [Polynomial.natDegree_C, Nat.le_zero] at this
  -- step 4: the coefficient of `c`
  have h1 : ∑ a, pderiv (some a) q * Y' a = 0 := by
    rw [← psiY_coeff_one]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact Nat.one_pos)
  have h2 := congrArg (evw inp.w) h1
  rw [map_sum, map_zero] at h2
  unfold dSet
  rw [← h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, show Y' a = coverSubst inq.d (Y a) from rfl]
  exact congrArg _ (evw_coverSubst (w := inp.w) inq.hw (Y a)).symm

end Sep

end S45

end Circle
