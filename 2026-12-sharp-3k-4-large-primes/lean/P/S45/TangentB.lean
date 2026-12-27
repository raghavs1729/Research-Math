import P.S45.JointDecomp
import P.S45.TangentAlg
import P.Circle.ValStatements
import P.S45.PoleInertia
import Mathlib.RingTheory.Nullstellensatz

/-!
# S45/TangentB — B4.7 (`tangentDivisor`) (b), the product formula on `H`

Source: w2-a7.tex, Lemma `lem:w2-tangdiv` (b), whose proof refers to w2-a6.tex Lemma `lem:w2-tangency` (c):
"regular kernel sections differentiate `Π` into multiples of `Π`; zeros of `Π|_H` at maximal-rank points
would propagate along the line in direction `x`, against `Π(z,x) ≠ 0`; so `Π|_H` is a product of joint
eigenforms". Formalized here without analysis:

* the maximal-rank points of `H ⊗ K̄` are those off `⋃_s {λ_s = 0}` (`det_op`, `exists_minor`: a principal
  minor of `ι_h τ_z` is `det A_h · det ω_J = ∏ λ_s(h)^{2 d_s} · det ω_J`);
* the regular kernel sections near such a point are the Cramer fields `cramerVec Mpoly J k` (polynomial
  kernel fields), and along the line `z' + σ x ⊆ H` the combination `Σ_k x_k Y^{(k)}` is `det(·_J) · x`;
* "differentiate into multiples" is the hypothesis `hdvd`: `D ∣ Σ_a ∂_a D · Y_a` for every polynomial
  kernel field `Y` (from tangency: `dvd_of_tangent`);
* "propagate along the line" is the first-order relation `m ψ' = G ψ` with `m(0) ≠ 0`, so `ψ(0) = 0` forces
  `ψ ≡ 0` (`TA.eq_zero_of_first_order`), against the leading coefficient `D(z,x)` (homogeneity, `HomogX`);
* "so `Π|_H` is a product of eigenforms" is the Nullstellensatz over `K̄` plus unique factorization.

Main results: `tangent_line_ne_zero`, **`tangent_b_core`** (∃ `n`, `D(z,h) = D(z,x) ∏ λ_s(h)^{n_s}` on `H`),
`dvd_of_tangent`.
-/

open MvPolynomial Matrix Module CommutingOps

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

section Lines

variable (T : Trio m₁ m₂ m₃)

/-- the line `σ ↦ (z, y₀ + σ y₁)` as a ring map `ℂ[z,x] → K̄[σ]` -/
def lineHom (y₀ y₁ : Idx m₁ m₂ m₃ → 𝕂) : Rx →+* Polynomial 𝕂 :=
  MvPolynomial.eval₂Hom ((Polynomial.C).comp (algebraMap ℂ 𝕂))
    fun o => o.elim (Polynomial.C (zF 𝕂 T)) fun a => Polynomial.C (y₀ a) + Polynomial.X * Polynomial.C (y₁ a)

theorem spec_C (y : Idx m₁ m₂ m₃ → 𝕂) (c : ℂ) : spec T 𝕂 y (C c) = algebraMap ℂ 𝕂 c := by
  rw [spec, eval₂Hom_C, RingHom.comp_apply]
  exact (IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂 c).symm

theorem eval_lineHom (y₀ y₁ : Idx m₁ m₂ m₃ → 𝕂) (μ : 𝕂) (p : Rx) :
    (lineHom T y₀ y₁ p).eval μ = spec T 𝕂 (y₀ + μ • y₁) p := by
  have : (Polynomial.evalRingHom μ).comp (lineHom T y₀ y₁) = spec T 𝕂 (y₀ + μ • y₁) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, lineHom, eval₂Hom_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
      exact (spec_C T _ c).symm
    · intro o
      rcases o with _ | a
      · simp [lineHom, spec]
      · simp only [RingHom.comp_apply, lineHom, eval₂Hom_X', Option.elim, Polynomial.coe_evalRingHom,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, spec,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact congrArg (fun f : Rx →+* 𝕂 => f p) this

/-- chain rule for a ring map `ℂ[z,x] → K̄[σ]` fixing constants, from the variables -/
theorem derivative_comp (φ : Rx →+* Polynomial 𝕂) (w : Idx m₁ m₂ m₃ → 𝕂)
    (hC : ∀ c : ℂ, Polynomial.derivative (φ (C c)) = 0)
    (hX : ∀ o, Polynomial.derivative (φ (X o)) =
      ∑ a, φ (pderiv (some a) (X o)) * Polynomial.C (w a)) (p : Rx) :
    Polynomial.derivative (φ p) = ∑ a, φ (pderiv (some a) p) * Polynomial.C (w a) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hC]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add, hp, hq, add_mul,
      Finset.sum_add_distrib]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, hX]
    have e1 : ∀ a, pderiv (some a) (p * X o) = pderiv (some a) p * X o + p * pderiv (some a) (X o) :=
      fun a => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    simp only [e1, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring

/-- chain rule along a line -/
theorem derivative_lineHom (y₀ y₁ : Idx m₁ m₂ m₃ → 𝕂) (p : Rx) :
    Polynomial.derivative (lineHom T y₀ y₁ p) =
      ∑ a, lineHom T y₀ y₁ (pderiv (some a) p) * Polynomial.C (y₁ a) := by
  refine derivative_comp _ y₁ (fun c => by simp [lineHom]) (fun o => ?_) p
  rcases o with _ | b
  · simp [lineHom, pderiv_X]
  · simp only [lineHom, eval₂Hom_X', Option.elim, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X, zero_add,
      one_mul, mul_zero, add_zero, pderiv_X]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      rw [Pi.single_eq_of_ne (by simpa using hab.symm)]; simp
    · simp

end Lines

section Homog

variable (T : Trio m₁ m₂ m₃)

/-- homogeneity in `x` under scaling -/
theorem spec_smul {D : Rx} {δ : ℕ} (hD : ∀ c ∈ D.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = δ)
    (μ : 𝕂) (y : Idx m₁ m₂ m₃ → 𝕂) : spec T 𝕂 (μ • y) D = μ ^ δ * spec T 𝕂 y D := by
  simp only [spec, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hD c hc]
  ring

end Homog

section Cramer

variable {R S : Type*} [CommRing R] [CommRing S] {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

theorem cramerVec_map (f : R →+* S) (M : Matrix n n R) (a : κ → n) (k v : n) :
    TA.cramerVec (M.map f) a k v = f (TA.cramerVec M a k v) := by
  classical
  unfold TA.cramerVec
  split_ifs with h1 h2
  · rw [map_neg, RingHom.map_mulVec, submatrix_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_adjugate]
    rfl
  · rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  · simp

end Cramer

/-! ## the setting -/

variable {T : Trio m₁ m₂ m₃} (ED : EigenData T)

theorem toBar_mem_kerF {h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hh : h ∈ Hgen T) : toBar h ∈ kerF 𝕂 T := by
  rw [kerF, LinearMap.mem_ker, mulVecLin_apply, omega_eq_map]
  have h0 : (omegaGen T) *ᵥ h = 0 := hh
  funext v
  have := congrArg (algebraMap (Kzx m₁ m₂ m₃) 𝕂) (congrFun h0 v)
  simpa [mulVec, dotProduct, toBar, map_sum] using this

theorem x_mem_Hgen' (T : Trio m₁ m₂ m₃) :
    (fun v => genPt (some v) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) ∈ Hgen T := by
  have hT := T3_isAlt3 T (Kzx m₁ m₂ m₃)
  have h1 : T3 T (Kzx m₁ m₂ m₃) (xF (Kzx m₁ m₂ m₃) T) (xF (Kzx m₁ m₂ m₃) T) = 0 :=
    LinearMap.ext fun v => hT.h12 _ v
  have h2 := (mem_ker_T3 T (Kzx m₁ m₂ m₃) (xF (Kzx m₁ m₂ m₃) T)).1 h1
  have e : contract (T.tauZ (zF (Kzx m₁ m₂ m₃) T)) (xF (Kzx m₁ m₂ m₃) T) = omegaGen T := by
    rw [omega_eq_map]; ext v w; simp
  rw [kerF, LinearMap.mem_ker, mulVecLin_apply, e] at h2
  exact h2

theorem xF_mem_kerF : xF 𝕂 T ∈ kerF 𝕂 T := toBar_mem_kerF (x_mem_Hgen' T)

/-- the contraction with a kernel vector kills `x` -/
theorem contract_mulVec_xF {y : Idx m₁ m₂ m₃ → 𝕂} (hy : y ∈ kerF 𝕂 T) :
    contract (T.tauZ (zF 𝕂 T)) y *ᵥ xF 𝕂 T = 0 := by
  have hT := T3_isAlt3 T 𝕂
  have hy' : T3 T 𝕂 (xF 𝕂 T) y = 0 := (mem_ker_T3 T 𝕂 y).2 hy
  funext v
  have h1 : T3 T 𝕂 y (Pi.single v 1) (xF 𝕂 T) = 0 := by
    rw [T3_swap23, hT.swap12, hy']; simp
  rw [T3_apply, single_dotProduct, one_mul] at h1
  exact h1

/-! ## the line argument -/

section LineArg

variable (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hdvd : ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
    (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T →
      D ∣ ∑ a, pderiv (some a) D * Y a)

include hdvd in
/-- **the line argument** (`lem:w2-tangency` (c)): with `κ, a` a principal index set of size `rank ω`
on which `det ω_aa ≠ 0`, if `z' ∈ H ⊗ K̄` has `det (ι_{z'} τ)_{aa} ≠ 0` and `D(z, z') = 0`, then
`D(z, z' + σ x) ≡ 0` in `σ`. -/
theorem line_zero {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ → Idx m₁ m₂ m₃)
    (ha : Function.Injective a) (hcard : Fintype.card κ = (omegaGen T).rank)
    (hω : ((omegaGen T).submatrix a a).det ≠ 0)
    {z' : Idx m₁ m₂ m₃ → 𝕂} (hz' : z' ∈ kerF 𝕂 T)
    (hdet : ((contract (T.tauZ (zF 𝕂 T)) z').submatrix a a).det ≠ 0)
    (h0 : spec T 𝕂 z' D = 0) : lineHom T z' (xF 𝕂 T) D = 0 := by
  classical
  set φ := lineHom T z' (xF 𝕂 T)
  set Mp := T.Mpoly
  have hz : (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ≠ 0 := by
    have := zF_ne_zero T (Kzx m₁ m₂ m₃)
    simpa [zF] using this
  -- the Cramer fields are polynomial kernel fields
  have hkf : ∀ k ∈ TA.freeIdx a, (fun b => algebraMap Rx (Kzx m₁ m₂ m₃) (TA.cramerVec Mp a k b)) ∈
      Hgen T := by
    intro k hk
    have hk' : k ∉ Set.range a := by simpa [TA.freeIdx] using hk
    set c := ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ T.Nbig.toNat)
    have hc : c ≠ 0 := pow_ne_zero _ hz
    set M' := c • omegaGen T
    have hM' : Mp.map (algebraMap Rx (Kzx m₁ m₂ m₃)) = M' := T.Mpoly_map
    have hdet' : (M'.submatrix a a).det ≠ 0 := by
      rw [show M'.submatrix a a = c • (omegaGen T).submatrix a a from rfl, det_smul]
      exact mul_ne_zero (pow_ne_zero _ hc) hω
    have hrk : M'.rank ≤ Fintype.card κ := by
      rw [hcard, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
    have h1 := TA.mulVec_cramer M' ha hdet' hrk hk'
    have h2 : (fun b => algebraMap Rx (Kzx m₁ m₂ m₃) (TA.cramerVec Mp a k b)) =
        TA.cramerVec M' a k := by
      funext b; rw [← hM', cramerVec_map]
    show omegaGen T *ᵥ _ = 0
    rw [h2]
    rw [show M' = c • omegaGen T from rfl, smul_mulVec] at h1
    exact (smul_eq_zero.1 h1).resolve_left hc
  have hg0 : ∀ k, ∃ g : Rx, k ∈ TA.freeIdx a →
      ∑ b, pderiv (some b) D * TA.cramerVec Mp a k b = D * g := by
    intro k
    by_cases hk : k ∈ TA.freeIdx a
    · obtain ⟨g, hg⟩ := hdvd _ (hkf k hk); exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose g hg using hg0
  -- the matrix along the line
  set M'' := Mp.map φ
  have hrow : M'' *ᵥ (fun b => Polynomial.C (xF 𝕂 T b)) = 0 := by
    funext v
    apply Polynomial.funext
    intro μ
    have hspec : Mp.map (spec T 𝕂 (z' + μ • xF 𝕂 T)) =
        (zF 𝕂 T ^ T.Nbig.toNat) • contract (T.tauZ (zF 𝕂 T)) (z' + μ • xF 𝕂 T) := Mpoly_spec T 𝕂 _
    have hker : z' + μ • xF 𝕂 T ∈ kerF 𝕂 T :=
      Submodule.add_mem _ hz' (Submodule.smul_mem _ _ xF_mem_kerF)
    have h1 := congrFun (contract_mulVec_xF hker) v
    rw [Pi.zero_apply] at h1
    have h2 : (Mp.map (spec T 𝕂 (z' + μ • xF 𝕂 T)) *ᵥ xF 𝕂 T) v = 0 := by
      rw [hspec, smul_mulVec, Pi.smul_apply, h1, smul_zero]
    simp only [mulVec, dotProduct, map_apply] at h2
    simp only [mulVec, dotProduct, M'', map_apply, Pi.zero_apply, Polynomial.eval_zero,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, φ, eval_lineHom]
    exact h2
  have hcr := TA.det_smul_eq_sum_cramer M'' ha _ (fun i => by rw [hrow]; rfl)
  set m := (M''.submatrix a a).det
  -- `m ψ' = G ψ`
  have hode : m * Polynomial.derivative (φ D) =
      (∑ k ∈ TA.freeIdx a, Polynomial.C (xF 𝕂 T k) * φ (g k)) * φ D := by
    have hent : ∀ b, m * Polynomial.C (xF 𝕂 T b) =
        ∑ k ∈ TA.freeIdx a, Polynomial.C (xF 𝕂 T k) * φ (TA.cramerVec Mp a k b) := by
      intro b
      have := congrFun hcr b
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun k _ => by rw [cramerVec_map]
    calc m * Polynomial.derivative (φ D)
        = ∑ b, φ (pderiv (some b) D) * (m * Polynomial.C (xF 𝕂 T b)) := by
          rw [derivative_lineHom, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b, φ (pderiv (some b) D) *
            ∑ k ∈ TA.freeIdx a, Polynomial.C (xF 𝕂 T k) * φ (TA.cramerVec Mp a k b) :=
          Finset.sum_congr rfl fun b _ => by rw [hent b]
      _ = ∑ k ∈ TA.freeIdx a, Polynomial.C (xF 𝕂 T k) *
            φ (∑ b, pderiv (some b) D * TA.cramerVec Mp a k b) := by
          simp only [Finset.mul_sum, map_sum, map_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ k ∈ TA.freeIdx a, Polynomial.C (xF 𝕂 T k) * φ (D * g k) :=
          Finset.sum_congr rfl fun k hk => by rw [hg k hk]
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  have hm0 : m.eval 0 ≠ 0 := by
    have : m.eval 0 = ((Mp.map (spec T 𝕂 z')).submatrix a a).det := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, map_apply, submatrix_apply, Polynomial.coe_evalRingHom,
        M'']
      rw [eval_lineHom]; simp
    rw [this, Mpoly_spec, show ((zF 𝕂 T ^ T.Nbig.toNat) • contract (T.tauZ (zF 𝕂 T)) z').submatrix a a
      = (zF 𝕂 T ^ T.Nbig.toNat) • (contract (T.tauZ (zF 𝕂 T)) z').submatrix a a from rfl, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (zF_ne_zero T 𝕂))) hdet
  have hψ0 : (φ D).eval 0 = 0 := by rw [eval_lineHom]; simpa using h0
  exact TA.eq_zero_of_first_order hm0 hψ0 hode

theorem spec_xF (p : Rx) : spec T 𝕂 (xF 𝕂 T) p = polyBar p := by
  have : spec T 𝕂 (xF 𝕂 T) = (algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp (algebraMap Rx (Kzx m₁ m₂ m₃)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [spec, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply]; rfl
    · intro o
      rw [spec, MvPolynomial.eval₂Hom_X']
      rcases o with _ | a <;> rfl
  rw [this]; rfl

theorem spec_toBar (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (p : Rx) :
    spec T 𝕂 (toBar h) p = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (evalAtVec p h) := by
  have : spec T 𝕂 (toBar h) = (algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp
      (aeval (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) h) : Rx →ₐ[ℂ] Kzx m₁ m₂ m₃).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [spec_C, RingHom.comp_apply]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      exact (IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂 c)
    · intro o; rcases o with _ | a <;> simp [spec, toBar, zF]
  rw [this]; rfl

include hdvd in
/-- **no zero of `D` off the eigenform hyperplanes**: if `z' ∈ H ⊗ K̄` and `∏ λ_s(z') ≠ 0` then
`D(z, z') ≠ 0` (`D` homogeneous in `x`, `D ≠ 0`, divisibility for kernel fields) -/
theorem tangent_line_ne_zero (hD0 : D ≠ 0)
    (hhom : ∃ δ : ℕ, ∀ c ∈ D.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = δ)
    {z' : Idx m₁ m₂ m₃ → 𝕂} (hz' : z' ∈ kerF 𝕂 T) (hlam : ∏ s, ED.lam s z' ≠ 0) :
    spec T 𝕂 z' D ≠ 0 := by
  classical
  intro h0
  obtain ⟨δ, hδ⟩ := hhom
  obtain ⟨C', hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  have hspan : Submodule.span 𝕂 (Set.range fun i : Idx m₁ m₂ m₃ =>
      (Pi.single i 1 : Idx m₁ m₂ m₃ → 𝕂)) = ⊤ := by
    have h0 := (Pi.basisFun 𝕂 (Idx m₁ m₂ m₃)).span_eq
    rwa [show (⇑(Pi.basisFun 𝕂 (Idx m₁ m₂ m₃)) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → 𝕂) =
      fun i => Pi.single i 1 from funext fun i => Pi.basisFun_apply 𝕂 _ i] at h0
  obtain ⟨κ, hκ, hκd, a, ha, hcard, hdet0, hdet⟩ := exists_minor hT (T3_maximal T 𝕂) hC _ hspan
  simp only [T3_single] at hdet0 hdet
  have hcard' : Fintype.card κ = (omegaGen T).rank := by
    rw [hcard, finrank_range_T3, omega_eq_map, rank_map_field]
  have hω : ((omegaGen T).submatrix a a).det ≠ 0 := by
    intro hz
    apply hdet0
    have : (of fun i j => contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T) (a i) (a j)) =
        ((omegaGen T).submatrix a a).map (algebraMap (Kzx m₁ m₂ m₃) 𝕂) := by
      rw [omega_eq_map]; rfl
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero]
  have hz'k : z' ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := (mem_ker_T3 T 𝕂 z').2 hz'
  have hdz : ((contract (T.tauZ (zF 𝕂 T)) z').submatrix a a).det ≠ 0 := by
    have h1 := hdet ⟨z', hz'k⟩
    rw [det_op ED hT hC] at h1
    have e : (contract (T.tauZ (zF 𝕂 T)) z').submatrix a a =
        of fun i j => contract (T.tauZ (zF 𝕂 T)) z' (a i) (a j) := rfl
    rw [e, h1]
    refine mul_ne_zero ?_ hdet0
    refine Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ ?_
    exact (Finset.prod_ne_zero_iff.1 hlam) s (Finset.mem_univ s)
  have hψ := line_zero D hdvd a ha hcard' hω hz' hdz h0
  -- homogeneity: `D(z, x + μ z')` vanishes for every `μ ≠ 0`
  have : Infinite 𝕂 := Infinite.of_injective _ ((algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective.comp
    (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)))
  set χ := lineHom T (xF 𝕂 T) z' D
  have hroot : ∀ μ : 𝕂, μ ≠ 0 → χ.IsRoot μ := by
    intro μ hμ
    rw [Polynomial.IsRoot, eval_lineHom]
    have e : xF 𝕂 T + μ • z' = μ • (z' + μ⁻¹ • xF 𝕂 T) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hμ, one_smul, add_comm]
    rw [e, spec_smul T hδ, ← eval_lineHom, hψ, Polynomial.eval_zero, mul_zero]
  have hχ : χ = 0 := Polynomial.eq_zero_of_infinite_isRoot χ
    (((Set.finite_singleton (0 : 𝕂)).infinite_compl).mono fun μ hμ => hroot μ hμ)
  have h1 := congrArg (Polynomial.eval 0) hχ
  rw [eval_lineHom, zero_smul, add_zero, spec_xF, Polynomial.eval_zero] at h1
  have hinj : Function.Injective (polyBar : Rx → 𝕂) :=
    (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective.comp
      (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))
  exact hD0 (hinj (h1.trans (by simp [polyBar])))

/-! ## the product formula -/

include hdvd in
/-- **B4.7 (b), product formula** (without "`n_s = 0` on `Δ`"): for every `h ∈ H` over `ℂ(z,x)`,
`D(z, h) = D(z, x) ∏_s λ_s(h)^{n_s}`. -/
theorem tangent_b_core (hD0 : D ≠ 0)
    (hhom : ∃ δ : ℕ, ∀ c ∈ D.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = δ) :
    ∃ n : Fin ED.n → ℕ, ∀ h ∈ Hgen T, algebraMap _ 𝕂 (evalAtVec D h) =
      polyBar D * ∏ s, ED.lam s (toBar h) ^ n s := by
  classical
  obtain ⟨p, V, -, hker⟩ := exists_kernel_param T 𝕂
  let vb : Fin p → Idx m₁ m₂ m₃ → 𝕂 := fun k v => algebraMap _ 𝕂 (V v k)
  have hsum : ∀ c : Fin p → 𝕂, V.map (algebraMap (Kzx m₁ m₂ m₃) 𝕂) *ᵥ c = ∑ k, c k • vb k := by
    intro c; funext v
    simp [mulVec, dotProduct, vb, mul_comm]
  let Φh : Rx →+* MvPolynomial (Fin p) 𝕂 := MvPolynomial.eval₂Hom
    ((MvPolynomial.C).comp (algebraMap ℂ 𝕂))
    fun o => o.elim (MvPolynomial.C (zF 𝕂 T)) fun a => ∑ k, X k * MvPolynomial.C (vb k a)
  have hΦ : ∀ c : Fin p → 𝕂, MvPolynomial.eval c (Φh D) = spec T 𝕂 (∑ k, c k • vb k) D := by
    intro c
    have : (MvPolynomial.eval c).comp Φh = spec T 𝕂 (∑ k, c k • vb k) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, Φh, eval₂Hom_C, eval_C]
        exact (spec_C T _ r).symm
      · intro o
        rcases o with _ | a
        · simp [Φh, spec]
        · simp only [RingHom.comp_apply, Φh, eval₂Hom_X', Option.elim, map_sum, map_mul, eval_X,
            eval_C, spec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact congrArg (fun f : Rx →+* 𝕂 => f D) this
  let L : Fin ED.n → MvPolynomial (Fin p) 𝕂 := fun s =>
    ∑ k, X k * MvPolynomial.C (ED.lam s (vb k))
  have hL : ∀ (c : Fin p → 𝕂) s, MvPolynomial.eval c (L s) = ED.lam s (∑ k, c k • vb k) := by
    intro c s
    simp [L, map_sum, map_smul, mul_comm]
  -- the generic point in the parametrization
  obtain ⟨cx, hcx⟩ := (hker _).1 xF_mem_kerF
  have hxs : ∑ k, cx k • vb k = xF 𝕂 T := by rw [← hsum, ← hcx]
  have hlx : ∀ s, ED.lam s (xF 𝕂 T) = 1 := fun s => ED.at_x s
  have hLdeg : ∀ s, (L s).totalDegree = 1 := by
    intro s
    apply le_antisymm
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    · by_contra hlt
      rw [not_le] at hlt
      have h0 : (L s).totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
      have h1 := hL cx s
      rw [hxs, hlx, h0, MvPolynomial.eval_C] at h1
      have h2 := hL 0 s
      rw [h0, MvPolynomial.eval_C] at h2
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at h2
      rw [h2] at h1; exact zero_ne_one h1
  -- the Nullstellensatz
  have hvan : (∏ s, L s) ∈ MvPolynomial.vanishingIdeal 𝕂
      (MvPolynomial.zeroLocus 𝕂 (Ideal.span {Φh D})) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro c hc
    have hc0 : MvPolynomial.eval c (Φh D) = 0 := by
      have := (MvPolynomial.mem_zeroLocus_iff.1 hc) _ (Ideal.subset_span rfl)
      exact this
    change MvPolynomial.eval c _ = 0
    rw [map_prod]
    by_contra hne
    have hk : ∑ k, c k • vb k ∈ kerF 𝕂 T := by
      rw [← hsum]; exact (hker _).2 ⟨c, rfl⟩
    refine tangent_line_ne_zero ED D hdvd hD0 hhom hk ?_ (by rw [← hΦ]; exact hc0)
    simpa only [hL] using hne
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨N, hN⟩ := hvan
  rw [Ideal.mem_span_singleton] at hN
  obtain ⟨c0, n, hfac⟩ := TA.eq_C_mul_prod_of_dvd L hLdeg N (Φh D) hN
  have hc0 : c0 = polyBar D := by
    have h1 := congrArg (MvPolynomial.eval cx) hfac
    rw [hΦ, hxs, spec_xF, map_mul, MvPolynomial.eval_C, map_prod] at h1
    simp only [map_pow, hL, hxs, hlx, one_pow, Finset.prod_const_one, mul_one] at h1
    exact h1.symm
  refine ⟨n, fun h hh => ?_⟩
  obtain ⟨ch, hch⟩ := (hker _).1 (toBar_mem_kerF hh)
  have hhs : ∑ k, ch k • vb k = toBar h := by rw [← hsum, ← hch]
  have h1 := congrArg (MvPolynomial.eval ch) hfac
  rw [hΦ, hhs, spec_toBar, map_mul, MvPolynomial.eval_C, map_prod, hc0] at h1
  simp only [map_pow, hL, hhs] at h1
  exact h1

end LineArg

/-! ## divisibility from tangency -/

theorem polyBar_sum_mul {ι : Type*} (s : Finset ι) (f g : ι → Rx) :
    polyBar (∑ i ∈ s, f i * g i) = ∑ i ∈ s, polyBar (f i) * polyBar (g i) := by
  simp [polyBar, map_sum, map_mul]

/-- **tangency gives divisibility** for every polynomial kernel field: if every `d_iD` kills the
regular vectors of `G` (the original hypothesis of `tangentDivisor`, at one extension `v`), then
`D ∣ Σ_a ∂_a D · Y_a` -/
theorem dvd_of_tangent (Δ : Finset (Fin ED.n)) (hΔ : Δ.Nonempty) {D : Rx} (hD : Irreducible D)
    {v : Valuation 𝕂 Γq} (hv : IsPadicExt D v)
    (htan : ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1)
    (Y : Idx m₁ m₂ m₃ → Rx) (hY : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T) :
    D ∣ ∑ a, pderiv (some a) D * Y a := by
  classical
  obtain ⟨s, hs⟩ := hΔ
  set g : Idx m₁ m₂ m₃ → 𝕂 := toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)
  have hg : g ∈ Gsp ED Δ :=
    Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs (ker_le_joint ED s (toBar_mem_kerF hY)))
  have hreg : ∀ a, v (g a) ≤ 1 := fun a => v_polyBar_le_one hD hv (Y a)
  have hi : ∀ i : Fin 3, D ∣ ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      pderiv (some a) D * Y a := by
    intro i
    by_contra hnd
    have h1 := htan i g hg hreg
    have h2 : dListApply D i g = polyBar (∑ a ∈ Finset.univ.filter
        (fun a : Idx m₁ m₂ m₃ => listOf a = i), pderiv (some a) D * Y a) := by
      rw [polyBar_sum_mul]; rfl
    have hr0 : (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        pderiv (some a) D * Y a) ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero _)
    rw [h2, v_polyBar_eq_one hv hr0 hnd] at h1
    exact absurd (lt_of_le_of_lt h1 expNeg_one_lt_one) (lt_irrefl _)
  rw [← Finset.sum_fiberwise Finset.univ listOf]
  exact Finset.dvd_sum fun i _ => hi i

/-! ## homogeneity from the Euler field -/

section Euler

/-- the Euler operator in `x` -/
def eulerX (p : Rx) : Rx := ∑ a : Idx m₁ m₂ m₃, X (some a) * pderiv (some a) p

/-- `x ↦ t x` as a ring map `ℂ[z,x] → ℂ[z,x][t]` -/
def scaleHom : Rx →ₐ[ℂ] Polynomial Rx :=
  aeval fun o => o.elim (Polynomial.C (X none)) fun a => Polynomial.C (X (some a)) * Polynomial.X

/-- `x`-degree of a monomial -/
def degX (c : ZX m₁ m₂ m₃ →₀ ℕ) : ℕ := ∑ a : Idx m₁ m₂ m₃, c (some a)

theorem eval_one_scaleHom (p : Rx) : (scaleHom p).eval 1 = p := by
  have : (Polynomial.evalRingHom (1 : Rx)).comp (scaleHom : Rx →ₐ[ℂ] Polynomial Rx).toRingHom =
      RingHom.id Rx := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [scaleHom, Polynomial.eval_C]
    · intro o; rcases o with _ | a <;> simp [scaleHom]
  exact congrArg (fun f : Rx →+* Rx => f p) this

theorem scaleHom_monomial (c : ZX m₁ m₂ m₃ →₀ ℕ) (r : ℂ) :
    scaleHom (monomial c r) = Polynomial.C (monomial c r) * Polynomial.X ^ degX c := by
  rw [scaleHom, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [Option.elim, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, degX]
  have hm : monomial c r = C r * (X none ^ c none * ∏ a : Idx m₁ m₂ m₃, X (some a) ^ c (some a)) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  rw [hm]
  simp only [map_mul, map_pow, map_prod, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  ring

theorem coeff_scaleHom (p : Rx) (k : ℕ) :
    (scaleHom p).coeff k = ∑ c ∈ p.support.filter (fun c => degX c = k), monomial c (p.coeff c) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [scaleHom_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

theorem X_mul_derivative_scaleHom (p : Rx) :
    Polynomial.X * Polynomial.derivative (scaleHom p) = scaleHom (eulerX p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [scaleHom, eulerX]
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, mul_add, hp, hq, ← map_add]
    congr 1
    simp only [eulerX, map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p o hp =>
    have e1 : eulerX (p * X o) = eulerX p * X o + p * eulerX (X o) := by
      simp only [eulerX, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : Polynomial.X * Polynomial.derivative (scaleHom (X o)) = scaleHom (eulerX (X o)) := by
      rcases o with _ | b
      · simp only [scaleHom, aeval_X, Option.elim, Polynomial.derivative_C, mul_zero, eulerX, pderiv_X]
        rw [Finset.sum_eq_zero fun a _ => by
          rw [Pi.single_eq_of_ne (show (none : ZX m₁ m₂ m₃) ≠ some a by simp), mul_zero], map_zero]
      · simp only [scaleHom, aeval_X, Option.elim, Polynomial.derivative_mul, Polynomial.derivative_C,
          Polynomial.derivative_X, zero_mul, mul_one, zero_add, eulerX, pderiv_X]
        rw [Finset.sum_eq_single b]
        · rw [Pi.single_eq_same, mul_one, aeval_X]; simp only [Option.elim]; ring
        · intro a _ hab
          rw [Pi.single_eq_of_ne (by simpa using hab.symm)]; simp
        · simp
    rw [map_mul, Polynomial.derivative_mul, e1, map_add, map_mul, map_mul, ← e2, ← hp]
    ring

/-- **homogeneity from `D ∣ E D`** -/
theorem homogX_of_dvd_euler {D : Rx} (hD0 : D ≠ 0) (h : D ∣ eulerX D) :
    ∃ δ : ℕ, ∀ c ∈ D.support, degX c = δ := by
  classical
  obtain ⟨g, hg⟩ := h
  have key := X_mul_derivative_scaleHom D
  rw [hg, map_mul] at key
  have hinj : ∀ p : Rx, scaleHom p = 0 → p = 0 := fun p hp => by
    rw [← eval_one_scaleHom p, hp, Polynomial.eval_zero]
  have hD' : scaleHom D ≠ 0 := fun h0 => hD0 (hinj D h0)
  -- `scaleHom g` is constant
  have hgc : (scaleHom g).natDegree = 0 := by
    by_cases hg0 : scaleHom g = 0
    · rw [hg0, Polynomial.natDegree_zero]
    have h1 : (scaleHom D * scaleHom g).natDegree = (scaleHom D).natDegree + (scaleHom g).natDegree :=
      Polynomial.natDegree_mul hD' hg0
    have h2 : (Polynomial.X * Polynomial.derivative (scaleHom D)).natDegree ≤ (scaleHom D).natDegree := by
      by_cases hd' : Polynomial.derivative (scaleHom D) = 0
      · rw [hd', mul_zero, Polynomial.natDegree_zero]; omega
      have hd : (scaleHom D).natDegree ≠ 0 := fun hd => hd' (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C])
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X]
      have := Polynomial.natDegree_derivative_lt (p := scaleHom D) hd; omega
    rw [key] at h2; omega
  set g₀ := (scaleHom g).coeff 0
  have hgC : scaleHom g = Polynomial.C g₀ := Polynomial.eq_C_of_natDegree_eq_zero hgc
  have hcoef : ∀ k : ℕ, (k : Rx) * (scaleHom D).coeff k = (scaleHom D).coeff k * g₀ := by
    intro k
    have := congrArg (fun q : Polynomial Rx => q.coeff k) key
    simp only [hgC, Polynomial.coeff_mul_C] at this
    rw [← this]
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  have hne : ∀ c ∈ D.support, (scaleHom D).coeff (degX c) ≠ 0 := by
    intro c hc h0
    have := congrArg (fun q : Rx => q.coeff c) h0
    rw [coeff_scaleHom, coeff_sum, Finset.sum_eq_single c] at this
    · rw [coeff_monomial, if_pos rfl] at this
      exact (mem_support_iff.1 hc) (by simpa using this)
    · intro c' _ hc'; rw [coeff_monomial, if_neg (Ne.symm hc')]
    · intro hc'; simp [hc] at hc'
  obtain ⟨c₀, hc₀⟩ := MvPolynomial.ne_zero_iff.1 hD0
  rw [← mem_support_iff] at hc₀
  refine ⟨degX c₀, fun c hc => ?_⟩
  have h1 : ((degX c : ℕ) : Rx) = g₀ :=
    mul_right_cancel₀ (hne c hc) ((hcoef _).trans (mul_comm _ _))
  have h2 : ((degX c₀ : ℕ) : Rx) = g₀ :=
    mul_right_cancel₀ (hne c₀ hc₀) ((hcoef _).trans (mul_comm _ _))
  exact_mod_cast h1.trans h2.symm

end Euler

/-! ## B4.7 (b), product formula, from hypotheses -/

/-- **B4.7 (b), product formula, in language**: under the hypotheses of
`tangentDivisor` (`D` irreducible, tangency `htan` at every extension of the `D`-adic order) and the
existence of one such extension, `D` is homogeneous in `x` and there are exponents `n` with
`D(z, h) = D(z, x) ∏_s λ_s(h)^{n_s}` for all `h ∈ H`. ("`n_s = 0` on `Δ`" is not claimed here.) -/
theorem tangent_b_product (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hD : Irreducible D)
    (htan : ∀ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt D v →
      ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1)
    (hv0 : ∃ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt D v) :
    HomogX D ∧ ∃ n : Fin ED.n → ℕ, ∀ h ∈ Hgen MM.T,
      algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) = polyBar D * ∏ s, ED.lam s (toBar h) ^ n s := by
  obtain ⟨v, hv⟩ := hv0
  have hne : Δ.Nonempty := by
    obtain ⟨-, -, -, -, -, -, -, horb, -⟩ := hΔ
    obtain ⟨s, hs⟩ := horb.1
    exact ⟨s, hs⟩
  have hdvd := dvd_of_tangent ED Δ hne hD hv (htan v hv)
  have hhom : ∃ δ : ℕ, ∀ c ∈ D.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = δ := by
    refine homogX_of_dvd_euler hD.ne_zero ?_
    have := hdvd (fun a => X (some a)) (x_mem_Hgen' MM.T)
    simpa only [eulerX, mul_comm] using this
  exact ⟨hhom, tangent_b_core ED D hdvd hD.ne_zero hhom⟩

end S45

end Circle
