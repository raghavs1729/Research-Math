import P.S3.OrbitSection
import P.S3.OrbitDescent
import P.S3.GapPigeon

/-!
# S3/OrbitTransport — B3.12: `σ(V_k) ⊆ V_{k−e}` (w2-a6.tex, Proposition `lem:w2-posfields`, "Descent")

`σ = σn Q 1 : T ↦ ζT` on `ℂ(T, x)` and `V_k = GammaSpan k`. Here:
* `sigma_pOfX`: `σ((Gᵀ)⁻¹ x) = π(T)⁻¹ Ñ(T) (Gᵀ)⁻¹ x` (companion identity: `G(ζT)ᵀ Ñ(T) = π(T) G(T)ᵀ`);
* `sigma_fieldX`: for a section `c` of twist `k ≥ 9d_F + 8`, `fieldX (cT c) = φ(ρ) π^{3d_F+1} · σ(fieldX c)`;
* `sigma_mem`: `σ` maps `V_k` into `V_{k − (9 d_F + 8)}` (`σ` is semilinear);
* `stable_of_gap`: at a gap `V_{k−g} = V_k` with `g ≥ 9 d_F + 8`, `V_k` is `σ`-stable.
-/

open Finset Circle MvPolynomial LaurentPolynomial Matrix
open Circle.Trio (KT varT varX)

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)
  (hne : ∀ a, (T.digitsOfArc Q closed a).Nonempty)

/-- `σ` fixes constants -/
theorem σ_comp_algebraMap :
    (σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q 1).comp (algebraMap ℂ (KT m₁ m₂ m₃)) = algebraMap ℂ (KT m₁ m₂ m₃) := by
  ext z; exact σn_const Q 1 z

theorem σ_aeval (v : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃) (r : Rp) :
    σn Q 1 (aeval v r) = aeval (fun b => σn Q 1 (v b)) r := by
  rw [aeval_def, aeval_def, eval₂_comp_left, σ_comp_algebraMap]; rfl

theorem σ_Gt (τ : KT m₁ m₂ m₃) (b a : Idx m₁ m₂ m₃) :
    σn Q 1 (Gt T Q closed (algebraMap ℂ (KT m₁ m₂ m₃)) τ b a) =
      Gt T Q closed (algebraMap ℂ (KT m₁ m₂ m₃)) (σn Q 1 τ) b a := by
  unfold Gt
  split_ifs
  · rw [map_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [map_mul, map_zpow₀, σn_const]
  · exact map_zero _

/-- `Ñ(T)` and `π(T)` over `ℂ(T, x)` -/
def NK (b b' : Idx m₁ m₂ m₃) : KT m₁ m₂ m₃ := (Nmat T Q closed hne b b').eval₂ (algebraMap ℂ _) varT
def πK : KT m₁ m₂ m₃ := (piP T Q closed hne).eval₂ (algebraMap ℂ _) varT

theorem piP_eval_zero_ne : (piP T Q closed hne).eval 0 ≠ 0 := by
  rw [piP, Polynomial.eval_prod]
  refine prod_ne_zero_iff.2 fun l _ => ?_
  have hB : (Bp T Q closed hne l).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Bp, Polynomial.eval_prod]
    refine prod_ne_zero_iff.2 fun a _ => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
    exact zpow_ne_zero _ zeta_ne_zero'
  simpa [piL, Pk] using hB

theorem πK_ne_zero : πK T Q closed hne ≠ 0 := by
  intro h
  have h1 : Polynomial.aeval (R := ℂ) (varT : KT m₁ m₂ m₃) (piP T Q closed hne) = 0 := h
  have h2 := IK.aeval_varT_injective (h1.trans (map_zero _).symm)
  exact piP_eval_zero_ne T Q closed hne (by rw [h2, Polynomial.eval_zero])

/-- **`σ((Gᵀ)⁻¹ x) = π⁻¹ Ñ (Gᵀ)⁻¹ x`** -/
theorem sigma_pOfX (b : Idx m₁ m₂ m₃) :
    σn Q 1 (T.pOfX Q closed b) =
      (πK T Q closed hne)⁻¹ * ∑ b', NK T Q closed hne b b' * T.pOfX Q closed b' := by
  set G := (T.Gmat Q closed).transpose
  have hG : IsUnit G.det := by
    rw [det_transpose]; exact isUnit_iff_ne_zero.2 (IK.Gmat_det_ne_zero T Q closed hne)
  have hGp : G *ᵥ T.pOfX Q closed = varX := by
    rw [Trio.pOfX, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
  set A := G.map (σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q 1)
  have hA : ∀ a b, A a b = Gt T Q closed (algebraMap ℂ (KT m₁ m₂ m₃)) (algebraMap ℂ _ (zeta Q) * varT) b a := by
    intro a b
    simp only [A, G, map_apply, transpose_apply]
    rw [Gmat_eq_Gt, σ_Gt, σn_varT, pow_one]
  have hcomp : A * Matrix.of (NK T Q closed hne) = πK T Q closed hne • G := by
    ext a b'
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [hA, Matrix.of_apply, NK]
    rw [companion T Q closed hne (algebraMap ℂ (KT m₁ m₂ m₃)) IK.varT_ne_zero a b', πK]
    simp only [G, transpose_apply, Gmat_eq_Gt]
  have hAdet : IsUnit A.det := by
    have := congrArg det hcomp
    rw [det_mul, det_smul] at this
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    rw [h0, zero_mul] at this
    exact (mul_ne_zero (pow_ne_zero _ (πK_ne_zero T Q closed hne)) (isUnit_iff_ne_zero.1 hG)) this.symm
  have hσ : A *ᵥ (fun b => σn Q 1 (T.pOfX Q closed b)) = varX := by
    funext a
    have := RingHom.map_mulVec (σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q 1) G (T.pOfX Q closed) a
    rw [hGp] at this
    exact this.symm.trans (σn_varX Q 1 a)
  set q : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃ := fun b => (πK T Q closed hne)⁻¹ * ∑ b', NK T Q closed hne b b' * T.pOfX Q closed b'
  have hq : A *ᵥ q = varX := by
    have : q = (πK T Q closed hne)⁻¹ • (Matrix.of (NK T Q closed hne) *ᵥ T.pOfX Q closed) := by
      funext b; simp [q, mulVec, dotProduct]
    rw [this, mulVec_smul, mulVec_mulVec, hcomp, smul_mulVec, hGp, smul_smul,
      inv_mul_cancel₀ (πK_ne_zero T Q closed hne), one_smul]
  have := congrArg (fun v => A⁻¹ *ᵥ v) (hσ.trans hq.symm)
  simp only [mulVec_mulVec, nonsing_inv_mul _ hAdet, one_mulVec] at this
  exact congrFun this b

/-- scaling a polynomial all of whose monomials have total degree `D` -/
theorem eval₂_mul_homog {S : Type*} [CommRing S] (f : ℂ →+* S) (c : S) (g : Idx m₁ m₂ m₃ → S) (r : Rp) (D : ℕ)
    (hr : ∀ m ∈ r.support, ∑ i, m i = D) :
    r.eval₂ f (fun i => c * g i) = c ^ D * r.eval₂ f g := by
  classical
  simp only [eval₂_eq, mul_sum, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  refine sum_congr rfl fun m hm => ?_
  have : ∑ i ∈ m.support, m i = D := by
    rw [← hr m hm]
    exact sum_subset (subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.1 hi)
  rw [this]; ring

theorem degree_of_multiHomog {r : Rp} {dF : ℕ} {a : Idx m₁ m₂ m₃} (hr : MultiHomog r (degA dF a)) :
    ∀ m ∈ r.support, ∑ i, m i = 3 * dF + 1 := by
  intro m hm
  have h := sum_degA dF a
  rw [← Finset.sum_fiberwise univ listOf (fun i => m i)]
  have : ∀ l, ∑ i ∈ univ.filter (fun i => listOf i = l), m i = degA dF a l := fun l => hr m hm l
  simp only [this]
  exact_mod_cast h

theorem phi_rho (L : ℕ) :
    IK.phi T Q closed (rho T Q closed hne L) =
      (varT - 1) * (varT - algebraMap ℂ (KT m₁ m₂ m₃) (zeta Q ^ Rcut T Q L)) * πK T Q closed hne := by
  have hι : (IK.phi T Q closed).comp ιL = algebraMap ℂ (KT m₁ m₂ m₃) := by
    ext z; simp only [RingHom.comp_apply, ιL, IK.phi_C, aeval_C]
  have hT : IK.phi T Q closed (𝐓 1) = varT := by rw [IK.phi_T, zpow_one]
  rw [rho, map_mul, map_mul, map_sub, map_sub, hT, map_one, IK.phi_C, aeval_C, piL', Polynomial.hom_eval₂, hι, hT]
  rfl

theorem phi_rho_ne (L : ℕ) : IK.phi T Q closed (rho T Q closed hne L) ≠ 0 := by
  rw [phi_rho]
  refine mul_ne_zero (mul_ne_zero ?_ (IK.varT_sub_ne_zero _)) (πK_ne_zero T Q closed hne)
  simpa using IK.varT_sub_ne_zero (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 1

/-- **`fieldX (cT c) = φ(ρ) π^{3d_F+1} σ(fieldX c)`** -/
theorem sigma_fieldX (Rsp : SeparatedResponse m₁ m₂ m₃) {L dF k : ℕ} (hk : 9 * dF + 8 ≤ k)
    {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q closed L dF k) (a : Idx m₁ m₂ m₃) :
    T.fieldX Q closed (cT T Q closed hne L c) a =
      IK.phi T Q closed (rho T Q closed hne L) * πK T Q closed hne ^ (3 * dF + 1) *
        σn Q 1 (T.fieldX Q closed c a) := by
  obtain ⟨h1, h2, -, -⟩ := hc
  have hh : ∀ a u, MultiHomog (c a u) (degA dF a) := h2
  rw [← IK.phi_YL, YL_cT T Q closed hne L hk h1 hh, map_mul, mul_assoc]
  congr 1
  have hπ := πK_ne_zero T Q closed hne
  rw [Wa, Trio.fieldX, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  set P : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃ := fun b => ∑ b', T.pOfX Q closed b' * NK T Q closed hne b b'
  have hL : IK.phi T Q closed (subst T Q closed hne (c a u) * 𝐂 (MvPolynomial.C (zeta Q ^ u)) * 𝐓 u) =
      aeval P (c a u) * algebraMap ℂ (KT m₁ m₂ m₃) (zeta Q ^ u) * varT ^ u := by
    rw [map_mul, map_mul, phi_subst, IK.phi_C, aeval_C, IK.phi_T]; rfl
  have hp : (fun b => σn Q 1 (T.pOfX Q closed b)) = fun b => (πK T Q closed hne)⁻¹ * P b := by
    funext b; rw [sigma_pOfX T Q closed hne b]; simp only [P, mul_comm (NK _ _ _ _ _ _)]
  have hR : σn Q 1 (aeval (T.pOfX Q closed) (c a u) * varT ^ u) =
      (πK T Q closed hne)⁻¹ ^ (3 * dF + 1) * aeval P (c a u) *
        (algebraMap ℂ (KT m₁ m₂ m₃) (zeta Q)) ^ u * varT ^ u := by
    rw [map_mul, map_zpow₀, σn_varT, pow_one, mul_zpow, σ_aeval, hp, aeval_def, aeval_def,
      eval₂_mul_homog _ _ _ _ _ (degree_of_multiHomog (hh a u))]
    ring
  rw [hL, hR, map_zpow₀]
  have : (πK T Q closed hne) ^ (3 * dF + 1) * ((πK T Q closed hne)⁻¹ ^ (3 * dF + 1)) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hπ, one_pow]
  linear_combination (-(aeval P (c a u) * (algebraMap ℂ (KT m₁ m₂ m₃) (zeta Q)) ^ u * varT ^ u)) * this

include hne in
/-- **`σ(V_k) ⊆ V_{k − (9 d_F + 8)}`** -/
theorem sigma_mem (Rsp : SeparatedResponse m₁ m₂ m₃) {L dF k : ℕ} (hk : 9 * dF + 8 ≤ k)
    (hin : ∀ n ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l, lsum l (T.xAt Q closed n) = 0)
    (w : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃) (hw : w ∈ T.GammaSpan Rsp Q closed L dF k) :
    (fun a => σn Q 1 (w a)) ∈ T.GammaSpan Rsp Q closed L dF (k - (9 * dF + 8)) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    have hfx := sigma_fieldX T Q closed hne Rsp hk hc
    have hne' : IK.phi T Q closed (rho T Q closed hne L) * πK T Q closed hne ^ (3 * dF + 1) ≠ 0 :=
      mul_ne_zero (phi_rho_ne T Q closed hne L) (pow_ne_zero _ (πK_ne_zero T Q closed hne))
    have : (fun a => σn Q 1 (T.fieldX Q closed c a)) =
        (IK.phi T Q closed (rho T Q closed hne L) * πK T Q closed hne ^ (3 * dF + 1))⁻¹ •
          T.fieldX Q closed (cT T Q closed hne L c) := by
      funext a; rw [Pi.smul_apply, hfx a, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne', one_mul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, cT_mem T Q closed hne Rsp hk hin hc, rfl⟩)
  | zero =>
    convert Submodule.zero_mem (T.GammaSpan Rsp Q closed L dF (k - (9 * dF + 8))) using 1
    funext a; simp
  | add x y _ _ hx hy =>
    have : (fun a => σn Q 1 ((x + y) a)) = (fun a => σn Q 1 (x a)) + (fun a => σn Q 1 (y a)) := by
      funext a; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : (fun a => σn Q 1 ((r • x) a)) = σn Q 1 r • (fun a => σn Q 1 (x a)) := by
      funext a; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

include hne in
/-- **stability at a gap**: if `V_{k−g} = V_k` with `9 d_F + 8 ≤ g ≤ k`, then `V_k` is `σ`-stable -/
theorem stable_of_gap (Rsp : SeparatedResponse m₁ m₂ m₃) {L dF k g : ℕ} (hg : 9 * dF + 8 ≤ g) (hgk : g ≤ k)
    (hin : ∀ n ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l, lsum l (T.xAt Q closed n) = 0)
    (hgap : T.GammaSpan Rsp Q closed L dF (k - g) = T.GammaSpan Rsp Q closed L dF k) :
    ∀ w ∈ T.GammaSpan Rsp Q closed L dF k, (fun a => σn Q 1 (w a)) ∈ T.GammaSpan Rsp Q closed L dF k := by
  intro w hw
  have h1 := sigma_mem T Q closed hne Rsp (hg.trans hgk) hin w hw
  rw [← hgap]
  exact S3.gammaSpan_anti T Rsp Q closed L dF _ _ (by omega) h1

end S3.Orb
