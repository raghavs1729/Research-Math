import P.QC.QC2Orbit
import P.QC.ShortTest
import P.QC.DegKernel
import P.Fuchs.RestrictRank

/-!
# QC/QC2Resp — `lem:w3-response` from the bundle step, Q22 and `lem:w3-cp`

Source: `w3-orbit.tex` Lemma `lem:w3-response` (l.265–287). Its proof:
1. (bundle step) if every vector of `𝒰_𝒪` has sums divisible by `s`, then `G^{-t}` maps `𝒰_Q` into the trivial bundle,
   and `deg 𝒰_Q ≥ 0` (`lem:w3-degU`) makes `𝒰` (after `z = T^Q`, `x = G(T)ᵗP`) spanned by vectors `G(T)ᵗC(P)`;
2. at `η ∈ Ω`, `z = 1` and `τ_1 = J`: the kernel equation says that the sums of `G(η)ᵗC` are proportional to those of
   `x = G(η)ᵗP`: this is `eq:w3-short` with `c = C` of degree `0`;
3. Q22 (`prop:w3-short`) gives `C = gP`, so `𝒰 = ℂ(z,x)·x`; with `𝒰 ≠ 0` (`lem:w3-cp`) this contradicts `λ(x) = 1`
   or `p_H ≥ 2`;
4. so some vector of `𝒰_𝒪` has sums `gr`, `g ≠ 0`, and `lem:w3-polar`(b) gives the polar pair on `𝒰`.

Here: step 1 is the named input `QuarterBundleStep`; steps 2–4 are proved, with Q22 from `QuarterGroupInput`
(`QC.quarter_shortTest_of`), `lem:w3-cp` (`QuarterCP`), `p_H ≥ 2` (`QuarterDimH`) and `lem:w3-polar`(b)
(`QuarterPolarB`) as named inputs.

This file, part 1: the substitution `ψ : ℂ(z,x) → ℂ(P)(T)` (`psiK`, the fraction-field extension of the injective
`psiH`), the kernel equation of substituted vectors, its evaluation at `T = ζ^s` (`z = 1`), and the relations of
`eq:w3-short` for constant `C` (`short_rel`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "FTT" => FT m₁ m₂ m₃
local notation "Fq" => Fp m₁ m₂ m₃

/-! ## the substitution on `ℂ(z,x)` -/

section Subst

variable (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)

/-- `ψ(f) = f(T^Q, G(T)ᵗP)` on `ℂ(z,x)` -/
def psiK : Kz →+* FTT := IsFractionRing.lift (QC.psiH_injective QM Q hG)

theorem psiK_alg (f : SZ) : psiK QM Q hG (algebraMap SZ Kz f) = algebraMap Lp FTT (QC.sigmaH QM.T Q f) :=
  IsFractionRing.lift_algebraMap _ _

theorem psiK_injective : Function.Injective (psiK QM Q hG) := (psiK QM Q hG).injective

/-- `G(T)ᵗ C` -/
def gvec (C : Idx m₁ m₂ m₃ → Fq) : Idx m₁ m₂ m₃ → Lp :=
  fun a => ∑ a', LaurentPolynomial.C (C a') * gLaurent QM.T Q a' a

/-- the column `P` -/
def pvec : Idx m₁ m₂ m₃ → Fq := fun a => algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) Fq (X a)

theorem sigmaH_some (a : Idx m₁ m₂ m₃) : QC.sigmaH QM.T Q (X (some a)) = gvec QM Q pvec a := by
  simp [QC.sigmaH, gvec, pvec]

theorem sigmaH_none : QC.sigmaH QM.T Q (X none) = LaurentPolynomial.T (Q : ℤ) := by
  simp [QC.sigmaH]

theorem psiK_genPt (o : ZX m₁ m₂ m₃) :
    psiK QM Q hG (genPt o) = algebraMap Lp FTT (QC.sigmaH QM.T Q (X o)) := psiK_alg QM Q hG (X o)

theorem zpow_T (n : ℤ) : (algebraMap Lp FTT (LaurentPolynomial.T (Q : ℤ))) ^ n =
    algebraMap Lp FTT (LaurentPolynomial.T ((Q : ℤ) * n)) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← map_pow, LaurentPolynomial.T_pow, mul_comm]
  | negSucc k =>
    rw [zpow_negSucc, ← map_pow, LaurentPolynomial.T_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, ← LaurentPolynomial.T_add, Int.negSucc_eq]
    have : ((k + 1 : ℕ) : ℤ) * (Q : ℤ) + (Q : ℤ) * (-((k : ℤ) + 1)) = 0 := by push_cast; ring
    rw [this, LaurentPolynomial.T_zero, map_one]

/-- the substituted contraction, over `ℂ(P)[T, T⁻¹]` -/
def Wl (v w : Idx m₁ m₂ m₃) : Lp :=
  ∑ u, gvec QM Q pvec u *
    altExtendR (fun i j k => LaurentPolynomial.T ((Q : ℤ) * (-(QM.T.K i j k)))) u v w

theorem psiK_omega (v w : Idx m₁ m₂ m₃) :
    psiK QM Q hG (omegaGen QM.T v w) = algebraMap Lp FTT (Wl QM Q v w) := by
  have e : omegaGen QM.T v w = ∑ u, genPt (some u) * QM.T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u v w := rfl
  rw [e, map_sum, Wl, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, psiK_genPt, sigmaH_some]
  congr 1
  rw [Trio.tauZ, ← altExtendR_eq]
  have h1 := map_altExtendR (psiK QM Q hG).toAddMonoidHom
    (fun i j k => (genPt (none : ZX m₁ m₂ m₃) : Kz) ^ (-(QM.T.K i j k))) u v w
  have h2 := map_altExtendR (algebraMap Lp FTT).toAddMonoidHom
    (fun i j k => LaurentPolynomial.T ((Q : ℤ) * (-(QM.T.K i j k)))) u v w
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at h1 h2
  rw [h1, h2]
  congr 1
  funext i j k
  rw [map_zpow₀, psiK_genPt, sigmaH_none, zpow_T]

/-- substituted vectors of a subspace -/
def vmap (ψ : Kz →+* FTT) (U : Idx m₁ m₂ m₃ → Kz) : Idx m₁ m₂ m₃ → FTT := fun a => ψ (U a)

/-- the substituted span `𝒰_T` -/
def substSpan (ψ : Kz →+* FTT) (𝒰 : Submodule Kz (Idx m₁ m₂ m₃ → Kz)) : Submodule FTT (Idx m₁ m₂ m₃ → FTT) :=
  Submodule.span FTT (vmap ψ '' 𝒰)

/-- the span of the vectors `G(T)ᵗC` (constant `C`) lying in `𝒰_T` -/
def constSpan (𝒰 : Submodule Kz (Idx m₁ m₂ m₃ → Kz)) : Submodule FTT (Idx m₁ m₂ m₃ → FTT) :=
  Submodule.span FTT {y | y ∈ substSpan (psiK QM Q hG) 𝒰 ∧
    ∃ C : Idx m₁ m₂ m₃ → Fq, y = fun a => algebraMap Lp FTT (gvec QM Q C a)}

/-- **the kernel equation of substituted vectors** -/
theorem ker_substSpan {y : Idx m₁ m₂ m₃ → FTT} (hy : y ∈ substSpan (psiK QM Q hG) (Hgen QM.T))
    (v : Idx m₁ m₂ m₃) : ∑ w, algebraMap Lp FTT (Wl QM Q v w) * y w = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h, hh, rfl⟩ := hy
    have hk : (omegaGen QM.T).mulVecLin h = 0 := hh
    rw [Matrix.mulVecLin_apply] at hk
    have e := congrArg (fun f => psiK QM Q hG (f v)) hk
    have e2 : psiK QM Q hG ((omegaGen QM.T).mulVec h v) =
        ∑ w, psiK QM Q hG (omegaGen QM.T v w) * psiK QM Q hG (h w) := by
      rw [Matrix.mulVec, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun w _ => map_mul _ _ _
    simp only [Pi.zero_apply, map_zero] at e
    rw [e2] at e
    simpa only [vmap, psiK_omega] using e
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    have e : ∑ w, algebraMap Lp FTT (Wl QM Q v w) * (c * x w) =
        c * ∑ w, algebraMap Lp FTT (Wl QM Q v w) * x w := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [e, hx, mul_zero]

end Subst

/-! ## evaluation at `T = ζ^s` -/

section Eval

variable (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

theorem zeta_s_ne (s : ℕ) : algebraMap ℂ Fq (zeta Q ^ (s : ℤ)) ≠ 0 :=
  (map_ne_zero _).2 (zpow_ne_zero _ ((QC.isPrimitiveRoot_zeta Q).ne_zero (NeZero.ne Q)))

/-- evaluation at `T = ζ^s` -/
def evS (s : ℕ) : Lp →+* Fq :=
  LaurentPolynomial.eval₂ (RingHom.id _) (Units.mk0 _ (zeta_s_ne Q s))

theorem evS_T (s : ℕ) (n : ℤ) : evS Q s (LaurentPolynomial.T n : Lp) =
    algebraMap ℂ Fq ((zeta Q ^ (s : ℤ)) ^ n) := by
  rw [evS, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← map_zpow₀]

theorem evS_TQ (s : ℕ) (n : ℤ) : evS Q s (LaurentPolynomial.T ((Q : ℤ) * n) : Lp) = 1 := by
  rw [evS_T, ← zpow_mul, mul_comm (s : ℤ), mul_assoc, zpow_mul, zpow_natCast,
    (QC.isPrimitiveRoot_zeta Q).pow_eq_one, one_zpow, map_one]

theorem evS_C (s : ℕ) (c : Fq) : evS Q s (LaurentPolynomial.C c : Lp) = c := by
  rw [evS, LaurentPolynomial.eval₂_C, RingHom.id_apply]

theorem evS_gLaurent (s : ℕ) (a' a : Idx m₁ m₂ m₃) :
    evS Q s (gLaurent QM.T Q a' a) = algebraMap ℂ Fq (QM.T.gAt Q (fun _ => true) s a' a) := by
  rw [gLaurent, Trio.gAt]
  split_ifs with h
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, evS_C, evS_T, ← map_mul]
    congr 1
    ring
  · simp

theorem evS_gvec (s : ℕ) (C : Idx m₁ m₂ m₃ → Fq) (a : Idx m₁ m₂ m₃) :
    evS Q s (gvec QM Q C a) = ∑ a', C a' * algebraMap ℂ Fq (QM.T.gAt Q (fun _ => true) s a' a) := by
  simp only [gvec, map_sum, map_mul, evS_C, evS_gLaurent]

theorem evS_Wl (s : ℕ) (v w : Idx m₁ m₂ m₃) :
    evS Q s (Wl QM Q v w) = ∑ u, evS Q s (gvec QM Q pvec u) * (Jform (F := Fq)) u v w := by
  simp only [Wl, map_sum, map_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  have h := map_altExtendR (evS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s).toAddMonoidHom
    (fun i j k => LaurentPolynomial.T ((Q : ℤ) * (-(QM.T.K i j k)))) u v w
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, evS_TQ] at h
  rw [h, Jform, ← altExtendR_eq]

/-- list sums of `G(ζ^s)ᵗC`: `h_l(ζ^s)ᵗ C_l` -/
theorem listSum_evS_gvec (s : ℕ) (C : Idx m₁ m₂ m₃ → Fq) (l : Fin 3) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), evS Q s (gvec QM Q C a) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        algebraMap ℂ Fq (hVec QM.T Q s a) * C a := by
  classical
  simp only [evS_gvec]
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a' : Idx m₁ m₂ m₃ => listOf a' = l)]
  have h0 : ∑ a' ∈ Finset.univ.filter (fun a' : Idx m₁ m₂ m₃ => ¬ listOf a' = l),
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        C a' * algebraMap ℂ Fq (QM.T.gAt Q (fun _ => true) s a' a) = 0 := by
    refine Finset.sum_eq_zero fun a' ha' => Finset.sum_eq_zero fun a ha => ?_
    rw [Trio.gAt, if_neg, map_zero, mul_zero]
    rw [(Finset.mem_filter.1 ha).2]; exact (Finset.mem_filter.1 ha').2
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun a' ha' => ?_
  rw [hVec, map_sum, Finset.sum_mul, (Finset.mem_filter.1 ha').2]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end Eval

/-! ## the kernel of `ι_x J` -/

theorem jform_kernel {F : Type*} [Field F] (x y : Idx m₁ m₂ m₃ → F)
    (hk : ∀ v, ∑ w, (∑ u, x u * (Jform (F := F)) u v w) * y w = 0)
    (hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l) (i j : Fin 3) :
    listSum i x * listSum j y = listSum j x * listSum i y := by
  classical
  have key : ∀ v, ∑ w, (∑ u, x u * (Jform (F := F)) u v w) * y w =
      ∑ l, ∑ l', listSum l x * listSum l' y * Fuchs.lcF l (listOf v) l' := by
    intro v
    have hA : ∑ w, (∑ u, x u * (Jform (F := F)) u v w) * y w =
        ∑ u, ∑ w, x u * y w * Fuchs.lcF (listOf u) (listOf v) (listOf w) := by
      simp only [Fuchs.Jform_eq_lcF, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
    rw [hA, ← Finset.sum_fiberwise Finset.univ listOf]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hB : ∀ u ∈ Finset.univ.filter (fun u : Idx m₁ m₂ m₃ => listOf u = l),
        ∑ w, x u * y w * Fuchs.lcF (listOf u) (listOf v) (listOf w) =
          ∑ l', x u * (∑ w ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l'), y w) *
            Fuchs.lcF l (listOf v) l' := by
      intro u hu
      rw [← Finset.sum_fiberwise Finset.univ listOf]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hw).2]
    rw [Finset.sum_congr rfl hB, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rcases eq_or_ne i j with rfl | hij
  · ring
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> simp at hij <;> first
      | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  obtain ⟨v, hv⟩ := hne k
  have h := hk v
  rw [key v, hv] at h
  clear key hk hne hv
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try simp at hij hki hkj) <;>
    (simp [Fin.sum_univ_three, Fuchs.lcF] at h ⊢; first | linear_combination h | linear_combination -h)

/-! ## named inputs of the response -/

/-- **named input (`lem:w3-response`, first paragraph of the proof, l.270–277)**: if every regular section of `𝒰`
has list sums reducing to `0`, then for all large admissible `Q` the substituted `𝒰_T` is spanned by vectors
`G(T)ᵗC` with `C` constant (`G^{-t}` embeds `𝒰_Q` in the trivial bundle and `deg 𝒰_Q ≥ 0`, `lem:w3-degU`) -/
def QuarterBundleStep : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → IsPolarOn ED (Hgen QM.T) i₀ →
    (∀ Y', RegSecE (quarterU ED (galOrbit ED i₀)) Y' → ∀ l, RegRed (usumE Y' l) 0) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q → ∀ hG : (∀ l, QC.ListGrid QM Q l),
      substSpan (psiK QM Q hG) (quarterU ED (galOrbit ED i₀)) ≤ constSpan QM Q hG (quarterU ED (galOrbit ED i₀))

/-- **named input (`lem:w3-cp`, l.224–263)**: `𝒰 ≠ 0` -/
def QuarterCP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → IsPolarOn ED (Hgen QM.T) i₀ →
      quarterU ED (galOrbit ED i₀) ≠ ⊥

/-- **named input (`w3-orbit.tex` l.8)**: `p_H = dim D − 2r ≥ 2` -/
def QuarterDimH : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), 2 ≤ Module.finrank (Kzx m₁ m₂ m₃) (Hgen QM.T)

/-- **named input (`lem:w3-polar` (b), l.124–125, = `lem:w2-polar`(b))**: every regular section of `ℋ_𝒪` whose
sums reduce to `r g`, `g ≠ 0`, has exactly two polar eigenvalues `g/s + O(1)` and the others integral (the spectral argument's
encoding: the coefficient conditions of `PolarII`) -/
def QuarterPolarB : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃),
    RegSecE (Hgen QM.T) Y' → ∀ g : Kvt m₁ m₂ m₃, g ≠ 0 →
    (∀ l, RegRed (usumE Y' l) (rRespE QM.T SD.Rsp l * g)) →
    ∃ J : Finset (Idx m₁ m₂ m₃),
      J.card = (contract (QM.T.tauZ zsE) xsE).rank ∧ (omJ QM.T J).det ≠ 0 ∧ 2 ≤ J.card ∧
      (∀ i ≤ J.card, RegRed (svE ^ (J.card - i) * (chiE QM.T Y' J).coeff i / (omJ QM.T J).det)
        ((Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
          Polynomial (Kvt m₁ m₂ m₃)).coeff i)) ∧
      (∀ i ≤ J.card, ∃ g' : Kvt m₁ m₂ m₃, RegRed (svE ^ 2 * (chiE QM.T Y' J).coeff i / (omJ QM.T J).det) g')

/-- **named input (`lem:w3-polar` (a) and the proof of (c), l.122–123, 142–145)**: a regular section of `ℋ_𝒪`
whose sums reduce to `r g` with `g ≠ 0` -/
def QuarterPolarExists : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T),
    ∃ Y', RegSecE (Hgen QM.T) Y' ∧ ∃ g : Kvt m₁ m₂ m₃, g ≠ 0 ∧ ∀ l, RegRed (usumE Y' l) (rRespE QM.T SD.Rsp l * g)

/-! ## the polar pair from (b) -/

theorem regSecE_mono {𝒰 𝒱 : Submodule Kz (Idx m₁ m₂ m₃ → Kz)} (h : 𝒰 ≤ 𝒱) {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃}
    (hY : RegSecE 𝒰 Y') : RegSecE 𝒱 Y' := by
  refine ⟨Submodule.span_mono ?_ hY.1, hY.2⟩
  rintro _ ⟨Y, hY, rfl⟩
  exact ⟨Y, h hY, rfl⟩

theorem polarII_of_B (hb : QuarterPolarB) (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T)
    (𝒰 : Submodule Kz (Idx m₁ m₂ m₃ → Kz)) (hU : 𝒰 ≤ Hgen QM.T) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (hY : RegSecE 𝒰 Y') (g : Kvt m₁ m₂ m₃) (hg : g ≠ 0) (hs : ∀ l, RegRed (usumE Y' l) (rRespE QM.T SD.Rsp l * g)) :
    PolarII QM.T SD.Rsp 𝒰 := by
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := hb QM SD Y' (regSecE_mono hU hY) g hg hs
  exact ⟨Y', hY, g, hg, hs, J, h1, h2, h3, h4, h5⟩

/-- **`QuarterPolar` from (a) and (b)** -/
theorem quarterPolar_of (hE : QuarterPolarExists) (hb : QuarterPolarB) : QuarterPolar := by
  intro m₁ m₂ m₃ QM SD
  obtain ⟨Y', hY, g, hg, hs⟩ := hE QM SD
  exact polarII_of_B hb QM SD (Hgen QM.T) le_rfl Y' hY g hg hs

theorem exists_arc_QM (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) : ∃ a : Idx m₁ m₂ m₃, listOf a = l := by
  obtain ⟨h1, h2, h3⟩ := QM.counts
  fin_cases l
  · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩

/-- **B3.14 (i) at the quarter** (`polar_i`, with the arcs of a quarter model) -/
theorem polar_i_QM (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T)
    (𝒰 : Submodule Kz (Idx m₁ m₂ m₃ → Kz)) (hU : 𝒰 ≤ Hgen QM.T) :
    ∀ Y', RegSecE 𝒰 Y' → ∃ g : Kvt m₁ m₂ m₃, ∀ l, RegRed (usumE Y' l) (rRespE QM.T SD.Rsp l * g) := by
  intro Y' ⟨hspan, hreg⟩
  choose yb hyb using hreg
  obtain ⟨g, hg⟩ := S3.PI.kernel_sums QM.T SD.Rsp SD.hR (exists_arc_QM QM) yb
    (S3.PI.Mbar_reduction QM.T 𝒰 hU Y' hspan yb hyb)
  refine ⟨g, fun l => ?_⟩
  rw [← hg l]
  exact S3.PI.regRed_sum _ _ _ fun a _ => hyb a

/-! ## `𝒰 ⊆ ℂ(z,x)·x` from constant spanning vectors and Q22 -/

theorem vmap_genX (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) :
    vmap (psiK QM Q hG) QC.genX = fun a => algebraMap Lp FTT (gvec QM Q pvec a) := by
  funext a
  rw [vmap, QC.genX, psiK_genPt, sigmaH_some]

/-- **the constant spanning vectors are multiples of `x`** (steps 2, 3 of the proof: kernel at `z = 1`, Q22) -/
theorem constSpan_le (QM : QuarterModel m₁ m₂ m₃) (hGI : QC.QuarterGroupInput QM) :
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q → ∀ hG : (∀ l, QC.ListGrid QM Q l),
      ∀ 𝒰 : Submodule Kz (Idx m₁ m₂ m₃ → Kz), 𝒰 ≤ Hgen QM.T →
        constSpan QM Q hG 𝒰 ≤ Submodule.span FTT {vmap (psiK QM Q hG) QC.genX} := by
  classical
  obtain ⟨η, q₀, Q₀, hη, hq₀, hshort⟩ := QC.quarter_shortTest_of QM hGI
  refine ⟨q₀, Q₀, hq₀, fun Q _ hadm hQ0 hG 𝒰 hU => ?_⟩
  rw [constSpan, Submodule.span_le]
  rintro y ⟨hy, C, rfl⟩
  -- the kernel equation over `ℂ(P)[T, T⁻¹]`
  have hyH : (fun a => algebraMap Lp FTT (gvec QM Q C a)) ∈ substSpan (psiK QM Q hG) (Hgen QM.T) :=
    Submodule.span_mono (Set.image_mono hU) hy
  have hker : ∀ v, ∑ w, Wl QM Q v w * gvec QM Q C w = 0 := by
    intro v
    apply IsFractionRing.injective Lp FTT
    rw [map_zero, map_sum]
    simpa only [map_mul] using ker_substSpan QM Q hG hyH v
  -- evaluation at `T = ζ^s`: the relations of `eq:w3-short`
  have hrel : ∀ s : ℕ, ∀ i j : Fin 3,
      listSum j (fun a => evS Q s (gvec QM Q pvec a)) * listSum i (fun a => evS Q s (gvec QM Q C a)) =
      listSum i (fun a => evS Q s (gvec QM Q pvec a)) * listSum j (fun a => evS Q s (gvec QM Q C a)) := by
    intro s i j
    refine jform_kernel _ _ (fun v => ?_) (exists_arc_QM QM) j i
    have := congrArg (evS Q s) (hker v)
    simpa only [map_sum, map_mul, evS_Wl, map_zero] using this
  -- Q22 with `c = C` of degree `0`
  obtain ⟨g, hg⟩ := hshort Q hadm hQ0 (fun a => Polynomial.C (C a))
    (fun a => by rw [Polynomial.natDegree_C]; positivity) (fun s _ i j _ => by
      have h := hrel s i j
      simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, listSum_evS_gvec] at h
      simp only [Polynomial.eval_C]
      have e : ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          algebraMap ℂ Fq (hVec QM.T Q s a) * algebraMap _ Fq (MvPolynomial.X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ) =
          ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
            algebraMap ℂ Fq (hVec QM.T Q s a) * pvec a := fun l => rfl
      rw [e i, e j]
      linear_combination h)
  have hC : ∀ a, C a = g.coeff 0 * pvec a := by
    intro a
    have := congrArg (fun p : Polynomial Fq => p.coeff 0) (hg a)
    simpa only [Polynomial.coeff_C_zero, Polynomial.coeff_mul_C, pvec] using this
  -- so `G(T)ᵗC = γ · x(T)`
  refine Submodule.mem_span_singleton.2 ⟨algebraMap Lp FTT (LaurentPolynomial.C (g.coeff 0)), ?_⟩
  rw [vmap_genX]
  funext a
  rw [Pi.smul_apply, smul_eq_mul, ← map_mul]
  congr 1
  simp only [gvec, Finset.mul_sum, hC, map_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- vectors parallel to `x` after an injective substitution are parallel to `x` -/
theorem mem_span_genX_of {ψ : Kz →+* FTT} {U : Idx m₁ m₂ m₃ → Kz}
    (hU : vmap ψ U ∈ Submodule.span FTT {vmap ψ QC.genX}) (a₀ : Idx m₁ m₂ m₃) :
    U ∈ Submodule.span Kz {QC.genX} := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hU
  have hx0 : QC.genX a₀ ≠ (0 : Kz) := by
    rw [QC.genX, genPt]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)
  refine Submodule.mem_span_singleton.2 ⟨U a₀ / QC.genX a₀, ?_⟩
  funext b
  have hb := congrFun hc b
  have ha := congrFun hc a₀
  simp only [Pi.smul_apply, smul_eq_mul, vmap] at hb ha
  have e : ψ (U b * QC.genX a₀) = ψ (U a₀ * QC.genX b) := by
    rw [map_mul, map_mul, ← hb, ← ha]; ring
  have e' := ψ.injective e
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination -e'

/-! ## the response -/

/-- **`QuarterResponse` from the bundle step, Q22, `lem:w3-cp`, `p_H ≥ 2` and `lem:w3-polar`(b)** -/
theorem quarterResponse_of (hBS : QuarterBundleStep)
    (hGI : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QC.QuarterGroupInput QM)
    (hcp : QuarterCP) (hdim : QuarterDimH) (hb : QuarterPolarB) : QuarterResponse := by
  classical
  intro m₁ m₂ m₃ QM SD ED hd i₀ hd1 hpol
  set Δ := galOrbit ED i₀ with hΔ
  set 𝒰 := quarterU ED Δ with h𝒰
  have hUH : 𝒰 ≤ Hgen QM.T := quarterU_le ED Δ
  -- step 4 from steps 1–3: some regular section has sums not reducing to `0`
  have hex : ¬ ∀ Y', RegSecE 𝒰 Y' → ∀ l, RegRed (usumE Y' l) 0 := by
    intro hall
    obtain ⟨q₁, Q₁, hq₁, hB⟩ := hBS QM SD ED hd i₀ hd1 hpol hall
    obtain ⟨q₂, Q₂, hq₂, hK⟩ := constSpan_le QM (hGI QM)
    obtain ⟨q₃, hq₃, hLG⟩ := QC.exists_listGrid QM
    set Q := q₁ * q₂ * q₃ * (Q₁ + Q₂ + 1) with hQ
    have hQpos : 0 < Q := by positivity
    have : NeZero Q := ⟨hQpos.ne'⟩
    have hle : Q₁ + Q₂ + 1 ≤ Q := by
      rw [hQ]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have hdv : ∀ q, q ∣ q₁ * q₂ * q₃ → Admissible q Q := fun q hq =>
      ⟨hQpos, dvd_trans hq (Dvd.intro _ rfl)⟩
    have hG : ∀ l, QC.ListGrid QM Q l := hLG Q (hdv q₃ (Dvd.intro_left _ rfl))
    have h1 := hB Q (hdv q₁ (by rw [mul_assoc]; exact Dvd.intro _ rfl)) (by omega) hG
    have h2 := hK Q (hdv q₂ (by rw [mul_comm q₁, mul_assoc]; exact Dvd.intro _ rfl)) (by omega) hG 𝒰 hUH
    -- `𝒰 ⊆ ℂ(z,x)·x`
    obtain ⟨a₀, -⟩ := exists_arc_QM QM 0
    have hsub : ∀ U ∈ 𝒰, U ∈ Submodule.span (Kzx m₁ m₂ m₃) {QC.genX} := fun U hU =>
      mem_span_genX_of (h2 (h1 (Submodule.subset_span ⟨U, hU, rfl⟩))) a₀
    -- `x ∈ 𝒰` by `lem:w3-cp`
    obtain ⟨U, hU, hU0⟩ := (Submodule.ne_bot_iff 𝒰).1 (hcp QM ED hd i₀ hd1 hpol)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsub U hU)
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hU0 hc.symm
    have hx : QC.genX ∈ 𝒰 := by
      have : QC.genX = c⁻¹ • U := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [this]; exact 𝒰.smul_mem _ hU
    -- every eigenform is in `Δ`
    have hall' : ∀ t, t ∈ Δ := by
      intro t
      by_contra ht
      have h0 := QC.lam_quarterU ED Δ ht hx
      rw [show QC.genX = (fun v => genPt (some v) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) from rfl, ED.at_x t] at h0
      exact one_ne_zero h0
    -- so `H = 𝒰 ⊆ ℂ(z,x)·x`, against `p_H ≥ 2`
    have hH : Hgen QM.T ≤ Submodule.span (Kzx m₁ m₂ m₃) {QC.genX} := fun h hh =>
      hsub h (Submodule.subset_span ⟨hh, fun t ht => absurd (hall' t) ht⟩)
    have h3 := Submodule.finrank_mono hH
    have h4 : Module.finrank (Kzx m₁ m₂ m₃) (Submodule.span (Kzx m₁ m₂ m₃)
        {(QC.genX : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)}) ≤ 1 := by
      have := finrank_span_le_card (R := Kzx m₁ m₂ m₃)
        ({(QC.genX : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} : Set (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
      simpa using this
    have := hdim QM
    omega
  push Not at hex
  obtain ⟨Y', hY', l₀, hl₀⟩ := hex
  obtain ⟨g, hg⟩ := polar_i_QM QM SD 𝒰 hUH Y' hY'
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hl₀
    simpa only [mul_zero] using hg l₀
  exact polarII_of_B hb QM SD 𝒰 hUH Y' hY' g hg0 hg

/-- **the field `orbit`, corrected**, with the response reduced to its paper pieces -/
theorem quarter_orbit_field' (hT : QuarterTangency) (hE : QuarterPolarExists) (hb : QuarterPolarB)
    (hBS : QuarterBundleStep) (hGI : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QC.QuarterGroupInput QM)
    (hcp : QuarterCP) (hdim : QuarterDimH) (hM : QuarterMultOne) : QuarterOrbitD :=
  quarter_orbit_field hT (quarterPolar_of hE hb) (quarterResponse_of hBS hGI hcp hdim hb) hM

end Circle.QC2
