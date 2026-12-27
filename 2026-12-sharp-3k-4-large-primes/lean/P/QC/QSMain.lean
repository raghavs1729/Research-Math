import P.QC.QSHyp
import P.QC.QSApprox

/-!
# QC/QSMain — piece (1) of the bundle step: `QBun.QuarterSumsVanish`

If every regular section of `𝒰` (lattice at `s = 0` in the chart `polarSubE`) has list sums reducing to `0`, then
every Laurent vector of the substituted `𝒰` has list sums vanishing at the points `ζ^r`, `r < Q/4`, of `𝒮`
(`w3-orbit.tex` l.271–272, with l.200–203). Proved for an arbitrary subspace `𝒰`, every `Q` with a list grid.

Route: `ρ : ℂ[s,v,t] → Lp[1/h]` (`QSRho`), `ρ ∘ polarSubE = σ`. A Laurent vector `y` of `𝒰_T` satisfies
`β π^k y = Σ c_i ρ(p_i)` with `p_i` substituted polynomial fields, `β` prime to `π`. `approx_core` gives `f_i`, `D`,
`N` over `ℂ[s,v,t]` with `Σ f_i p_i = s^k N`, `ρ(D) β y ≡ ρ(N) mod π`; `N/D` is a regular section, so its sums
are divisible by `s`, hence the sums of `y` vanish at `ξ`.
-/

open MvPolynomial Circle Circle.QC S3 QBun

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace QSums

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Fq" => Fp m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "A" => MvPolynomial (SV m₁ m₂ m₃) ℂ
local notation "A0" => MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "KS" => Kst m₁ m₂ m₃

theorem listOf_surj (QM : QuarterModel m₁ m₂ m₃) : Function.Surjective (listOf : Idx m₁ m₂ m₃ → Fin 3) := by
  obtain ⟨c1, c2, c3⟩ := QM.counts
  intro l
  fin_cases l
  · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩

theorem sum_e (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), eVec (listOf a) a = 1 := by
  obtain ⟨a₀, ha₀⟩ := listOf_surj QM l
  rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2])]
  exact S3.sum_eVec ha₀

/-- **piece (1), for an arbitrary subspace** -/
theorem sums_vanish (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (hred : ∀ Y', RegSecE 𝒰 Y' → ∀ l, RegRed (usumE Y' l) 0)
    (y : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (hy : (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (y a)) ∈
      QC2.substSpan (QC2.psiK QM Q hG) 𝒰)
    (l : Fin 3) (r : ℕ) (hr : r < Q / 4) :
    QC2.evS Q r (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0 := by
  classical
  obtain ⟨μ, ν, h1, h2, h3, h4, h5⟩ := proj_inverse (ι := Idx m₁ m₂ m₃) listOf (listOf_surj QM)
    (fun a => eVec (listOf a) a) (sum_e QM) (Gam QM Q r) (tau QM Q r) (gam_rows QM Q r hG hr)
    (gam_inj QM Q r hG hr)
  rw [substSpan_eq, Submodule.mem_span_set'] at hy
  obtain ⟨k, cF, gV, hsum⟩ := hy
  choose Yp hYp using fun i => (gV i).2
  obtain ⟨bden, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Lp) cF
  choose cL hcL using hb
  have hb0 : (bden : Lp) ≠ 0 := nonZeroDivisors.ne_zero bden.2
  have hmain : ∀ a, (bden : Lp) * y a = ∑ i, cL i * substLaurent QM.T Q (Yp i a) := by
    intro a
    apply IsFractionRing.injective Lp FTT
    have h := congrFun hsum a
    rw [map_mul, ← h, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ((gV i : Idx m₁ m₂ m₃ → FTT)) a = algebraMap Lp FTT (substLaurent QM.T Q (Yp i a)) :=
      (congrFun (hYp i).2 a).symm
    rw [map_mul, hcL i, Pi.smul_apply, e1, smul_eq_mul, Algebra.smul_def]
    ring
  obtain ⟨kk, b', hb', hb'ne⟩ := exists_pow_mul (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) hb0
  obtain ⟨β, hβdef⟩ : ∃ β : OO m₁ m₂ m₃ Q r, β = io Q r b' * hinv Q r ^ kk := ⟨_, rfl⟩
  have hβ' : ev Q r β ≠ 0 := by
    rw [hβdef, map_mul, map_pow, ev_io, ev_hinv]
    exact mul_ne_zero hb'ne (pow_ne_zero _ (inv_ne_zero ((map_ne_zero _).2 (evL_h0_ne Q r))))
  have hβ : ¬ piO Q r ∣ β := fun h => hβ' ((piO_dvd_iff Q r _).1 h)
  have hyO : ∀ a, β * piO Q r ^ kk * io Q r (y a) =
      ∑ i, io Q r (cL i) * rho QM Q r (polarSubE (Yp i a)) := by
    intro a
    have e : β * piO Q r ^ kk = io Q r (bden : Lp) := by
      rw [hb', map_mul, map_pow, ← piO_mul_hinv, hβdef]
      ring
    rw [e, ← map_mul, hmain a, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, rho_polarSubE QM Q r hG hr]
  obtain ⟨f, D, N, z, hD, hN, hz⟩ := approx_core (X none : A) (X_ne_zero none) (piO Q r) (piO_prime Q r)
    (rho QM Q r) (by rw [rho_X]; rfl) theta (rho_theta QM Q r hG hr) theta_theta theta_none
    (hdens QM Q r μ ν h1) (hdiv QM Q r μ ν (fun a b => h2 a b) h3 h4 h5)
    (fun i a => polarSubE (Yp i a)) (fun i a => theta_polarSubE _) (fun i => io Q r (cL i)) β hβ kk
    (fun a => io Q r (y a)) hyO
  have hD' : ev Q r (rho QM Q r D) ≠ 0 := fun h => hD ((piO_dvd_iff Q r _).2 h)
  have hD0 : red0 D ≠ 0 := by
    intro h
    apply hD'
    rw [ev_rho, h, map_zero, map_zero]
  have hDK : algebraMap A KS D ≠ 0 := by
    intro h
    apply hD0
    rw [(IsFractionRing.injective A KS) (h.trans (map_zero _).symm), map_zero]
  have hsK : algebraMap A KS (X none) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A KS)).2 (X_ne_zero none)
  let Y' : Idx m₁ m₂ m₃ → KS := fun a => algebraMap A KS (N a) / algebraMap A KS D
  have hreg : RegSecE 𝒰 Y' := by
    refine ⟨?_, fun a => ⟨algebraMap _ _ (red0 (N a)) / algebraMap _ _ (red0 D), N a, D, hD0,
      div_mul_cancel₀ _ hDK,
      div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective A0 (Kvt m₁ m₂ m₃))).2 hD0)⟩⟩
    have e : Y' = ∑ i, (algebraMap A KS (f i) / (algebraMap A KS (X none) ^ kk * algebraMap A KS D)) •
        subVecE (Yp i) := by
      funext a
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, subVecE]
      have h := congrArg (algebraMap A KS) (hN a)
      simp only [map_sum, map_mul, map_pow] at h
      calc Y' a = (algebraMap A KS (X none) ^ kk * algebraMap A KS (N a)) /
            (algebraMap A KS (X none) ^ kk * algebraMap A KS D) := by
            simp only [Y']; rw [mul_div_mul_left _ _ (pow_ne_zero _ hsK)]
        _ = (∑ i, algebraMap A KS (f i) * algebraMap A KS (polarSubE (Yp i a))) /
            (algebraMap A KS (X none) ^ kk * algebraMap A KS D) := by rw [← h]
        _ = _ := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Yp i, (hYp i).1, rfl⟩)
  obtain ⟨N₂, D₂, hD₂, hN₂, hg₂⟩ := hred Y' hreg l
  rw [zero_mul] at hg₂
  have hN₂0 : red0 N₂ = 0 := (IsFractionRing.injective A0 (Kvt m₁ m₂ m₃)) (hg₂.symm.trans (map_zero _).symm)
  obtain ⟨M, hMdef⟩ : ∃ M : A, M = ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), N a :=
    ⟨_, rfl⟩
  have hM : M * D₂ = N₂ * D := by
    apply IsFractionRing.injective A KS
    rw [map_mul, map_mul, ← hN₂, usumE, hMdef]
    simp only [Y']
    rw [← Finset.sum_div, map_sum]
    field_simp
  have hM0 : red0 M = 0 := by
    have h := congrArg red0 hM
    rw [map_mul, map_mul, hN₂0, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_right hD₂
  have hπM : ev Q r (rho QM Q r M) = 0 := by rw [ev_rho, hM0, map_zero, map_zero]
  have hfin : rho QM Q r D * β * io Q r (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) =
      rho QM Q r M + piO Q r * ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), z a := by
    rw [hMdef, map_sum, Finset.mul_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => hz a
  have h7 := congrArg (ev Q r) hfin
  rw [map_add, hπM, zero_add, map_mul (ev Q r) (piO Q r), ev_piO, zero_mul, map_mul, map_mul, ev_io] at h7
  exact (mul_eq_zero.1 h7).resolve_left (mul_ne_zero hD' hβ')

/-- **`QBun.QuarterSumsVanish`** (piece (1) of the bundle step) -/
theorem quarterSumsVanish : QBun.QuarterSumsVanish := by
  intro m₁ m₂ m₃ QM ED hd i₀ hi₀ hpol hred
  exact ⟨1, 0, one_pos, fun Q _ _ _ hG y hy l s hs => sums_vanish QM Q hG _ hred y hy l s hs⟩

end QSums
