import P.S3.Polar7Join
import P.S3.Degree4S

/-!
# S3/Polar7Chart — the `ChartAtTn` / `ChartIdent` (input of step 4S of the degree argument)

Statement: `S3.O15.ChartAtTn`, `S3.O15.ChartIdent` (DegreeSteps.lean, copied unchanged from
). Source: w2-a6.tex l.862–866 (the lattice of `𝓕` at `T_n`, `n ∈ 𝒮`, is the
chart lattice: regular fields of the generic fibre in the variables `(s, v, t)` of `lem:w2-inputs`(b)) and
l.948–951 (regularity at `T_n` read off the first nonzero Laurent coefficient).

* `j_n = eps Q hτ` (PolarIIOmega1): `T ↦ τ`, `x ↦ ι(x)`, with `τ^Q = 1 + s`, `τ ≡ ζ^n` (`exists_tau`); it
  lies over `ψ_Q` (`eps_psiQ`).
* (I1): the field of a section is a `ℂ(T)`-combination of positive-plane vectors (`descent_expand`, at a gap by
  `TransportGap` = `transportGap_MM`); along a saturated basis of `ℂ(s,v,t) ⊗ 𝒰` (`exists_satBasis`) its image has
  integral coefficients (`coeffs_integral_Ω`), since the image is integral (`P_generic`: the inputs at `τ` are
  integral).
* (I2): write the numerator and `Dg^E` (times powers of `T`) as polynomials `(X − ζ^n)^i f₁`, `(X − ζ^n)^e d₁` with
  `f₁(ζ^n), d₁(ζ^n) ≠ 0` in `ℂ[p]`; the images of `f₁`, `d₁` are units (`P_generic`), so integrality gives `e ≤ i`
  and `(X − ζ^n)^e` cancels.

Proved here (compiles, standard axioms): `S3.F7.chartAtTn_all`, **`S3.F7.chartIdent`** `: ChartIdent MM S3` for every
matched minimum and `S3Data`, with no further hypothesis; hence `S3.F7.step4S_of_step3 : Step3 → Step4S`.
-/

open MvPolynomial Circle Finset
open Circle.Trio (KT varT varX)
open scoped Matrix

noncomputable section

namespace S3.PII

open PV PI S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Ωm" => Ω m₁ m₂ m₃
local notation "cΩ" => algebraMap ℂ (Ω m₁ m₂ m₃)
local notation "vΩ" => PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

section I2


variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- `ε ∘ φ ∘ toLaurent` on `ℂ[p][X]` -/
def eL {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) : Polynomial Rp →+* Ωm :=
  ((eps Q hτ).comp (IK.phi T Q IK.cl)).comp Polynomial.toLaurent

theorem eL_eq {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) :
    eL T Q hτ = Polynomial.eval₂RingHom
      (aeval (fun b => eps Q hτ (T.pOfX Q IK.cl b)) : Rp →ₐ[ℂ] Ωm).toRingHom τ := by
  refine Polynomial.ringHom_ext (fun r => ?_) ?_
  · simp only [eL, RingHom.comp_apply, Polynomial.toLaurent_C, IK.phi_C, eps_aeval, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · simp only [eL, RingHom.comp_apply, Polynomial.toLaurent_X, IK.phi_T, zpow_one, eps_varT,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem eL_phi {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (f : Polynomial Rp) :
    eps Q hτ (IK.phi T Q IK.cl (Polynomial.toLaurent f)) = eL T Q hτ f := rfl

/-- the image of a polynomial not vanishing at `ζ^n` is a unit -/
theorem eL_unit {n : ℕ} {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1)
    (hPint : ∀ a, vΩ (eps Q hτ (T.pOfX Q IK.cl a)) ≤ 1)
    (hPgen : ∀ F : Rp, F ≠ 0 → vΩ (aeval (fun a => eps Q hτ (T.pOfX Q IK.cl a)) F) = 1)
    (f : Polynomial Rp) (hf : f.eval (algebraMap ℂ Rp (zeta Q ^ n)) ≠ 0) : vΩ (eL T Q hτ f) = 1 := by
  set P : Idx m₁ m₂ m₃ → Ωm := fun a => eps Q hτ (T.pOfX Q IK.cl a)
  have hc : vΩ (cΩ (zeta Q ^ n)) = 1 := val_cΩ_ne (pow_ne_zero _ zeta_ne_zero')
  have hτv := tau_val Q hτn
  have hPP : ∀ a, vΩ (P a - P a) < 1 := fun a => by rw [sub_self, map_zero]; exact zero_lt_one
  refine val_eq_one_of_cong (hPgen _ hf) ?_
  rw [eL_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum,
    ← sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [map_mul, map_pow (aeval P) (algebraMap ℂ Rp (zeta Q ^ n)) i, AlgHom.commutes, ← mul_sub, Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_cong _ hPint hPint hPP).1) (pow_cong hτv.le hc.le hτn i)

theorem factor_at (f : Polynomial Rp) (hf : f ≠ 0) (a : Rp) :
    ∃ (i : ℕ) (f₁ : Polynomial Rp), f = (Polynomial.X - Polynomial.C a) ^ i * f₁ ∧ f₁.eval a ≠ 0 := by
  classical
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf a
  refine ⟨_, q, hq, fun h => hnd ?_⟩
  exact Polynomial.dvd_iff_isRoot.2 h

theorem eL_factor {n : ℕ} {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (i : ℕ) (f₁ : Polynomial Rp) :
    eL T Q hτ ((Polynomial.X - Polynomial.C (algebraMap ℂ Rp (zeta Q ^ n))) ^ i * f₁) =
      (τ - cΩ (zeta Q ^ n)) ^ i * eL T Q hτ f₁ := by
  rw [map_mul, map_pow, map_sub, eL_eq]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes]

/-- **(I2)**: a function `N / Dg^E` with integral image is regular at `T_n` -/
theorem chart_I2 (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) {n : ℕ} {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ)
    (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1)
    (hPint : ∀ a, vΩ (eps Q hτ (T.pOfX Q IK.cl a)) ≤ 1)
    (hPgen : ∀ F : Rp, F ≠ 0 → vΩ (aeval (fun a => eps Q hτ (T.pOfX Q IK.cl a)) F) = 1)
    (g : KT m₁ m₂ m₃) (E : ℕ) (Pn : LaurentPolynomial Rp)
    (h : g * O15.phiQ T Q (O15.Dg T Q ^ E) = O15.phiQ T Q Pn) (hv : vΩ (eps Q hτ g) ≤ 1) :
    O15.PRegAt T Q (O15.zU Q n) g := by
  classical
  have hτv := tau_val Q hτn
  have hd0' : τ - cΩ (zeta Q ^ n) ≠ 0 := tau_ne Q hτ
  have hDg : (IK.phi T Q IK.cl) (O15.Dg T Q) ≠ 0 := by
    have e1 := RingHom.congr_fun (phi_κ T Q IK.cl) (G0T T Q IK.cl).det
    rw [RingHom.comp_apply] at e1
    show (IK.phi T Q IK.cl) (κ (G0T T Q IK.cl).det) ≠ 0
    rw [e1, show (G0T T Q IK.cl).det = det0 T Q IK.cl from rfl, evT_det0, Matrix.det_transpose]
    exact IK.Gmat_det_ne_zero T Q IK.cl hne
  have hφT : ∀ N : ℕ, (IK.phi T Q IK.cl) (LaurentPolynomial.T (N : ℤ)) ≠ 0 := fun N => by
    rw [IK.phi_T]; exact zpow_ne_zero _ IK.varT_ne_zero
  have hepsT : ∀ N : ℕ, eps Q hτ ((IK.phi T Q IK.cl) (LaurentPolynomial.T (N : ℤ))) = τ ^ N := fun N => by
    rw [IK.phi_T, map_zpow₀, eps_varT, zpow_natCast]
  obtain ⟨N₁, f, hf⟩ := LaurentPolynomial.exists_T_pow Pn
  obtain ⟨N₂, d, hd⟩ := LaurentPolynomial.exists_T_pow (O15.Dg T Q ^ E)
  have hφd : (IK.phi T Q IK.cl) (Polynomial.toLaurent d) ≠ 0 := by
    rw [hd, map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hDg) (hφT N₂)
  have key : g * (IK.phi T Q IK.cl) (Polynomial.toLaurent d) * (IK.phi T Q IK.cl) (LaurentPolynomial.T N₁) =
      (IK.phi T Q IK.cl) (Polynomial.toLaurent f) * (IK.phi T Q IK.cl) (LaurentPolynomial.T N₂) := by
    rw [hd, hf, map_mul, map_mul]
    have h' : g * (IK.phi T Q IK.cl) (O15.Dg T Q ^ E) = (IK.phi T Q IK.cl) Pn := h
    rw [← h']; ring
  have hd0 : d ≠ 0 := by rintro rfl; exact hφd (by rw [map_zero, map_zero])
  by_cases hf0 : f = 0
  · have hg : g = 0 := by
      rw [hf0, map_zero, map_zero, zero_mul] at key
      rcases mul_eq_zero.1 key with h1 | h1
      · exact (mul_eq_zero.1 h1).resolve_right hφd
      · exact absurd h1 (hφT N₁)
    refine ⟨0, 1, by rw [hg, zero_mul, map_zero], ?_⟩
    rw [map_one]; exact one_ne_zero
  obtain ⟨i, f₁, rfl, hf₁⟩ := factor_at f hf0 (algebraMap ℂ Rp (zeta Q ^ n))
  obtain ⟨e, d₁, rfl, hd₁⟩ := factor_at d hd0 (algebraMap ℂ Rp (zeta Q ^ n))
  have hu_f := eL_unit T Q hτ hτn hPint hPgen f₁ hf₁
  have hu_d := eL_unit T Q hτ hτn hPint hPgen d₁ hd₁
  -- valuations
  have hk := congrArg (eps Q hτ) key
  simp only [map_mul (eps Q hτ), hepsT] at hk
  rw [eL_phi, eL_phi, eL_factor, eL_factor] at hk
  have hvk := congrArg vΩ hk
  simp only [Valuation.map_mul, Valuation.map_pow, hu_f, hu_d, hτv, one_pow, mul_one] at hvk
  set w := vΩ (τ - cΩ (zeta Q ^ n))
  have hw0 : w ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hd0'
  have hei : e ≤ i := by
    by_contra hlt
    push Not at hlt
    have e2 : w ^ e = w ^ i * w ^ (e - i) := by rw [← pow_add]; congr 1; omega
    rw [e2, mul_comm (vΩ _), mul_assoc] at hvk
    have h3 : w ^ (e - i) * vΩ (eps Q hτ g) = 1 := by
      have := mul_left_cancel₀ (pow_ne_zero i hw0) (hvk.trans (mul_one _).symm)
      exact this
    have h4 : w ^ (e - i) < 1 := pow_lt_one' hτn (by omega)
    have h5 : w ^ (e - i) * vΩ (eps Q hτ g) ≤ w ^ (e - i) := mul_le_of_le_one_right' hv
    rw [h3] at h5
    exact absurd (lt_of_le_of_lt h5 h4) (lt_irrefl _)
  -- cancel `(T − ζ^n)^e`
  have hlw : (IK.phi T Q IK.cl) (Polynomial.toLaurent
      (Polynomial.X - Polynomial.C (algebraMap ℂ Rp (zeta Q ^ n)))) ≠ 0 := by
    intro h0
    have := congrArg (eps Q hτ) h0
    rw [eL_phi, map_zero, show (Polynomial.X - Polynomial.C (algebraMap ℂ Rp (zeta Q ^ n))) =
      (Polynomial.X - Polynomial.C (algebraMap ℂ Rp (zeta Q ^ n))) ^ 1 * 1 by ring,
      eL_factor, map_one, pow_one, mul_one] at this
    exact hd0' this
  refine ⟨Polynomial.toLaurent ((Polynomial.X - Polynomial.C (algebraMap ℂ Rp (zeta Q ^ n))) ^ (i - e) * f₁) *
    LaurentPolynomial.T N₂, Polynomial.toLaurent d₁ * LaurentPolynomial.T N₁, ?_, ?_⟩
  · show g * (IK.phi T Q IK.cl) _ = (IK.phi T Q IK.cl) _
    apply mul_left_cancel₀ (pow_ne_zero e hlw)
    have hi : i = e + (i - e) := by omega
    rw [hi, pow_add] at key
    simp only [map_mul (IK.phi T Q IK.cl), map_mul (Polynomial.toLaurent (R := Rp)),
      map_pow (IK.phi T Q IK.cl), map_pow (Polynomial.toLaurent (R := Rp))] at key ⊢
    linear_combination key
  · rw [map_mul, O15.evalU, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T_n]
    refine mul_ne_zero ?_ (pow_ne_zero _ (Units.ne_zero _))
    exact hd₁

end I2

end S3.PII

namespace S3.F7

open PV PI S3.Orb S3.PII

variable {m₁ m₂ m₃ : ℕ}

local notation "Ωm" => Ω m₁ m₂ m₃
local notation "cΩ" => algebraMap ℂ (Ω m₁ m₂ m₃)
local notation "vΩ" => PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)

/-- **`ChartAtTn` at every point of `𝒮`, every gap frame** -/
theorem chartIdent (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : O15.ChartIdent MM S3 := by
  classical
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := transportGap_MM MM S3.Rsp dF L q₀ hq hL η hη
  obtain ⟨Q₂, hQ₂⟩ := exists_Q₂ MM.T
  refine ⟨max Q₁ Q₂, fun Q _ hQ hA hQint k hk hgap hne n hnS => ?_⟩
  have hdig : ∀ a, (MM.T.digitsOfArc Q IK.cl a).Nonempty := by
    intro a
    rw [← Finset.card_pos]
    have h1 := IK.card_digitsOfArc MM.T Q IK.cl hQint a
    have h2 : (2 : ℝ) ≤ Q * (MM.T.endOf a - MM.T.startOf a) := le_trans (hQ₂ a)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (le_max_right _ _) hQ)
        (sub_pos.2 (IK.startOf_lt_endOf MM.T a)).le)
    have : (0 : ℝ) < (MM.T.digitsOfArc Q IK.cl a).card := by rw [h1]; split_ifs <;> linarith
    exact_mod_cast this
  have hstab := hQ₁ Q (le_trans (le_max_left _ _) hQ) hA hQint k hk hgap
  have hn' : ∀ l, n + Fintype.card (Al m₁ m₂ m₃ l) < (MM.T.digitsOfList Q IK.cl l).card := by
    intro l
    obtain ⟨a₁, ha₁⟩ := exists_arc_of_MM MM l
    have hb1 := S_bound MM.T Q hQint MM.balanced hL hnS l a₁ ha₁
    have hpos := card_Al_pos MM.T Q hdig (l := l) (by omega)
    obtain ⟨a, ha⟩ := exists_jIndex (l := l) (k := Fintype.card (Al m₁ m₂ m₃ l) - 1) (Nat.sub_lt hpos one_pos)
    have := S_bound MM.T Q hQint MM.balanced hL hnS l a.1 a.2
    rw [ha] at this
    omega
  obtain ⟨τ, hτ, hτn⟩ := exists_tau (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n
  set P : Idx m₁ m₂ m₃ → Ωm := fun a => eps Q hτ (MM.T.pOfX Q IK.cl a)
  obtain ⟨hPint, hPgen⟩ := P_generic MM.T Q hdig hn' hτ hτn P (fun l a => eps_pOfX MM.T Q hdig hn' hτ hτn l a)
  have hτv := tau_val Q hτn
  have hPP : ∀ a, vΩ (P a - P a) < 1 := fun a => by rw [sub_self, map_zero]; exact zero_lt_one
  refine ⟨eps Q hτ, fun y => (eps_psiQ Q hτ y).trans rfl, ?_, ?_⟩
  · -- (I1)
    intro sec hsec
    obtain ⟨F, hF, hFeq⟩ := descent_expand Q MM.T S3.Rsp IK.cl L dF k hstab
      (Submodule.subset_span ⟨sec, hsec, rfl⟩ : MM.T.fieldX Q IK.cl sec ∈ MM.T.GammaSpan S3.Rsp Q IK.cl L dF k)
    obtain ⟨r, b, bb, hbV, hbb, hli, hspan⟩ := exists_satBasis
      (polarFields (MM.T.posPlane S3.Rsp Q IK.cl L dF k)) (regular_polarFields _)
    set Y : Idx m₁ m₂ m₃ → Ωm := fun a => eps Q hτ (MM.T.fieldX Q IK.cl sec a)
    have hY : ∀ a, Y a = ∑ u ∈ MM.T.digitsOfArc Q IK.cl a, aeval P (sec a u) * τ ^ u :=
      fun a => eps_fieldX MM.T Q hτ sec a
    have hYint : ∀ a, vΩ (Y a) ≤ 1 := by
      intro a
      rw [hY a]
      refine Valuation.map_sum_le _ fun u _ => ?_
      beta_reduce
      rw [Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)), map_zpow₀, hτv, one_zpow, mul_one]
      exact (aeval_cong (sec a u) hPint hPint hPP).1
    choose ψc hψc using fun i => (Submodule.mem_span_range_iff_exists_fun (Kst m₁ m₂ m₃)).1
      (hspan (iota_mem_span (hF i)))
    set Φ : Fin r → Ωm := fun j => ∑ i ∈ range Q, (Q : Ωm)⁻¹ * τ ^ (-(i : ℤ)) * φ (ψc i j)
    have hYexp : ∀ a, Y a = ∑ j, Φ j * φ (b j a) := by
      intro a
      show eps Q hτ (MM.T.fieldX Q IK.cl sec a) = _
      rw [hFeq a, map_sum]
      simp only [map_mul, map_inv₀, map_natCast, map_zpow₀, eps_varT, eps_psiQ]
      have hι : ∀ i, ι (F i a) = ∑ j, ψc i j * b j a := by
        intro i
        have := congrFun (hψc i) a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        exact this.symm
      simp only [hι, map_sum, map_mul, mul_sum, Φ, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    have hΦ := coeffs_integral_Ω b bb hbb hli Φ (fun a => by rw [← hYexp a]; exact hYint a)
    refine ⟨r, Φ, b, hΦ, fun j => ⟨hbV j, fun a => ⟨_, hbb j a⟩⟩, ?_⟩
    funext a
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hYexp a
  · -- (I2)
    intro g E Pn h hv
    exact chart_I2 MM.T Q hdig hτ hτn hPint hPgen g E Pn h hv

/-- the same, one frame and one point -/
theorem chartAtTn_all (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) :
    O15.GapFrame MM S3.Rsp (fun dF L Q _ k => ∀ n ∈ O15.sPts MM.T Q L, O15.ChartAtTn MM S3 dF L Q k n) :=
  chartIdent MM S3

/-- **step 4 over `𝒮` from step 3 alone** (the glue `step4S_of_chart` with `chartIdent`) -/
theorem step4S_of_step3 {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h3 : O15.Step3 MM S3 ED) : O15.Step4S MM S3 ED :=
  O15.step4S_of_chart h3 (chartIdent MM S3)

end S3.F7
