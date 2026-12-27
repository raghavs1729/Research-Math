import P.QA.TorusG
import P.QA.PoleAlg
import P.QA.GB
import P.QA.DimCheck
import P.QA.ListsTwin
import P.QA.CovConst
import P.QA.PcovDeg

/-!
# QA/Q16 — `b_D = b_E` at one quarter (Q13–Q16, `thm:w3-second`), reduced to the analytic inputs

`bE_le_bD` (`lem:w3-gb`) is proved. For `b_D ≤ b_E` the proof of the source (w3-second.tex, proof of
`thm:w3-second`) is formalized here from one named input `QuarterSecondInput`, which collects, for a model with
`b_E < b_D`, a polynomial covariant `𝒫` (in the source: the `δ^{2b_Dν}` coefficients of the `q`-minors of
`ℒ(δ)`, `q = (2r + b_D)ν`, `ν = 2^{n₀}`) with

* covariance and homogeneity of degree `q` in the form (`IsCovB`: under block-diagonal changes, `IsHom`; definitions);
* `prop:w3-bounded`: bounded in the local frame at `z = 1` (`BddOne`);
* "the bound" of `lem:w3-weights` in algebraic form: `𝒫(cJ + τ₀)` has degree `≤ 2ν` in `c` (`DegJ`; from
  `rank 𝒥(δ) ≤ 2ν`), which gives the pole order at `z = 1` (`Fuchs.poleOrd_of_degJ`);
* `lem:w3-constant`, nonvanishing: `𝒫(T_z) ≠ 0` somewhere (from `lem:leadminor`);
* `lem:w3-kappa`: `q ≥ (M − 1)ν`.

Proved here from them (`quarter_bD_le_bE`): constancy and invariance (`Fuchs.covariant_const`), the blocks and their
torus elements (`QA.exists_torus`), the weight identity and integrality (`Fuchs.norm_C_Dall`,
`Fuchs.dvd_of_C_ne_zero`), the bound (`Fuchs.weight_le`), and the count (`QA.weights_count`, `QA.weights_contra`,
`QA.not_twins`).
-/

open Matrix Circle CirclePlan.Poly Fuchs

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ}

/-- **the named input**: the analytic lemmas of the second variation at one quarter -/
def QuarterSecondInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), bEs QM.T < bDs QM.T →
    ∃ (κ : Type) (_ : Fintype κ) (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (q n₀ : ℕ),
      IsCovB p ∧ IsHom p q ∧
      (∀ (FA : MonoFrame QM.T.A.b QM.T.A.e) (FB : MonoFrame QM.T.B.b QM.T.B.e)
          (FC : MonoFrame QM.T.C.b QM.T.C.e),
        BddOne p QM.T FA.W1 FB.W1 FC.W1) ∧
      DegJ p (2 * 2 ^ n₀) ∧
      (∃ z : ℂ, 0 < z.im ∧ ∃ k, Ev p (sig QM.T z) k ≠ 0) ∧
      (m₁ + m₂ + m₃ - 1) * 2 ^ n₀ ≤ q

/-- **`b_D ≤ b_E`** from the analytic inputs -/
theorem quarter_bD_le_bE (hS : QuarterSecondInput) (QM : QuarterModel m₁ m₂ m₃) : bDs QM.T ≤ bEs QM.T := by
  by_contra hlt
  push Not at hlt
  obtain ⟨κ, _, p, q, n₀, hp, hq, hfr, hdeg, ⟨z₀, hz₀, k₀, hk₀⟩, hqκ⟩ := hS QM hlt
  set T := QM.T
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  obtain ⟨FA⟩ := exists_monoFrame (interlacing T.A) (by omega)
  obtain ⟨FB⟩ := exists_monoFrame (interlacing T.B) (by omega)
  obtain ⟨FC⟩ := exists_monoFrame (interlacing T.C) (by omega)
  have hbdd := hfr FA FB FC
  set r := min (Real.exp FA.c1) (min (Real.exp FB.c1) (Real.exp FC.c1))
  have hr : 0 < r := lt_min (Real.exp_pos _) (lt_min (Real.exp_pos _) (Real.exp_pos _))
  have hpole := poleOrd_of_degJ (T := T) hdeg FA.W1 FB.W1 FC.W1 hr
    (fun i j => (FA.hol_W1 i j).mono (Metric.ball_subset_ball (min_le_left _ _)))
    (fun i j => (FB.hol_W1 i j).mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))))
    (fun i j => (FC.hol_W1 i j).mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))))
    FA.W1_zero FB.W1_zero FC.W1_zero
  obtain ⟨C, hC1, hC2⟩ := covariant_const hp QM.liftAvoid FA FB FC hbdd
  have hI : (0 : ℝ) < Complex.I.im := by simp
  have hCv : ∀ k, C k = Cv p FA FB FC k := fun k => (hC1 _ hI k).symm
  have hup : ∀ z : ℂ, 0 < z.im → ∀ k, Ev p (Fp FA FB FC z) k = Cv p FA FB FC k := fun z hz k =>
    (hC1 z hz k).trans (hCv k)
  have hG : ∀ g ∈ closureUV (gU T) (gV T), ∀ k, Cv p FA FB FC (actK g k) = Cv p FA FB FC k :=
    fun g hg k => by rw [← hCv, ← hCv]; exact hC2 g hg k
  -- the constant is not zero
  set Φ := blk3 (FA.Ψp z₀) (FB.Ψp z₀) (FC.Ψp z₀)
  have hΦ : IsUnit Φ.det := isUnit_det_blk3 (FA.inv_p z₀ hz₀) (FB.inv_p z₀ hz₀) (FC.inv_p z₀ hz₀)
  have hk : Cv p FA FB FC (actK Φ⁻¹ k₀) ≠ 0 := by
    rw [← hup z₀ hz₀, Fp, hp, ← actK_mul, mul_nonsing_inv _ hΦ, actK_one]
    exact hk₀
  obtain ⟨tor, htor⟩ := exists_torus (listsOK_of QM)
  have hw := weight_le hp hq tor hG (by omega) (by omega) (by omega) QM.massA QM.massB QM.massC hup hpole hk
  have hw' : (q : ℝ) * (1 / m₁ + 1 / m₂ + 1 / m₃) ≤ 8 * ((2 ^ n₀ : ℕ) : ℝ) := by
    push_cast at hw ⊢; linarith
  obtain ⟨e1, e2, e3, -⟩ := weights_count c₁ c₂ c₃ (by positivity) hqκ hw'
  rcases htor with ⟨b, hb⟩ | htw
  · have hd := dvd_of_C_ne_zero hp hq tor hG (by omega) (by omega) (by omega) b hk
    rw [hb, mul_one] at hd
    have h3 : cnt3 m₁ m₂ m₃ b = 3 := by
      fin_cases b <;> simp [cnt3, e1, e2, e3]
    rw [h3] at hd
    exact weights_contra c₁ c₂ c₃ hqκ hw' hd
  · exact not_twins QM e1 e2 e3 htw

/-- **Q16**: `b_D = b_E` at one quarter, from the analytic inputs -/
theorem quarter_bD_eq_bE_of (hS : QuarterSecondInput) (hQU : QuarterUnitaryRankBound)
    (QM : QuarterModel m₁ m₂ m₃) : bDs QM.T = bEs QM.T := by
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  exact le_antisymm (quarter_bD_le_bE hS QM)
    (bE_le_bD QM.T (by omega) (by omega) (by omega) (hQU QM))

/-- the original statement of Q16 (`Circle.quarter_bD_eq_bE`), from the analytic inputs -/
theorem quarter_bD_eq_bE_proof (hS : QuarterSecondInput) (hQU : QuarterUnitaryRankBound)
    (QM : QuarterModel m₁ m₂ m₃) : bDs QM.T = bEs QM.T :=
  quarter_bD_eq_bE_of hS hQU QM

/-! ### The source's covariant `𝒫`

Its formal properties are proved (`Fuchs.isCovB_Pcov`, `Fuchs.isHom_Pcov`, `Fuchs.degJ_Pcov`), so
`QuarterSecondInput` reduces to three analytic statements about `𝒫` (`QuarterPInput`): boundedness at `z = 1`
(`prop:w3-bounded`, Q14–Q15), a nonzero value (`lem:leadminor`), and `q ≥ (M − 1) ν` (`lem:w3-kappa`). -/

/-- **the remaining analytic input**, for the source's covariant -/
def QuarterPInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), bEs QM.T < bDs QM.T →
    ∃ (n₀ : ℕ) (il : Fin n₀ → Fin 3) (q b : ℕ),
      (∀ (FA : MonoFrame QM.T.A.b QM.T.A.e) (FB : MonoFrame QM.T.B.b QM.T.B.e)
          (FC : MonoFrame QM.T.C.b QM.T.C.e),
        BddOne (Pcov m₁ m₂ m₃ il q b) QM.T FA.W1 FB.W1 FC.W1) ∧
      (∃ z : ℂ, 0 < z.im ∧ ∃ k, Ev (Pcov m₁ m₂ m₃ il q b) (sig QM.T z) k ≠ 0) ∧
      (m₁ + m₂ + m₃ - 1) * 2 ^ n₀ ≤ q

theorem quarterSecondInput_of (h : QuarterPInput) : QuarterSecondInput := by
  intro m₁ m₂ m₃ QM hlt
  obtain ⟨n₀, il, q, b, hbdd, hne, hq⟩ := h QM hlt
  exact ⟨PIn n₀ q, inferInstance, Pcov m₁ m₂ m₃ il q b, q, n₀, isCovB_Pcov il b, isHom_Pcov il b, hbdd,
    degJ_Pcov (by have := QM.counts.1; omega) il b, hne, hq⟩

/-- **Q16 from the analytic input on `𝒫`** -/
theorem quarter_bD_eq_bE_P (hP : QuarterPInput) (hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃) :
    bDs QM.T = bEs QM.T :=
  quarter_bD_eq_bE_proof (quarterSecondInput_of hP) hQU QM

end QA
