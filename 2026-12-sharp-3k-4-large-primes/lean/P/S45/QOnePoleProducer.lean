import P.S45.QTForm
import P.S45.QBlocksC
import P.S45.PoleAtS
import P.S3.PolarIIMain
import P.Curve.PoleTrace

/-!
# S45/QOnePoleProducer — the producer of `OnePoleGridK` (`qgap_onePoleK`) from the two frozen inputs

**`onePoleGridK_of_inputs (hP : QSectionPoleK) (hB : QPerBranchK)`**: in the skeleton's context (a quarter, a
polar orbit `Δ = galOrbit ED i₀` with `IsQuarterActive`, `s₀ ∈ Δ`, B4.12 (ii) at `s₀`) `OnePoleGridK ED s₀` holds.

Assembly (the circle's PoleTN / OnePoleAssembleT, at the quarter): fix `0 < ε < η` with `8 deg(z) ε < 1`; at a
large admissible `Q` take the section `Y = qWinField … (⌊εQ⌋ + C) c` of `QSectionPoleK` and its pole datum at `s₀`;
`h = secFR …` is its substituted vector (`ker_secFC`, closed class `IsSectionFieldKc` with `k_Q = ⌊εQ⌋ + C`); blocks
I and S0 (`qIntegralOffSKc`, `qSimplePoleSKc`) give (I₀), (I∞), (S0); the place `P_*` is the one of the pole datum
(`exists_int_valuation` with `QPerBranchK` (b): `ord_{P_*}(z − 1) = 1`); (P1) from `QPerBranchK` (a) through
`exists_compatTC`; the coefficient family from `exists_coeff_familyTC`; then `onePoleGridK_of_data`.
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

/-- the closed digits widened by `k_Q` form the interval `[⌈Q b_a⌉, ⌊Q e_a⌋ + k_Q]` -/
theorem digitsK_clC_eq (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (kQ : ℕ) (a : Idx m₁ m₂ m₃)
    (hle : ⌈(Q : ℝ) * T.startOf a⌉ ≤ ⌊(Q : ℝ) * T.endOf a⌋) :
    digitsK T Q clC kQ a = Finset.Icc ⌈(Q : ℝ) * T.startOf a⌉ (⌊(Q : ℝ) * T.endOf a⌋ + kQ) := by
  have hdig : T.digitsOfArc Q clC a = Finset.Icc ⌈(Q : ℝ) * T.startOf a⌉ ⌊(Q : ℝ) * T.endOf a⌋ := by
    simp [Trio.digitsOfArc, clC]
  ext u
  constructor
  · intro hu
    exact Finset.mem_Icc.2 (PInt.mem_digitsK hdig hu)
  · intro hu
    rw [Finset.mem_Icc] at hu
    unfold digitsK
    rw [Finset.mem_image]
    by_cases h1 : u ≤ ⌊(Q : ℝ) * T.endOf a⌋
    · refine ⟨(u, 0), ?_, by simp⟩
      rw [Finset.mem_product, hdig, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨hu.1, h1⟩, by omega⟩
    · refine ⟨(⌊(Q : ℝ) * T.endOf a⌋, (u - ⌊(Q : ℝ) * T.endOf a⌋).toNat), ?_, ?_⟩
      · rw [Finset.mem_product, hdig, Finset.mem_Icc, Finset.mem_range]
        exact ⟨⟨hle, le_refl _⟩, by omega⟩
      · simp only
        omega

/-- **the producer of `qgap_onePoleK`** -/
theorem onePoleGridK_of_inputs (hP : QSectionPoleK) (hB : QPerBranchK)
    (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hd1 : ED.d i₀ = 1) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀)
    (hΔ : IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀)) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ QC2.galOrbit ED i₀)
    (hii : ∀ Y, PolyKernelField QM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) :
    OnePoleGridK ED s₀ := by
  classical
  have hds : ED.d s₀ ≠ 0 := by rw [hΔ.2.1 s₀ hs₀]; exact one_ne_zero
  have hz := zL_transcendental ED s₀
  obtain ⟨η, hη, HP⟩ := hP QM S3 ED hd i₀ hd1 hpol hΔ
  set D : ℝ := (degZ ED s₀ : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set ε : ℝ := min (η / 2) (1 / (16 * (D + 1))) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεη : ε < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h8 : 8 * D * ε < 1 := by
    have h1 : ε ≤ 1 / (16 * (D + 1)) := min_le_right _ _
    have h2 : 8 * D * ε ≤ 8 * D * (1 / (16 * (D + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 8 * D * (1 / (16 * (D + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; nlinarith
    linarith
  obtain ⟨C₁, q₁, Q₁, hq₁, H1⟩ := HP ε hε hεη
  obtain ⟨q₂, Q₂, hq₂, H2⟩ := hB QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨q₃, Q₃, hq₃, H3⟩ := PInt.qIntegralOffSKc QM ED
  obtain ⟨q₄, Q₄, hq₄, H4⟩ := PInt.qSimplePoleSKc QM ED
  obtain ⟨Q₅, H5⟩ := gridNondeg_trio QM.T clC
  obtain ⟨Q₆, H6⟩ := _root_.S3.PII.exists_Q₂ QM.T
  refine onePoleGridK_of_data ⟨ε, C₁, hε, h8, fun Q₀ => ?_⟩
  set q : ℕ := q₁ * q₂ * q₃ * q₄ * 4 with hqdef
  have hqpos : 0 < q := by positivity
  set Q : ℕ := q * (Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + Q₆ + 16) with hQdef
  have hQge : Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + Q₆ + 16 ≤ Q := Nat.le_mul_of_pos_left _ hqpos
  have hQpos : 0 < Q := by omega
  haveI hNZ : NeZero Q := ⟨hQpos.ne'⟩
  have hdvd : ∀ r, r ∣ q → Admissible r Q := fun r hr => ⟨hQpos, dvd_mul_of_dvd_left hr _⟩
  have hadm1 : Admissible q₁ Q := hdvd q₁ ⟨q₂ * q₃ * q₄ * 4, by rw [hqdef]; ring⟩
  have hadm2 : Admissible q₂ Q := hdvd q₂ ⟨q₁ * q₃ * q₄ * 4, by rw [hqdef]; ring⟩
  have hadm3 : Admissible q₃ Q := hdvd q₃ ⟨q₁ * q₂ * q₄ * 4, by rw [hqdef]; ring⟩
  have hadm4 : Admissible q₄ Q := hdvd q₄ ⟨q₁ * q₂ * q₃ * 4, by rw [hqdef]; ring⟩
  set kQ : ℕ := ⌊ε * Q⌋₊ + C₁ with hkQ
  refine ⟨Q, by omega, hNZ, kQ, ?_, ?_⟩
  · rw [hkQ]; push_cast
    have := Nat.floor_le (mul_nonneg hε.le (Nat.cast_nonneg Q)); linarith
  -- the section and its pole datum at `s₀`
  obtain ⟨c, hYU, hYK, hpole⟩ := H1 Q hadm1 (by omega)
  set lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉ with hlo
  set hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + (kQ : ℤ) with hhi
  have hYdef : qWinField QM.T Q kQ c = fieldXRange QM.T Q lo hi c := rfl
  obtain ⟨κ₀, Ω₀, _, ι₀, ψ₀, Γ₀, _, w₀, hSD₀, hpole₀⟩ := hpole s₀ hs₀
  obtain ⟨hκ₀, hT₀, ht₀, n₀, hn₀m, hn₀⟩ := hSD₀
  obtain ⟨hdet, hinj⟩ := H5 Q (by omega)
  have hc₀ := compat_of_compatTC hκ₀ hT₀
  have hdetG := det_Gmat_neC hT₀ hdet
  have hK : KernelT QM.T Q (fieldXRange QM.T Q lo hi c) := hYK
  obtain ⟨g, hg⟩ := exists_coeff_familyTC ED s₀ Q hii hinj hdet hdetG lo hi c hK
  set h : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ := secFR QM.T Q lo hi c with hhdef
  have hker := ker_secFC hT₀ hdet lo hi c hK
  have hsecK : IsSectionFieldKc QM.T Q kQ h c := by
    intro a
    have hle : ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ := by
      have h1 : (2 : ℝ) ≤ Q₆ * (QM.T.endOf a - QM.T.startOf a) := H6 a
      have hw : 0 < QM.T.endOf a - QM.T.startOf a := sub_pos.2 (_root_.S3.IK.startOf_lt_endOf QM.T a)
      have h2 : (Q₆ : ℝ) ≤ Q := by exact_mod_cast (show Q₆ ≤ Q by omega)
      have h3 : (2 : ℝ) ≤ Q * (QM.T.endOf a - QM.T.startOf a) :=
        le_trans h1 (mul_le_mul_of_nonneg_right h2 hw.le)
      have h4 : ((Q : ℝ) * QM.T.startOf a) + 1 ≤ (Q : ℝ) * QM.T.endOf a := by nlinarith
      have h5 : (⌈(Q : ℝ) * QM.T.startOf a⌉ : ℝ) < (Q : ℝ) * QM.T.startOf a + 1 := Int.ceil_lt_add_one _
      have h6 : (⌈(Q : ℝ) * QM.T.startOf a⌉ : ℝ) ≤ (Q : ℝ) * QM.T.endOf a := by linarith
      exact Int.le_floor.2 h6
    rw [digitsK_clC_eq QM.T Q kQ a hle]
    rfl
  obtain ⟨HBa, HBb⟩ := H2 Q hadm2 (by omega) kQ c hYU hYK s₀ hs₀
  -- the place `P_*` of the pole datum
  let uL : Valuation (LField ED s₀) Γ₀ := (w₀.comap ψ₀).comap (algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃))
  have huL : ∀ x : LField ED s₀, uL x = w₀ (ψ₀ (x : Kbar m₁ m₂ m₃)) := fun x => rfl
  have hzpi : ψ₀ ((zL ED s₀ - 1 : LField ED s₀) : Kbar m₁ m₂ m₃) = ι₀ (TF ^ Q - 1) := by
    have e1 : ((zL ED s₀ - 1 : LField ED s₀) : Kbar m₁ m₂ m₃) = polyBar (X none) - 1 := by
      show zBar m₁ m₂ m₃ - 1 = _
      rfl
    have e2 := hc₀ (X none)
    rw [substA, eval₂Hom_X'] at e2
    rw [e1, map_sub, map_one, e2, map_sub, map_one]
    rfl
  have hπlt : uL (zL ED s₀ - 1) < 1 := by
    rw [huL, hzpi, val_pi ht₀ hn₀]; exact hn₀
  have hπ0 : zL ED s₀ - 1 ≠ 0 := fun h0 => hz (by
    have : zL ED s₀ = 1 := sub_eq_zero.1 h0
    rw [this]; exact isAlgebraic_one)
  have hpole₀' : 1 < w₀ (ψ₀ (lamT ED s₀ κ₀ (fieldXRange QM.T Q lo hi c))) := hpole₀
  have hSD₀ : SDatum QM.T Q κ₀ ι₀ ψ₀ w₀ := ⟨hκ₀, hT₀, ht₀, n₀, hn₀m, hn₀⟩
  obtain ⟨v, hvs, hvO, hvπ⟩ := exists_int_valuation uL (zL ED s₀ - 1) hπ0 hπlt fun x hx0 => by
    obtain ⟨k, hk⟩ := HBb κ₀ Ω₀ ι₀ ψ₀ Γ₀ w₀ hSD₀ hpole₀ x hx0
    exact ⟨k, by rw [huL, huL]; exact hk⟩
  have hCle : ∀ c' : ℂ, w₀ (ψ₀ (algebraMap ℂ (Kbar m₁ m₂ m₃) c')) ≤ 1 := by
    intro c'
    by_cases h0 : c' = 0
    · rw [h0, map_zero, map_zero, map_zero]; exact zero_le_one
    have e := hc₀ (MvPolynomial.C c')
    rw [polyBar_C', substA, eval₂Hom_C] at e
    rw [e]
    show w₀ (ι₀ (cF (algebraMap ℂ (Fp m₁ m₂ m₃) c'))) ≤ 1
    exact (ht₀ _ ((map_ne_zero _).2 h0)).le
  let Ps : CirclePlan.Curve.Place (LField ED s₀) := ⟨uL.valuationSubring, fun c' =>
      (Valuation.mem_valuationSubring_iff _ _).2 (hCle c'),
    fun htop => by
      have : (zL ED s₀ - 1)⁻¹ ∈ uL.valuationSubring := htop ▸ ValuationSubring.mem_top _
      rw [Valuation.mem_valuationSubring_iff, map_inv₀,
        inv_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff uL).2 hπ0))] at this
      exact absurd hπlt (not_lt.2 this)⟩
  have hord : Ps.ord (zL ED s₀ - 1) = 1 := by
    rw [CirclePlan.Curve.Place.ord_eq Ps hvs hvO, hvπ, WithZero.log_exp]; norm_num
  have hPsw : ∀ x : LField ED s₀, x ∈ Ps.1 → w₀ (ψ₀ (x : Kbar m₁ m₂ m₃)) ≤ 1 := fun x hx =>
    (Valuation.mem_valuationSubring_iff _ _).1 hx
  -- the grid order and the points `𝒮`
  have hmass := QM.massA
  have hm4eq : ⌊QM.T.A.mass * Q⌋₊ = Q / 4 := by
    rw [hmass, show (1 / 4 : ℝ) * Q = (Q : ℝ) / 4 by ring]
    exact Nat.floor_div_eq_div Q 4
  have hQ4 : 4 ∣ Q := dvd_mul_of_dvd_left (Dvd.intro_left _ rfl) _
  refine ⟨clC, hdet, ⌊QM.T.A.mass * Q⌋₊, fun Ω _ ι ψb => PInt.lamL ED ψb s₀ (fun a => ι (h a)), g, Ps,
    ?_, ?_, ?_, hord, hg, ?_, ?_, ?_, Ω₀, inferInstance, ι₀, ψ₀, Γ₀, inferInstance, w₀, hc₀, ht₀, hPsw, ?_⟩
  · rw [hm4eq]; omega
  · rw [hm4eq]; omega
  · rw [hm4eq]
    have : ((Q / 4 : ℕ) : ℝ) * 4 = Q := by
      obtain ⟨r, hr⟩ := hQ4
      rw [hr, Nat.mul_div_cancel_left r (by norm_num)]; push_cast; ring
    linarith
  · -- (I₀), (I∞): block I
    intro Ω _ ι ψb hψ Γ _ w hw
    exact H3 Q (by omega) hadm3 kQ c h hker hsecK Ω ι ψb hψ Γ w hw s₀ hds
  · -- (S0): block S0
    intro Ω _ ι ψb hψ Γ _ w hw n hn hlt
    exact H4 Q (by omega) hadm4 kQ c h hker hsecK Ω ι ψb hψ Γ w hw n hn hlt s₀ hds
  · -- (P1): one branch only (QPerBranchK (a))
    intro Ω _ ι ψb hψ Γ _ w hw hnex hxex
    obtain ⟨n, hn, hlt⟩ := hnex
    obtain ⟨x, hxP, hx1⟩ := hxex
    by_contra hcon
    push Not at hcon
    obtain ⟨κ, hκ, hTκ⟩ := exists_compatTC QM.T Q hinj ι ψb hψ
    have hpl : 1 < w (ψb (lamT ED s₀ κ (qWinField QM.T Q kQ c))) := by
      rw [hYdef, lamT_eqC hTκ hdet ED s₀ lo hi c]; exact hcon
    have hiff := HBa κ₀ Ω₀ ι₀ ψ₀ Γ₀ w₀ hSD₀ hpole₀ κ Ω ι ψb Γ w ⟨hκ, hTκ, hw, n, hn, hlt⟩ hpl x
    exact absurd (hiff.1 (hPsw x hxP)) (not_le.2 hx1)
  · -- (W): the pole
    show 1 < w₀ (PInt.lamL ED ψ₀ s₀ fun a => ι₀ (secFR QM.T Q lo hi c a))
    rw [← lamT_eqC hT₀ hdet ED s₀ lo hi c]
    exact hpole₀'

/-- **the producer from the split inputs** (i) `QSectionNonGxK`, (ii) `QSectionPoleOfNonGxK`, `QuarterPolarB`
(proved: `S3.QP.quarterPolarB`) and `QPerBranchK` -/
theorem onePoleGridK_of_split (hi : QSectionNonGxK) (hii : QSectionPoleOfNonGxK) (hb : QC2.QuarterPolarB)
    (hB : QPerBranchK) (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hd1 : ED.d i₀ = 1) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀)
    (hΔ : IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀)) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ QC2.galOrbit ED i₀)
    (hii' : ∀ Y, PolyKernelField QM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) :
    OnePoleGridK ED s₀ :=
  onePoleGridK_of_inputs (qSectionPoleK_of hi hii hb) hB QM S3 ED hd i₀ hd1 hpol hΔ hs₀ hii'

end Sep

end S45

end Circle
