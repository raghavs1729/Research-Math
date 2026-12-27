import P.QA.CovB
import P.QA.AtOne

/-!
# QA/CovConst — `prop:w3-covariant`: assembly (see `QA/Cov.lean` for the statement)

The first part repeats, for any map `h` from trilinear forms to a normed space whose norm is invariant under unitary
changes of the form, which is holomorphic and bounded on bounded sets, the arguments of `Fuchs/Assembly.lean` for
`Gcov` (`locallyNormHol_g`, `logBoundedAtZero_g`, `logBoundedAtInfty_g`).
-/

open Matrix Metric Circle Filter Topology Set
open CirclePlan.Poly (closureUV)

noncomputable section

set_option linter.deprecated false

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {h : (Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) → E}

/-- the norm of `h` is invariant under block-unitary changes of the form -/
def NormInvB (h : (Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) → E) : Prop :=
  ∀ (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) {A : Matrix (Fin m₁) (Fin m₁) ℂ}
    {B : Matrix (Fin m₂) (Fin m₂) ℂ} {C : Matrix (Fin m₃) (Fin m₃) ℂ}, A ∈ unitaryGroup _ ℂ →
    B ∈ unitaryGroup _ ℂ → C ∈ unitaryGroup _ ℂ → ‖h (transform τ (blk3 A B C))‖ = ‖h τ‖

theorem norm_transform_const {ι : Type*} [Fintype ι] {τ : ι → ι → ι → ℂ} {G : Matrix ι ι ℂ} {β : ℝ}
    (hτ : ∀ a b d, ‖τ a b d‖ ≤ β) (a b d : ι) :
    ‖transform τ G a b d‖ ≤ (Fintype.card ι : ℝ) ^ 3 * (β * (∑ u, ∑ a, ‖G u a‖) ^ 3) := by
  refine norm_transform_le τ G (fun _ => 0) 0 β _ (by positivity) (fun u v x => by simpa using hτ u v x)
    (fun u a => ?_) a b d
  simp only [mul_zero, Real.exp_zero, mul_one]
  exact (Finset.single_le_sum (f := fun a => ‖G u a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun u => ∑ a, ‖G u a‖) (fun _ _ => by positivity) (Finset.mem_univ u))

/-- the covariant in a holomorphic frame is holomorphic -/
theorem differentiableAt_cov_frame (hd : ∀ (τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (z : ℂ), (∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z) → DifferentiableAt ℂ (fun w => h (τ w)) z) {GA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ}
    {GB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ} {GC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ} {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hA : ∀ i j, DifferentiableAt ℂ (fun w => GA w i j) z)
    (hB : ∀ i j, DifferentiableAt ℂ (fun w => GB w i j) z)
    (hC : ∀ i j, DifferentiableAt ℂ (fun w => GC w i j) z) :
    DifferentiableAt ℂ (fun w => h (transform ((w - 1)⁻¹ • T.tauZ w)
      (blk3 (GA w) (GB w) (GC w)))) z := by
  refine hd _ _ fun a b d => differentiableAt_transform (fun a b d => ?_)
    (differentiableAt_blk3 hA hB hC) a b d
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - 1)⁻¹) z :=
    ((differentiableAt_id (𝕜 := ℂ) (x := z)).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz1)
  exact h1.mul (differentiableAt_tauZ_entry T hz0 a b d)

theorem locallyNormHol_cov (hu : NormInvB h)
    (hd : ∀ (τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (z : ℂ), (∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z) → DifferentiableAt ℂ (fun w => h (τ w)) z) (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e)
    (FC : UnitaryFrame T.C.b T.C.e) :
    LocallyNormHol E (fun z => ‖h (Fz T FA FB FC z)‖) {0, 1}ᶜ := by
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  obtain ⟨hz0, hz1⟩ := hz
  have hne : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ w ≠ 1 :=
    (isOpen_ne.inter isOpen_ne).mem_nhds ⟨hz0, hz1⟩
  rcases lt_trichotomy 0 z.im with hpos | hzero | hneg
  · have hupO : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
    have hup := hupO.mem_nhds (show z ∈ {v : ℂ | 0 < v.im} from hpos)
    refine ⟨fun w => h (transform ((w - 1)⁻¹ • T.tauZ w)
      (blk3 (FA.Ψp w) (FB.Ψp w) (FC.Ψp w))), ?_, ?_⟩
    · filter_upwards [hup, hne] with w hw hw01
      have ho := hupO.mem_nhds hw
      exact differentiableAt_cov_frame hd hw01.1 hw01.2
        (fun i j => (FA.hol_p i j).differentiableAt ho)
        (fun i j => (FB.hol_p i j).differentiableAt ho)
        (fun i j => (FC.hol_p i j).differentiableAt ho)
    · filter_upwards [hup] with w hw
      have hw' : 0 < w.im := hw
      simp only [Fz, UnitaryFrame.at, if_pos hw']
  · -- the real axis
    set s := z.re
    have hzs : z = (s : ℂ) := Complex.ext (by simp [s]) (by simp [← hzero])
    have hs0 : s ≠ 0 := fun h => hz0 (by rw [hzs, h]; simp)
    have hs1 : s ≠ 1 := fun h => hz1 (by rw [hzs, h]; simp)
    set r := min (FA.rad s) (min (FB.rad s) (FC.rad s))
    have hr : 0 < r := lt_min (FA.rad_pos s hs0 hs1)
      (lt_min (FB.rad_pos s hs0 hs1) (FC.rad_pos s hs0 hs1))
    have hballA : ball (s : ℂ) r ⊆ ball (s : ℂ) (FA.rad s) := ball_subset_ball (min_le_left _ _)
    have hballB : ball (s : ℂ) r ⊆ ball (s : ℂ) (FB.rad s) :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
    have hballC : ball (s : ℂ) r ⊆ ball (s : ℂ) (FC.rad s) :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
    have hball : ball (s : ℂ) r ∈ 𝓝 z := by rw [hzs]; exact ball_mem_nhds _ hr
    refine ⟨fun w => h (transform ((w - 1)⁻¹ • T.tauZ w)
      (blk3 (FA.Θ s w) (FB.Θ s w) (FC.Θ s w))), ?_, ?_⟩
    · filter_upwards [hball, hne] with w hw hw01
      exact differentiableAt_cov_frame hd hw01.1 hw01.2
        (fun i j => (FA.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (hballA hw)))
        (fun i j => (FB.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (hballB hw)))
        (fun i j => (FC.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (hballC hw)))
    · filter_upwards [hball] with w hw
      obtain ⟨UA, hUA, hA⟩ := FA.at_eq_Θ_mul hs0 hs1 (hballA hw)
      obtain ⟨UB, hUB, hB⟩ := FB.at_eq_Θ_mul hs0 hs1 (hballB hw)
      obtain ⟨UC, hUC, hC⟩ := FC.at_eq_Θ_mul hs0 hs1 (hballC hw)
      show ‖h (transform _ (blk3 (FA.at w) (FB.at w) (FC.at w)))‖ = _
      rw [hA, hB, hC, ← blk3_mul, ← transform_transform,
        hu _ hUA hUB hUC]
  · have hdnO : IsOpen {v : ℂ | v.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hdn := hdnO.mem_nhds (show z ∈ {v : ℂ | v.im < 0} from hneg)
    refine ⟨fun w => h (transform ((w - 1)⁻¹ • T.tauZ w)
      (blk3 (FA.Ψm w) (FB.Ψm w) (FC.Ψm w))), ?_, ?_⟩
    · filter_upwards [hdn, hne] with w hw hw01
      have ho := hdnO.mem_nhds hw
      exact differentiableAt_cov_frame hd hw01.1 hw01.2
        (fun i j => (FA.hol_m i j).differentiableAt ho)
        (fun i j => (FB.hol_m i j).differentiableAt ho)
        (fun i j => (FC.hol_m i j).differentiableAt ho)
    · filter_upwards [hdn] with w hw
      have hw' : w.im < 0 := hw
      have hw'' : ¬ 0 < w.im := by linarith
      simp only [Fz, UnitaryFrame.at, if_neg hw'', if_pos hw']

theorem cov_Fz_at_zero (hu : NormInvB h) (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e)
    (FC : UnitaryFrame T.C.b T.C.e) {w : ℂ} (hA : w.re < FA.c0) (hB : w.re < FB.c0)
    (hC : w.re < FC.c0) :
    ‖h (Fz T FA FB FC (Complex.exp w))‖ =
      ‖h (transform ((Complex.exp w - 1)⁻¹ • T.tauZ (Complex.exp w))
        (blk3 (FA.Fr0 w * FA.C0) (FB.Fr0 w * FB.C0) (FC.Fr0 w * FC.C0)))‖ := by
  obtain ⟨MA, hMA, hA'⟩ := FA.at0 w hA
  obtain ⟨MB, hMB, hB'⟩ := FB.at0 w hB
  obtain ⟨MC, hMC, hC'⟩ := FC.at0 w hC
  simp only [Fz, UnitaryFrame.at]
  rw [hA', hB', hC', ← blk3_mul, ← transform_transform,
    hu _ hMA hMB hMC]

theorem cov_Fz_at_infty (hu : NormInvB h) (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e)
    (FC : UnitaryFrame T.C.b T.C.e) {w : ℂ} (hA : FA.cI < w.re) (hB : FB.cI < w.re)
    (hC : FC.cI < w.re) :
    ‖h (Fz T FA FB FC (Complex.exp w))‖ =
      ‖h (transform ((Complex.exp w - 1)⁻¹ • T.tauZ (Complex.exp w))
        (blk3 (FA.FrI w * FA.CI) (FB.FrI w * FB.CI) (FC.FrI w * FC.CI)))‖ := by
  obtain ⟨MA, hMA, hA'⟩ := FA.atI w hA
  obtain ⟨MB, hMB, hB'⟩ := FB.atI w hB
  obtain ⟨MC, hMC, hC'⟩ := FC.atI w hC
  simp only [Fz, UnitaryFrame.at]
  rw [hA', hB', hC', ← blk3_mul, ← transform_transform,
    hu _ hMA hMB hMC]

theorem differentiableAt_cov_log (hd : ∀ (τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (z : ℂ), (∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z) → DifferentiableAt ℂ (fun w => h (τ w)) z) {GA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ}
    {GB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ} {GC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ} {w : ℂ}
    (hw1 : Complex.exp w ≠ 1)
    (hA : ∀ i j, DifferentiableAt ℂ (fun v => GA v i j) w)
    (hB : ∀ i j, DifferentiableAt ℂ (fun v => GB v i j) w)
    (hC : ∀ i j, DifferentiableAt ℂ (fun v => GC v i j) w) :
    DifferentiableAt ℂ (fun v => h (transform ((Complex.exp v - 1)⁻¹ • T.tauZ (Complex.exp v))
      (blk3 (GA v) (GB v) (GC v)))) w := by
  refine hd _ _ fun a b d => differentiableAt_transform (fun a b d => ?_)
    (differentiableAt_blk3 hA hB hC) a b d
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : DifferentiableAt ℂ (fun v : ℂ => (Complex.exp v - 1)⁻¹) w :=
    ((Complex.differentiableAt_exp (x := w)).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hw1)
  have h2 : DifferentiableAt ℂ (fun v => T.tauZ (Complex.exp v) a b d) w :=
    (differentiableAt_tauZ_entry T (Complex.exp_ne_zero w) a b d).comp w
      Complex.differentiableAt_exp
  exact h1.mul h2

theorem logBoundedAtZero_cov (hu : NormInvB h)
    (hd : ∀ (τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (z : ℂ), (∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z) → DifferentiableAt ℂ (fun w => h (τ w)) z)
    (hb : ∀ β : ℝ, ∃ B : ℝ, ∀ τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ, (∀ a b d, ‖τ a b d‖ ≤ β) → ‖h τ‖ ≤ B) (hav : T.LiftAvoid) (FA : UnitaryFrame T.A.b T.A.e)
    (FB : UnitaryFrame T.B.b T.B.e) (FC : UnitaryFrame T.C.b T.C.e) :
    LogBoundedAtZero E (fun z => ‖h (Fz T FA FB FC z)‖) := by
  set c := min (min FA.c0 (min FB.c0 FC.c0)) (-Real.log 2)
  have hcA : c ≤ FA.c0 := (min_le_left _ _).trans (min_le_left _ _)
  have hcB : c ≤ FB.c0 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcC : c ≤ FC.c0 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc2 : c ≤ -Real.log 2 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_small : ∀ w : ℂ, w.re < c → ‖Complex.exp w‖ ≤ 1 / 2 := by
    intro w hw
    rw [Complex.norm_exp]
    calc Real.exp w.re ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hne1 : ∀ w : ℂ, w.re < c → Complex.exp w ≠ 1 := by
    intro w hw h
    have := hexp_small w hw
    rw [h, norm_one] at this; norm_num at this
  refine ⟨c, fun w => h (transform ((Complex.exp w - 1)⁻¹ • T.tauZ (Complex.exp w))
    (blk3 (FA.Fr0 w * FA.C0) (FB.Fr0 w * FB.C0) (FC.Fr0 w * FC.C0))), ?_, ?_, ?_⟩
  · intro w hw
    have hw' : w.re < c := hw
    have ho : ∀ c' : ℝ, c ≤ c' → {v : ℂ | v.re < c'} ∈ 𝓝 w := fun c' hc' =>
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show w ∈ {v : ℂ | v.re < c'} from lt_of_lt_of_le hw' hc')
    refine (differentiableAt_cov_log hd (hne1 w hw')
      (differentiableAt_mul_const _ fun i j => (FA.hol_Fr0 i j).differentiableAt (ho _ hcA))
      (differentiableAt_mul_const _ fun i j => (FB.hol_Fr0 i j).differentiableAt (ho _ hcB))
      (differentiableAt_mul_const _ fun i j => (FC.hol_Fr0 i j).differentiableAt (ho _ hcC)))
      |>.differentiableWithinAt
  · intro w hw
    exact cov_Fz_at_zero hu FA FB FC (hw.trans_le hcA) (hw.trans_le hcB) (hw.trans_le hcC)
  · -- boundedness
    obtain ⟨KA, hKA⟩ := FA.growth0
    obtain ⟨KB, hKB⟩ := FB.growth0
    obtain ⟨KC, hKC⟩ := FC.growth0
    set K := max (max KA (max KB KC)) 0
    have hK0 : 0 ≤ K := le_max_right _ _
    set β := (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (2 * K ^ 3)
    set KC := ∑ u, ∑ a, ‖blk3 FA.C0 FB.C0 FC.C0 u a‖
    obtain ⟨Bd, hBd⟩ := hb ((Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (β * KC ^ 3))
    refine ⟨Bd, ?_⟩
    rintro _ ⟨z, ⟨hz0, hzc⟩, rfl⟩
    set w := Complex.log z
    have hzw : Complex.exp w = z := Complex.exp_log hz0
    have hwre : w.re < c := by
      rw [Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz0)]; exact hzc
    have hre0 : w.re ≤ 0 := by linarith
    show ‖h (Fz T FA FB FC z)‖ ≤ _
    rw [← hzw, cov_Fz_at_zero hu FA FB FC (hwre.trans_le hcA) (hwre.trans_le hcB)
      (hwre.trans_le hcC)]
    have hblk : blk3 (FA.Fr0 w * FA.C0) (FB.Fr0 w * FB.C0) (FC.Fr0 w * FC.C0) =
        blk3 (FA.Fr0 w) (FB.Fr0 w) (FC.Fr0 w) * blk3 FA.C0 FB.C0 FC.C0 := (blk3_mul _ _ _ _ _ _).symm
    rw [hblk, ← transform_transform]
    refine hBd _ (norm_transform_const (norm_transform_le _ _ (sW T) w.re 2 K hK0 ?_ ?_))
    · -- the scalar factor and the carries
      intro u v x
      have hinv : ‖(Complex.exp w - 1)⁻¹‖ ≤ 2 := by
        rw [norm_inv]
        have h1 : 1 / 2 ≤ ‖Complex.exp w - 1‖ := by
          have := norm_sub_norm_le (1 : ℂ) (Complex.exp w)
          rw [norm_one, norm_sub_rev] at this
          linarith [hexp_small w hwre]
        calc ‖Complex.exp w - 1‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h1
          _ = 2 := by norm_num
      have htau := norm_tauZ_exp_le T (sW T) w w.re (fun i j k => by
        rw [norm_exp_zpow_neg]
        refine Real.exp_le_exp.mpr ?_
        have := Int.floor_le (T.A.b i + T.B.b j + T.C.b k)
        simp only [sW, Sum.elim_inl, Sum.elim_inr]
        show -(⌊T.A.b i + T.B.b j + T.C.b k⌋ : ℝ) * w.re ≤ _
        nlinarith) u v x
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul hinv htau (norm_nonneg _) (by norm_num)
    · refine norm_blk3_le (sW T) w.re K hK0 (fun i α => ?_) (fun i α => ?_) (fun i α => ?_)
      · refine (hKA w (hwre.trans_le hcA) i α).trans ?_
        refine mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hK0
        have := start_le T.A i α
        simp only [sW, Sum.elim_inl]; nlinarith
      · refine (hKB w (hwre.trans_le hcB) i α).trans ?_
        refine mul_le_mul ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hK0
        have := start_le T.B i α
        simp only [sW, Sum.elim_inl, Sum.elim_inr]; nlinarith
      · refine (hKC w (hwre.trans_le hcC) i α).trans ?_
        refine mul_le_mul ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hK0
        have := start_le T.C i α
        simp only [sW, Sum.elim_inr]; nlinarith

theorem logBoundedAtInfty_cov (hu : NormInvB h)
    (hd : ∀ (τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (z : ℂ), (∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z) → DifferentiableAt ℂ (fun w => h (τ w)) z)
    (hb : ∀ β : ℝ, ∃ B : ℝ, ∀ τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ, (∀ a b d, ‖τ a b d‖ ≤ β) → ‖h τ‖ ≤ B) (hav : T.LiftAvoid) (FA : UnitaryFrame T.A.b T.A.e)
    (FB : UnitaryFrame T.B.b T.B.e) (FC : UnitaryFrame T.C.b T.C.e) :
    LogBoundedAtInfty E (fun z => ‖h (Fz T FA FB FC z)‖) := by
  set c := max (max FA.cI (max FB.cI FC.cI)) (Real.log 2)
  have hcA : FA.cI ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hcB : FB.cI ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hcC : FC.cI ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hc2 : Real.log 2 ≤ c := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_big : ∀ w : ℂ, c < w.re → 2 ≤ ‖Complex.exp w‖ := by
    intro w hw
    rw [Complex.norm_exp]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp w.re := Real.exp_le_exp.mpr (by linarith)
  have hne1 : ∀ w : ℂ, c < w.re → Complex.exp w ≠ 1 := by
    intro w hw h
    have := hexp_big w hw
    rw [h, norm_one] at this; norm_num at this
  refine ⟨c, fun w => h (transform ((Complex.exp w - 1)⁻¹ • T.tauZ (Complex.exp w))
    (blk3 (FA.FrI w * FA.CI) (FB.FrI w * FB.CI) (FC.FrI w * FC.CI))), ?_, ?_, ?_⟩
  · intro w hw
    have hw' : c < w.re := hw
    have ho : ∀ c' : ℝ, c' ≤ c → {v : ℂ | c' < v.re} ∈ 𝓝 w := fun c' hc' =>
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show w ∈ {v : ℂ | c' < v.re} from lt_of_le_of_lt hc' hw')
    refine (differentiableAt_cov_log hd (hne1 w hw')
      (differentiableAt_mul_const _ fun i j => (FA.hol_FrI i j).differentiableAt (ho _ hcA))
      (differentiableAt_mul_const _ fun i j => (FB.hol_FrI i j).differentiableAt (ho _ hcB))
      (differentiableAt_mul_const _ fun i j => (FC.hol_FrI i j).differentiableAt (ho _ hcC)))
      |>.differentiableWithinAt
  · intro w hw
    exact cov_Fz_at_infty hu FA FB FC (hcA.trans_lt hw) (hcB.trans_lt hw) (hcC.trans_lt hw)
  · obtain ⟨KA, hKA⟩ := FA.growthI
    obtain ⟨KB, hKB⟩ := FB.growthI
    obtain ⟨KC, hKC⟩ := FC.growthI
    set K := max (max KA (max KB KC)) 0
    have hK0 : 0 ≤ K := le_max_right _ _
    set β := (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (2 * K ^ 3)
    set KC := ∑ u, ∑ a, ‖blk3 FA.CI FB.CI FC.CI u a‖
    obtain ⟨Bd, hBd⟩ := hb ((Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (β * KC ^ 3))
    refine ⟨Bd, ?_⟩
    rintro _ ⟨z, hzc, rfl⟩
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos c).trans hzc)
    set w := Complex.log z
    have hzw : Complex.exp w = z := Complex.exp_log hz0
    have hwre : c < w.re := by
      rw [Complex.log_re, Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hz0)]; exact hzc
    have hre0 : 0 ≤ w.re := by linarith
    show ‖h (Fz T FA FB FC z)‖ ≤ _
    rw [← hzw, cov_Fz_at_infty hu FA FB FC (hcA.trans_lt hwre) (hcB.trans_lt hwre)
      (hcC.trans_lt hwre)]
    have hblk : blk3 (FA.FrI w * FA.CI) (FB.FrI w * FB.CI) (FC.FrI w * FC.CI) =
        blk3 (FA.FrI w) (FB.FrI w) (FC.FrI w) * blk3 FA.CI FB.CI FC.CI := (blk3_mul _ _ _ _ _ _).symm
    rw [hblk, ← transform_transform]
    refine hBd _ (norm_transform_const (norm_transform_le _ _ (eW T) w.re 2 K hK0 ?_ ?_))
    · intro u v x
      have hinv : ‖(Complex.exp w - 1)⁻¹‖ ≤ 2 * Real.exp (-w.re) := by
        rw [norm_inv]
        have h1 : ‖Complex.exp w‖ / 2 ≤ ‖Complex.exp w - 1‖ := by
          have := norm_sub_norm_le (Complex.exp w) 1
          rw [norm_one] at this
          linarith [hexp_big w hwre]
        have hpos : 0 < ‖Complex.exp w‖ / 2 := by
          have := hexp_big w hwre; linarith
        calc ‖Complex.exp w - 1‖⁻¹ ≤ (‖Complex.exp w‖ / 2)⁻¹ := inv_anti₀ hpos h1
          _ = 2 * Real.exp (-w.re) := by
              rw [Complex.norm_exp, Real.exp_neg]; field_simp
      set wt' : Idx m₁ m₂ m₃ → ℝ := fun u => eW T u - 1 / 3
      have htau := norm_tauZ_exp_le T wt' w w.re (fun i j k => by
        rw [norm_exp_zpow_neg]
        refine Real.exp_le_exp.mpr ?_
        have := (T.carry_bounds hav i j k).2.2
        simp only [wt', eW, Sum.elim_inl, Sum.elim_inr]
        show -(⌊T.A.b i + T.B.b j + T.C.b k⌋ : ℝ) * w.re ≤ _
        have hK : (T.K i j k : ℝ) = ⌊T.A.b i + T.B.b j + T.C.b k⌋ := rfl
        rw [← hK]
        nlinarith) u v x
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      calc ‖(Complex.exp w - 1)⁻¹‖ * ‖T.tauZ (Complex.exp w) u v x‖
          ≤ (2 * Real.exp (-w.re)) * Real.exp (-w.re * (wt' u + wt' v + wt' x)) :=
            mul_le_mul hinv htau (norm_nonneg _) (by positivity)
        _ = 2 * Real.exp (-w.re * (eW T u + eW T v + eW T x)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [wt']; ring
    · refine norm_blk3_le (eW T) w.re K hK0 (fun i α => ?_) (fun i α => ?_) (fun i α => ?_)
      · refine (hKA w (hcA.trans_lt hwre) i α).trans ?_
        refine mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hK0
        have := end_ge T.A i α
        simp only [eW, Sum.elim_inl]; nlinarith
      · refine (hKB w (hcB.trans_lt hwre) i α).trans ?_
        refine mul_le_mul ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hK0
        have := end_ge T.B i α
        simp only [eW, Sum.elim_inl, Sum.elim_inr]; nlinarith
      · refine (hKC w (hcC.trans_lt hwre) i α).trans ?_
        refine mul_le_mul ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hK0
        have := end_ge T.C i α
        simp only [eW, Sum.elim_inr]; nlinarith


/-- the transformed form in the frame at `1 + e^w` reduces to the local frame `W e^{wB}` -/
theorem cov_Fz_at_one (hu : NormInvB h) (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e)
    (FC : UnitaryFrame T.C.b T.C.e) {w : ℂ} (hA : w.re < FA.c1) (hB : w.re < FB.c1)
    (hC : w.re < FC.c1) :
    ‖h (Fz T FA FB FC (1 + Complex.exp w))‖ =
      ‖h (transform (transform ((Complex.exp w)⁻¹ • T.tauZ (1 + Complex.exp w))
        (blk3 (FA.W1 (Complex.exp w) * expB T.A.b T.A.e w)
          (FB.W1 (Complex.exp w) * expB T.B.b T.B.e w)
          (FC.W1 (Complex.exp w) * expB T.C.b T.C.e w))) (blk3 FA.C1 FB.C1 FC.C1))‖ := by
  obtain ⟨MA, hMA, hA'⟩ := FA.at1 w hA
  obtain ⟨MB, hMB, hB'⟩ := FB.at1 w hB
  obtain ⟨MC, hMC, hC'⟩ := FC.at1 w hC
  have e1 : (1 + Complex.exp w - 1) = Complex.exp w := by ring
  simp only [Fz, UnitaryFrame.at, e1]
  rw [hA', hB', hC', ← blk3_mul, ← blk3_mul, ← transform_transform, ← transform_transform,
    hu _ hMA hMB hMC]



theorem differentiableAt_FL (WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ) (WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ)
    (WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ) {w : ℂ} (hw : ‖Complex.exp w‖ < 1)
    (hA : ∀ i j, DifferentiableAt ℂ (fun t => WA t i j) (Complex.exp w))
    (hB : ∀ i j, DifferentiableAt ℂ (fun t => WB t i j) (Complex.exp w))
    (hC : ∀ i j, DifferentiableAt ℂ (fun t => WC t i j) (Complex.exp w)) (a b d : Idx m₁ m₂ m₃) :
    DifferentiableAt ℂ (fun w => FL T WA WB WC w a b d) w := by
  have hz0 : 1 + Complex.exp w ≠ 0 := fun h => by
    rw [show Complex.exp w = -1 by linear_combination h] at hw
    simp at hw
  have hfr : ∀ {m : ℕ} (xs ys : Fin m → ℝ) (W : ℂ → Matrix (Fin m) (Fin m) ℂ),
      (∀ i j, DifferentiableAt ℂ (fun t => W t i j) (Complex.exp w)) → ∀ i j,
      DifferentiableAt ℂ (fun w => (W (Complex.exp w) * expB xs ys w) i j) w := by
    intro m xs ys W hW i j
    simp only [Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ ?_
    · exact DifferentiableAt.comp (g := fun t => W t i k) w (hW i k) Complex.differentiableAt_exp
    · simp only [expB_apply]; fun_prop
  refine differentiableAt_transform (fun a b d => ?_)
    (differentiableAt_blk3 (hfr _ _ WA hA) (hfr _ _ WB hB) (hfr _ _ WC hC)) a b d
  simp only [Pi.smul_apply, smul_eq_mul]
  have he : DifferentiableAt ℂ (fun v : ℂ => 1 + Complex.exp v) w := by fun_prop
  exact (Complex.differentiableAt_exp.inv (Complex.exp_ne_zero w)).mul
    (DifferentiableAt.comp (g := fun v => T.tauZ v a b d) (f := fun v : ℂ => 1 + Complex.exp v) w
      (differentiableAt_tauZ_entry T hz0 a b d) he)

/-- boundedness at `1` in the logarithmic sense, from a bound in the local frame -/
theorem logBoundedAtOne_cov (hu : NormInvB h)
    (hd : ∀ (τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (z : ℂ),
      (∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z) → DifferentiableAt ℂ (fun w => h (τ w)) z)
    (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e) {c B : ℝ}
    (hB : ∀ w : ℂ, w.re < c → ‖h (transform (FL T FA.W1 FB.W1 FC.W1 w) (blk3 FA.C1 FB.C1 FC.C1))‖ ≤ B) :
    LogBoundedAtOne E (fun z => ‖h (Fz T FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame z)‖) := by
  set C₁ := blk3 FA.C1 FB.C1 FC.C1
  set c₂ := min (min c 0) (min FA.c1 (min FB.c1 FC.c1))
  have l1 : c₂ ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have l0 : c₂ ≤ 0 := (min_le_left _ _).trans (min_le_right _ _)
  have lA : c₂ ≤ FA.c1 := (min_le_right _ _).trans (min_le_left _ _)
  have lB : c₂ ≤ FB.c1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have lC : c₂ ≤ FC.c1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have heq : ∀ w : ℂ, w.re < c₂ →
      ‖h (Fz T FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame (1 + Complex.exp w))‖ =
        ‖h (transform (FL T FA.W1 FB.W1 FC.W1 w) C₁)‖ := by
    intro w hw
    have e := cov_Fz_at_one (T := T) hu FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame
      (lt_of_lt_of_le hw lA) (lt_of_lt_of_le hw lB) (lt_of_lt_of_le hw lC)
    rw [e, FL]
  refine ⟨c₂, fun w => h (transform (FL T FA.W1 FB.W1 FC.W1 w) C₁), fun w hw => ?_, heq, ⟨B, ?_⟩⟩
  · have hw' : w.re < c₂ := hw
    have hin : ∀ {c' : ℝ}, c₂ ≤ c' → Complex.exp w ∈ ball (0 : ℂ) (Real.exp c') := fun h => by
      rw [mem_ball_zero_iff, Complex.norm_exp]; exact Real.exp_lt_exp.mpr (hw'.trans_le h)
    have hn : ‖Complex.exp w‖ < 1 := by
      rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (hw'.trans_le l0)
    have hF : ∀ a b d, DifferentiableAt ℂ (fun w => FL T FA.W1 FB.W1 FC.W1 w a b d) w :=
      differentiableAt_FL FA.W1 FB.W1 FC.W1 hn
        (fun i j => (FA.hol_W1 i j).differentiableAt (isOpen_ball.mem_nhds (hin lA)))
        (fun i j => (FB.hol_W1 i j).differentiableAt (isOpen_ball.mem_nhds (hin lB)))
        (fun i j => (FC.hol_W1 i j).differentiableAt (isOpen_ball.mem_nhds (hin lC)))
    have hG : ∀ a b d, DifferentiableAt ℂ (fun w => transform (FL T FA.W1 FB.W1 FC.W1 w) C₁ a b d) w :=
      differentiableAt_transform (τ := FL T FA.W1 FB.W1 FC.W1) (G := fun _ => C₁) hF
        fun i j => differentiableAt_const _
    exact (hd (fun w => transform (FL T FA.W1 FB.W1 FC.W1 w) C₁) w hG).differentiableWithinAt
  · rintro _ ⟨z, ⟨hz1, hz⟩, rfl⟩
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hw : (Complex.log (z - 1)).re < c₂ := by
      rw [Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz1')]; exact hz
    have h2 := heq _ hw
    rw [Complex.exp_log hz1', add_sub_cancel] at h2
    exact h2.trans_le (hB _ (hw.trans_le l1))

/-- constancy on a connected open set, for holomorphic families equal to the frame up to unitary factors -/
theorem cov_const_on [StrictConvexSpace ℝ E] (hu : NormInvB h)
    (hd : ∀ (τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (z : ℂ),
      (∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z) → DifferentiableAt ℂ (fun w => h (τ w)) z)
    (hb : ∀ β : ℝ, ∃ B : ℝ, ∀ τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ,
      (∀ a b d, ‖τ a b d‖ ≤ β) → ‖h τ‖ ≤ B) (hav : T.LiftAvoid)
    (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)
    (h1 : LogBoundedAtOne E (fun z => ‖h (Fz T FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame z)‖))
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) (hU : U ⊆ {0, 1}ᶜ)
    (τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (hτ : ∀ z ∈ U, ∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z)
    (hM : ∀ z ∈ U, ∃ (A : Matrix (Fin m₁) (Fin m₁) ℂ) (B : Matrix (Fin m₂) (Fin m₂) ℂ)
      (C : Matrix (Fin m₃) (Fin m₃) ℂ), A ∈ unitaryGroup _ ℂ ∧ B ∈ unitaryGroup _ ℂ ∧ C ∈ unitaryGroup _ ℂ ∧
      Fz T FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame z = transform (τ z) (blk3 A B C)) :
    ∀ z ∈ U, ∀ z' ∈ U, h (τ z) = h (τ z') := by
  intro z hz z' hz'
  refine QA.const_of_punctures (locallyNormHol_cov hu hd _ _ _) (logBoundedAtZero_cov hu hd hb hav _ _ _)
    (logBoundedAtInfty_cov hu hd hb hav _ _ _) h1 hUo hUc hU
    (fun z hz => (hd τ z (hτ z hz)).differentiableWithinAt) (fun z hz => ?_) hz' z hz
  obtain ⟨A, B, C, hA, hB, hC, hMe⟩ := hM z hz
  rw [hMe, hu _ hA hB hC]

variable {κ : Type} [Fintype κ]

/-- the hypothesis at `z = 1`: bounded in the local frame, uniformly for bounded inputs -/
def BddOne (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (T : Trio m₁ m₂ m₃) (WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ)
    (WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ) (WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ) : Prop :=
  ∀ ρ : ℝ, ∃ c B : ℝ, ∀ w : ℂ, w.re < c → ∀ k : κ → Idx m₁ m₂ m₃ → ℂ, (∀ c u, ‖k c u‖ ≤ ρ) →
    ‖Ev p (FL T WA WB WC w) k‖ ≤ B

theorem exists_hL_bound {p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ} (hp : IsCovB p)
    {WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ} {WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ}
    {WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ} (h1 : BddOne p T WA WB WC)
    (CA : Matrix (Fin m₁) (Fin m₁) ℂ) (CB : Matrix (Fin m₂) (Fin m₂) ℂ) (CC : Matrix (Fin m₃) (Fin m₃) ℂ)
    (k : κ → Idx m₁ m₂ m₃ → ℂ) :
    ∃ c B : ℝ, ∀ w : ℂ, w.re < c → ‖hLB p k (transform (FL T WA WB WC w) (blk3 CA CB CC))‖ ≤ B := by
  obtain ⟨ρ, hρ⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun g : UB m₁ m₂ m₃ => actK (blk3 CA CB CC) (actK (bm g) k)) (by
      refine Continuous.continuousOn (continuous_pi fun c => ?_)
      exact continuous_const.matrix_mulVec (continuous_bm.matrix_mulVec continuous_const))
  obtain ⟨c, B, hB⟩ := h1 ρ
  refine ⟨c, ‖(ContinuousMap.toLp (E := ℂ) 2 (MeasureTheory.Measure.haar :
    MeasureTheory.Measure (UB m₁ m₂ m₃)) ℂ)‖ * max B 0, fun w hw => (norm_hLB_le k _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (ContinuousMap.norm_le _ (le_max_right _ _)).mpr fun g => ?_
  rw [hUB_apply, hp]
  refine (hB w hw _ fun c u => ?_).trans (le_max_left _ _)
  exact (norm_le_pi_norm _ u).trans ((norm_le_pi_norm _ c).trans (hρ g (mem_univ _)))

/-- the values of a covariant are constant on `U` -/
theorem ev_const_on {p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ} (hp : IsCovB p) (hav : T.LiftAvoid)
    (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)
    (h1 : BddOne p T FA.W1 FB.W1 FC.W1) (k : κ → Idx m₁ m₂ m₃ → ℂ)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) (hU : U ⊆ {0, 1}ᶜ)
    (τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (hτ : ∀ z ∈ U, ∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z)
    (hM : ∀ z ∈ U, ∃ (A : Matrix (Fin m₁) (Fin m₁) ℂ) (B : Matrix (Fin m₂) (Fin m₂) ℂ)
      (C : Matrix (Fin m₃) (Fin m₃) ℂ), A ∈ unitaryGroup _ ℂ ∧ B ∈ unitaryGroup _ ℂ ∧ C ∈ unitaryGroup _ ℂ ∧
      Fz T FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame z = transform (τ z) (blk3 A B C)) :
    ∀ z ∈ U, ∀ z' ∈ U, Ev p (τ z) k = Ev p (τ z') k := by
  obtain ⟨c, B, hB⟩ := exists_hL_bound hp h1 FA.C1 FB.C1 FC.C1 k
  intro z hz z' hz'
  exact hLB_injective (cov_const_on (h := hLB p k) (fun τ _ _ _ hA hB hC => norm_hLB_unitary hp k τ hA hB hC)
    (fun τ z hτ => differentiableAt_hLB k hτ) (bounded_hLB p k) hav FA FB FC
    (logBoundedAtOne_cov (h := hLB p k) (fun τ _ _ _ hA hB hC => norm_hLB_unitary hp k τ hA hB hC)
      (fun τ z hτ => differentiableAt_hLB k hτ) FA FB FC hB) hUo hUc hU τ hτ hM z hz z' hz')

/-- entries of `F` in a holomorphic frame are holomorphic -/
theorem differentiableAt_frame {GA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ} {GB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ}
    {GC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ} {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hA : ∀ i j, DifferentiableAt ℂ (fun w => GA w i j) z) (hB : ∀ i j, DifferentiableAt ℂ (fun w => GB w i j) z)
    (hC : ∀ i j, DifferentiableAt ℂ (fun w => GC w i j) z) (a b d : Idx m₁ m₂ m₃) :
    DifferentiableAt ℂ (fun w => transform (sig T w) (blk3 (GA w) (GB w) (GC w)) a b d) z := by
  refine differentiableAt_transform (fun a b d => ?_) (differentiableAt_blk3 hA hB hC) a b d
  simp only [sig, Pi.smul_apply, smul_eq_mul]
  exact (((differentiableAt_id (𝕜 := ℂ) (x := z)).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz1)).mul
    (differentiableAt_tauZ_entry T hz0 a b d)

section halves

variable {p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ} (hp : IsCovB p) (hav : T.LiftAvoid)
  (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)
  (h1 : BddOne p T FA.W1 FB.W1 FC.W1)
include hp hav h1

theorem ev_upper (k) : ∀ z ∈ {v : ℂ | 0 < v.im}, ∀ z' ∈ {v : ℂ | 0 < v.im},
    Ev p (Fp FA FB FC z) k = Ev p (Fp FA FB FC z') k := by
  have hupO : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
  exact ev_const_on hp hav FA FB FC h1 k hupO (convex_halfSpace_im_gt 0).isPreconnected QA.upper_sub _ (fun z hz => by
      have hz' := QA.upper_sub hz
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz'
      exact differentiableAt_frame hz'.1 hz'.2 (fun i j => (FA.hol_p i j).differentiableAt (hupO.mem_nhds hz))
        (fun i j => (FB.hol_p i j).differentiableAt (hupO.mem_nhds hz))
        (fun i j => (FC.hol_p i j).differentiableAt (hupO.mem_nhds hz))) (fun z hz => by
      have hz' : 0 < z.im := hz
      refine ⟨1, 1, 1, one_mem _, one_mem _, one_mem _, ?_⟩
      rw [blk3_one', Fp, transform_transform, Matrix.mul_one]
      simp only [Fz, UnitaryFrame.at, if_pos hz', sig])

theorem ev_lower (k) : ∀ z ∈ {v : ℂ | v.im < 0}, ∀ z' ∈ {v : ℂ | v.im < 0},
    Ev p (Fm FA FB FC z) k = Ev p (Fm FA FB FC z') k := by
  have hdnO : IsOpen {v : ℂ | v.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  exact ev_const_on hp hav FA FB FC h1 k hdnO (convex_halfSpace_im_lt 0).isPreconnected QA.lower_sub _ (fun z hz => by
      have hz' := QA.lower_sub hz
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz'
      exact differentiableAt_frame hz'.1 hz'.2 (fun i j => (FA.hol_m i j).differentiableAt (hdnO.mem_nhds hz))
        (fun i j => (FB.hol_m i j).differentiableAt (hdnO.mem_nhds hz))
        (fun i j => (FC.hol_m i j).differentiableAt (hdnO.mem_nhds hz))) (fun z hz => by
      have hz' : z.im < 0 := hz
      refine ⟨1, 1, 1, one_mem _, one_mem _, one_mem _, ?_⟩
      rw [blk3_one', Fm, transform_transform, Matrix.mul_one]
      simp only [Fz, UnitaryFrame.at, if_neg hz'.le.not_gt, if_pos hz', sig])

/-- continuation across the real axis at `s` -/
theorem ev_cross {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (MA : Matrix (Fin m₁) (Fin m₁) ℂ)
    (MB : Matrix (Fin m₂) (Fin m₂) ℂ) (MC : Matrix (Fin m₃) (Fin m₃) ℂ)
    (hM : ∀ z ∈ ball (s : ℂ) (min (FA.rad s) (min (FB.rad s) (FC.rad s))), z.im < 0 →
      blk3 (FA.Ψm z) (FB.Ψm z) (FC.Ψm z) = blk3 (FA.Θ s z) (FB.Θ s z) (FC.Θ s z) * blk3 MA MB MC) (k) :
    Ev p (Fm FA FB FC (-Complex.I)) k = Ev p (Fp FA FB FC Complex.I) (actK (blk3 MA MB MC) k) := by
  set M := blk3 MA MB MC with hMdef
  set r := min (FA.rad s) (min (FB.rad s) (FC.rad s))
  have hr : 0 < r := lt_min (FA.rad_pos s hs0 hs1) (lt_min (FB.rad_pos s hs0 hs1) (FC.rad_pos s hs0 hs1))
  have hrA : ball (s : ℂ) r ⊆ ball (s : ℂ) (FA.rad s) := ball_subset_ball (min_le_left _ _)
  have hrB : ball (s : ℂ) r ⊆ ball (s : ℂ) (FB.rad s) :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hrC : ball (s : ℂ) r ⊆ ball (s : ℂ) (FC.rad s) :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hball : ∀ z ∈ ball (s : ℂ) r, z ≠ 0 ∧ z ≠ 1 := by
    intro z hz
    have hbd := FA.rad_le s hs0 hs1
    have hz' : ‖z - s‖ < FA.rad s := mem_ball_iff_norm.mp (hrA hz)
    constructor
    · rintro rfl
      rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hz'
      linarith [hbd.1]
    · rintro rfl
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        at hz'
      linarith [hbd.2]
  have hpt : ∀ ε : ℝ, |ε| < r → (⟨s, ε⟩ : ℂ) ∈ ball (s : ℂ) r := by
    intro ε hε
    rw [mem_ball_iff_norm, show (⟨s, ε⟩ : ℂ) - s = ((ε : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact hε
  set zp : ℂ := ⟨s, r / 2⟩
  set zm : ℂ := ⟨s, -(r / 2)⟩
  have hzp : zp ∈ ball (s : ℂ) r := hpt _ (by rw [abs_of_pos (half_pos hr)]; linarith)
  have hzm : zm ∈ ball (s : ℂ) r := hpt _ (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)
  have hzpi : 0 < zp.im := half_pos hr
  have hzmi : zm.im < 0 := neg_lt_zero.mpr (half_pos hr)
  have ep : Fθ FA FB FC s zp = Fp FA FB FC zp := by
    simp only [Fθ, Fp]
    rw [FA.above s hs0 hs1 zp (hrA hzp) hzpi, FB.above s hs0 hs1 zp (hrB hzp) hzpi,
      FC.above s hs0 hs1 zp (hrC hzp) hzpi]
  have em : Ev p (Fm FA FB FC zm) k = Ev p (Fθ FA FB FC s zm) (actK M k) := by
    simp only [Fm, Fθ]
    rw [hM zm hzm hzmi, ← transform_transform, hMdef, hp]
  have eθ := ev_const_on hp hav FA FB FC h1 (actK M k) isOpen_ball (convex_ball (s : ℂ) r).isPreconnected
    (fun z hz => by simpa using hball z hz) (Fθ FA FB FC s)
    (fun z hz => differentiableAt_frame (hball z hz).1 (hball z hz).2
      (fun i j => (FA.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (hrA hz)))
      (fun i j => (FB.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (hrB hz)))
      (fun i j => (FC.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (hrC hz))))
    (fun z hz => by
      obtain ⟨UA, hUA, hA⟩ := FA.toUnitaryFrame.at_eq_Θ_mul hs0 hs1 (hrA hz)
      obtain ⟨UB, hUB, hB⟩ := FB.toUnitaryFrame.at_eq_Θ_mul hs0 hs1 (hrB hz)
      obtain ⟨UC, hUC, hC⟩ := FC.toUnitaryFrame.at_eq_Θ_mul hs0 hs1 (hrC hz)
      refine ⟨_, _, _, hUA, hUB, hUC, ?_⟩
      simp only [Fz, Fθ, sig]
      rw [hA, hB, hC, ← blk3_mul, ← transform_transform]) zm hzm zp hzp
  rw [ev_lower hp hav FA FB FC h1 k _ (by simp) zm hzmi, em, eθ, ep,
    ev_upper hp hav FA FB FC h1 _ _ hzpi Complex.I (by simp)]

end halves

/-- **bounded covariants at the quarter are constant** (`prop:w3-covariant`) -/
theorem covariant_const {p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ} (hp : IsCovB p) (hav : T.LiftAvoid)
    (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)
    (h1 : BddOne p T FA.W1 FB.W1 FC.W1) :
    ∃ C : (κ → Idx m₁ m₂ m₃ → ℂ) → ℂ, (∀ z : ℂ, 0 < z.im → ∀ k, Ev p (Fp FA FB FC z) k = C k) ∧
      ∀ g ∈ closureUV (gU T) (gV T), ∀ k, C (actK g k) = C k := by
  have hpI : Complex.I ∈ {v : ℂ | 0 < v.im} := by simp
  have x1 : ∀ k, Ev p (Fm FA FB FC (-Complex.I)) k = Ev p (Fp FA FB FC Complex.I) k := fun k => by
    have h := ev_cross hp hav FA FB FC h1 (s := -1) (by norm_num) (by norm_num) 1 1 1 (fun z hz hi => by
      rw [FA.below_neg _ (by norm_num) z (ball_subset_ball (min_le_left _ _) hz) hi,
        FB.below_neg _ (by norm_num) z (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz) hi,
        FC.below_neg _ (by norm_num) z (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz) hi,
        blk3_one', Matrix.mul_one]) k
    rwa [blk3_one', actK_one] at h
  have sU : ∀ k, Ev p (Fp FA FB FC Complex.I) (actK (jU T) k) = Ev p (Fp FA FB FC Complex.I) k := fun k => by
    rw [← x1 k]
    exact (ev_cross hp hav FA FB FC h1 (s := 1 / 2) (by norm_num) (by norm_num) (Dm T.A.b) (Dm T.B.b) (Dm T.C.b) (fun z hz hi => by
      rw [FA.below_mid _ (by norm_num) (by norm_num) z (ball_subset_ball (min_le_left _ _) hz) hi,
        FB.below_mid _ (by norm_num) (by norm_num) z
          (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz) hi,
        FC.below_mid _ (by norm_num) (by norm_num) z
          (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz) hi, blk3_mul]) k).symm
  have sRU : ∀ k, Ev p (Fp FA FB FC Complex.I) (actK (jR T * jU T) k) =
      Ev p (Fp FA FB FC Complex.I) k := fun k => by
    rw [← x1 k, show jR T * jU T = blk3 (Rm T.A.b T.A.e * Dm T.A.b) (Rm T.B.b T.B.e * Dm T.B.b)
      (Rm T.C.b T.C.e * Dm T.C.b) by rw [jR, jU, blk3_mul]]
    exact (ev_cross hp hav FA FB FC h1 (s := 2) (by norm_num) (by norm_num) (Rm T.A.b T.A.e * Dm T.A.b)
      (Rm T.B.b T.B.e * Dm T.B.b) (Rm T.C.b T.C.e * Dm T.C.b) (fun z hz hi => by
      rw [FA.below_pos _ (by norm_num) z (ball_subset_ball (min_le_left _ _) hz) hi,
        FB.below_pos _ (by norm_num) z
          (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz) hi,
        FC.below_pos _ (by norm_num) z
          (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz) hi, blk3_mul]) k).symm
  have hUU : jU T * star (jU T) = 1 := mem_unitaryGroup_iff.mp (jU_mem T)
  have sR : ∀ k, Ev p (Fp FA FB FC Complex.I) (actK (jR T) k) = Ev p (Fp FA FB FC Complex.I) k := fun k => by
    have e : actK (jU T) (actK (star (jU T)) k) = k := by rw [← actK_mul, hUU, actK_one]
    have h2 := sRU (actK (star (jU T)) k)
    rw [actK_mul, e] at h2
    rw [h2, ← sU, e]
  refine ⟨Ev p (Fp FA FB FC Complex.I), fun z hz k => ev_upper hp hav FA FB FC h1 k z hz _ hpI, fun g hg => ?_⟩
  have hcont : ∀ k : κ → Idx m₁ m₂ m₃ → ℂ, Continuous fun M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ =>
      Ev p (Fp FA FB FC Complex.I) (actK M k) := by
    intro k
    unfold Ev
    simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => ?_)
    rcases i with t | c
    · exact continuous_const
    · exact (continuous_apply c.2).comp (continuous_id.matrix_mulVec continuous_const)
  have hcl : IsClosed {M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ | ∀ k,
      Ev p (Fp FA FB FC Complex.I) (actK M k) = Ev p (Fp FA FB FC Complex.I) k} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun k => isClosed_eq (hcont k) continuous_const
  refine (closure_minimal ?_ hcl) hg
  intro M hM
  refine Submonoid.closure_induction (motive := fun M _ => ∀ k,
      Ev p (Fp FA FB FC Complex.I) (actK M k) = Ev p (Fp FA FB FC Complex.I) k) ?_ ?_ ?_ hM
  · rintro _ (rfl | rfl) k
    · exact sU k
    · show Ev p (Fp FA FB FC Complex.I) (actK (jU T * jR T) k) = _
      rw [actK_mul, sU, sR]
  · intro k; rw [actK_one]
  · intro A B _ _ hA hB k; rw [actK_mul, hA, hB]

end Fuchs
