import P.Fuchs.Expansion
import P.Fuchs.Specialize

/-!
# B2.3: assembly of the maximum-principle argument (unitarytest.md l.117–167)

Trio `T` with unitary frames `FA, FB, FC` (one per list, `Frame.lean`). With
`Φ(z) = blk3 (FA.at z) (FB.at z) (FC.at z)` and `F(z) = transform ((z−1)⁻¹ τ_z) Φ(z)`, the function
`g z = Gcov p (F z)` satisfies the hypotheses of `eq_zero_of_punctures` (`MaxPrinciple.lean`) with
`E = C(Kset (Idx m₁ m₂ m₃) p, ℂ)`:

* `locallyNormHol_g` (single-valuedness by unitary gluing, U15 (ii));
* `logBoundedAtZero_g`, `logBoundedAtInfty_g` (boundedness at `0`, `∞`, l.124–132);
* `tendsto_g_one` (`g → 0` at `1`, from (4), the split bound and `4a > 1`, l.151–158).

Algebraic helpers: `transform_transform`, `blk3_mul`, `blk3_mem_unitaryGroup`, `isUnit_det_blk3`,
`rank_ctr_smul`, `rank_ctr_transform`, `even_rank_ctr_tauZ`.
-/

open Matrix Metric Circle Filter Topology

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ}

/-! ### algebraic helpers -/

theorem sum3_prod {α : Type*} [Fintype α] (g : α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, g a b c = ∑ x : α × α × α, g x.1 x.2.1 x.2.2 := by
  calc ∑ a, ∑ b, ∑ c, g a b c = ∑ a, ∑ y : α × α, g a y.1 y.2 :=
        Finset.sum_congr rfl fun a _ => (Fintype.sum_prod_type' (g a)).symm
    _ = ∑ x : α × α × α, g x.1 x.2.1 x.2.2 :=
        (Fintype.sum_prod_type' (fun a (y : α × α) => g a y.1 y.2)).symm

theorem transform_transform {ι : Type*} [Fintype ι] (τ : ι → ι → ι → ℂ) (G H : Matrix ι ι ℂ) :
    transform (transform τ G) H = transform τ (G * H) := by
  funext a b d
  simp only [transform, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  simp_rw [sum3_prod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  let e : ι × ι × ι ≃ ι × ι × ι :=
    ⟨fun x => (x.2.2, x.2.1, x.1), fun x => (x.2.2, x.2.1, x.1), fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ fun x => by simp only [e, Equiv.coe_fn_mk]; ring

theorem blk3_mul (GA HA : Matrix (Fin m₁) (Fin m₁) ℂ) (GB HB : Matrix (Fin m₂) (Fin m₂) ℂ)
    (GC HC : Matrix (Fin m₃) (Fin m₃) ℂ) :
    blk3 GA GB GC * blk3 HA HB HC = blk3 (GA * HA) (GB * HB) (GC * HC) := by
  simp only [blk3, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem blk3_mem_unitaryGroup {GA : Matrix (Fin m₁) (Fin m₁) ℂ} {GB : Matrix (Fin m₂) (Fin m₂) ℂ}
    {GC : Matrix (Fin m₃) (Fin m₃) ℂ} (hA : GA ∈ unitaryGroup _ ℂ) (hB : GB ∈ unitaryGroup _ ℂ)
    (hC : GC ∈ unitaryGroup _ ℂ) : blk3 GA GB GC ∈ unitaryGroup (Idx m₁ m₂ m₃) ℂ := by
  rw [mem_unitaryGroup_iff] at *
  simp only [blk3, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← star_eq_conjTranspose, hA, ← star_eq_conjTranspose, hB, ← star_eq_conjTranspose, hC,
    fromBlocks_one, fromBlocks_one]

theorem isUnit_det_blk3 {GA : Matrix (Fin m₁) (Fin m₁) ℂ} {GB : Matrix (Fin m₂) (Fin m₂) ℂ}
    {GC : Matrix (Fin m₃) (Fin m₃) ℂ} (hA : IsUnit GA.det) (hB : IsUnit GB.det)
    (hC : IsUnit GC.det) : IsUnit (blk3 GA GB GC).det := by
  simp only [blk3, det_fromBlocks_zero₂₁, IsUnit.mul_iff]; exact ⟨hA, hB, hC⟩

theorem rank_ctr_smul {ι : Type*} [Fintype ι] (τ : ι → ι → ι → ℂ) {c : ℂ} (hc : c ≠ 0)
    (x : ι → ℂ) : (ctr (c • τ) x).rank = (ctr τ x).rank := by
  have : ctr (c • τ) x = c • ctr τ x := by
    ext v w; simp [ctr, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]

theorem rank_ctr_transform {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → ι → ι → ℂ)
    {G : Matrix ι ι ℂ} (hG : IsUnit G.det) (x : ι → ℂ) :
    (ctr (transform τ G) x).rank = (ctr τ (G *ᵥ x)).rank := by
  rw [ctr_transform, rank_mul_eq_left_of_isUnit_det _ _ hG,
    rank_mul_eq_right_of_isUnit_det _ _ (by rwa [det_transpose])]

theorem even_rank_ctr_tauZ (T : Trio m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    Even (contract (T.tauZ z) x).rank := by
  refine even_rank_of_antisymm _ fun v w => ?_
  simp only [contract, Trio.tauZ, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [altExtend_swap23]; ring

/-! ### the frame of a trio -/

/-- the frame of one list at a point (branch above, below, or on the real axis) -/
def UnitaryFrame.at {m : ℕ} {x y : Fin m → ℝ} (F : UnitaryFrame x y) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  if 0 < z.im then F.Ψp z else if z.im < 0 then F.Ψm z else F.Θ z.re z

theorem UnitaryFrame.isUnit_at {m : ℕ} {x y : Fin m → ℝ} (F : UnitaryFrame x y) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) : IsUnit (F.at z).det := by
  unfold UnitaryFrame.at
  split_ifs with h1 h2
  · exact F.inv_p z h1
  · exact F.inv_m z h2
  · have him : z.im = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hs0 : z.re ≠ 0 := fun h => hz0 (by rw [hz, h]; simp)
    have hs1 : z.re ≠ 1 := fun h => hz1 (by rw [hz, h]; simp)
    refine F.inv_Θ z.re hs0 hs1 z ?_
    rw [hz]; exact mem_ball_self (F.rad_pos _ hs0 hs1)

variable (T : Trio m₁ m₂ m₃)

/-- `F(z)` in the unitary frames -/
def Fz (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e)
    (FC : UnitaryFrame T.C.b T.C.e) (z : ℂ) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
  transform ((z - 1)⁻¹ • T.tauZ z) (blk3 (FA.at z) (FB.at z) (FC.at z))

variable {T}

theorem differentiableAt_transform {ι : Type*} [Fintype ι] {τ : ℂ → ι → ι → ι → ℂ}
    {G : ℂ → Matrix ι ι ℂ} {z : ℂ} (hτ : ∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z)
    (hG : ∀ i j, DifferentiableAt ℂ (fun w => G w i j) z) (a b d : ι) :
    DifferentiableAt ℂ (fun w => transform (τ w) (G w) a b d) z := by
  simp only [transform]
  exact DifferentiableAt.fun_sum fun u _ => DifferentiableAt.fun_sum fun v _ =>
    DifferentiableAt.fun_sum fun x _ =>
      ((((hτ u v x).mul (hG u a)).mul (hG v b)).mul (hG x d))

theorem differentiableAt_tauZ_entry (T : Trio m₁ m₂ m₃) {z : ℂ} (hz : z ≠ 0)
    (p q r : Idx m₁ m₂ m₃) : DifferentiableAt ℂ (fun w => T.tauZ w p q r) z := by
  have h : ∀ K : ℤ, DifferentiableAt ℂ (fun w : ℂ => w ^ K) z := fun K =>
    differentiableAt_id.zpow (Or.inl hz)
  rcases p with i | j | k <;> rcases q with i' | j' | k' <;> rcases r with i'' | j'' | k'' <;>
    simp only [Trio.tauZ, altExtend] <;>
    first | exact differentiableAt_const _ | exact h _ | exact (h _).neg

theorem differentiableAt_blk3 {GA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ}
    {GB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ} {GC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ} {z : ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun w => GA w i j) z)
    (hB : ∀ i j, DifferentiableAt ℂ (fun w => GB w i j) z)
    (hC : ∀ i j, DifferentiableAt ℂ (fun w => GC w i j) z) (i j : Idx m₁ m₂ m₃) :
    DifferentiableAt ℂ (fun w => blk3 (GA w) (GB w) (GC w) i j) z := by
  rcases i with i | j' | k <;> rcases j with i' | j'' | k' <;>
    simp only [blk3, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂] <;>
    first | exact differentiableAt_const _ | exact hA _ _ | exact hB _ _ | exact hC _ _

/-- the covariant in a holomorphic frame is holomorphic -/
theorem differentiableAt_hmap_frame (p : ℕ) {GA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ}
    {GB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ} {GC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ} {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hA : ∀ i j, DifferentiableAt ℂ (fun w => GA w i j) z)
    (hB : ∀ i j, DifferentiableAt ℂ (fun w => GB w i j) z)
    (hC : ∀ i j, DifferentiableAt ℂ (fun w => GC w i j) z) :
    DifferentiableAt ℂ (fun w => hmap p (transform ((w - 1)⁻¹ • T.tauZ w)
      (blk3 (GA w) (GB w) (GC w)))) z := by
  refine differentiableAt_hmap p fun a b d => differentiableAt_transform (fun a b d => ?_)
    (differentiableAt_blk3 hA hB hC) a b d
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - 1)⁻¹) z :=
    ((differentiableAt_id (𝕜 := ℂ) (x := z)).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz1)
  exact h1.mul (differentiableAt_tauZ_entry T hz0 a b d)

theorem UnitaryFrame.Θ_eq {m : ℕ} {x y : Fin m → ℝ} (F : UnitaryFrame x y) {s s' : ℝ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hs0' : s' ≠ 0) (hs1' : s' ≠ 1) {w : ℂ}
    (hw : w ∈ ball (s : ℂ) (F.rad s)) (hw' : w ∈ ball (s' : ℂ) (F.rad s')) :
    F.Θ s w = F.Θ s' w := by
  set U := ball (s : ℂ) (F.rad s) ∩ ball (s' : ℂ) (F.rad s')
  have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUc : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hre : ∀ {c : ℝ} {r : ℝ}, w ∈ ball (c : ℂ) r → ((w.re : ℂ)) ∈ ball (c : ℂ) r := by
    intro c r h
    rw [mem_ball, dist_eq_norm] at h ⊢
    calc ‖(w.re : ℂ) - c‖ = |w.re - c| := by rw [← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
      _ = |(w - c).re| := by simp
      _ ≤ ‖w - c‖ := Complex.abs_re_le_norm _
      _ < r := h
  have hwre : (w.re : ℂ) ∈ U := ⟨hre hw, hre hw'⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hUo _ hwre
  set z₀ : ℂ := (w.re : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I
  have hz₀ : z₀ ∈ U := hδU (by
    rw [mem_ball, dist_eq_norm]
    simp only [z₀, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith)
  have hz₀im : 0 < z₀.im := by simp [z₀, hδ]
  ext i j
  have hf : AnalyticOnNhd ℂ (fun v => F.Θ s v i j) U :=
    ((F.hol_Θ s hs0 hs1 i j).mono Set.inter_subset_left).analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (fun v => F.Θ s' v i j) U :=
    ((F.hol_Θ s' hs0' hs1' i j).mono Set.inter_subset_right).analyticOnNhd hUo
  have hev : (fun v => F.Θ s v i j) =ᶠ[𝓝 z₀] fun v => F.Θ s' v i j := by
    have hupO : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hUo.mem_nhds hz₀, hupO.mem_nhds (show z₀ ∈ {v : ℂ | 0 < v.im} from hz₀im)]
      with v hv hvim
    rw [F.above s hs0 hs1 v hv.1 hvim, F.above s' hs0' hs1' v hv.2 hvim]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc hz₀ hev ⟨hw, hw'⟩

/-- near a real point, the frame is `Θ s` up to a unitary factor -/
theorem UnitaryFrame.at_eq_Θ_mul {m : ℕ} {x y : Fin m → ℝ} (F : UnitaryFrame x y) {s : ℝ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) {w : ℂ} (hw : w ∈ ball (s : ℂ) (F.rad s)) :
    ∃ U ∈ unitaryGroup (Fin m) ℂ, F.at w = F.Θ s w * U := by
  obtain ⟨M, hM, hMb⟩ := F.below s hs0 hs1
  unfold UnitaryFrame.at
  split_ifs with h1 h2
  · exact ⟨1, one_mem _, by rw [F.above s hs0 hs1 w hw h1, Matrix.mul_one]⟩
  · refine ⟨star M, Unitary.star_mem hM, ?_⟩
    rw [hMb w hw h2, Matrix.mul_assoc, mem_unitaryGroup_iff.mp hM, Matrix.mul_one]
  · have him : w.im = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    have hwr : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hbd := F.rad_le s hs0 hs1
    have hdist : |w.re - s| < F.rad s := by
      have h1 : ‖w - (s : ℂ)‖ < F.rad s := by rwa [Metric.mem_ball, dist_eq_norm] at hw
      have h2 : |(w - (s : ℂ)).re| ≤ ‖w - (s : ℂ)‖ := Complex.abs_re_le_norm _
      simp only [Complex.sub_re, Complex.ofReal_re] at h2
      linarith
    have hr0 : w.re ≠ 0 := by
      intro h; rw [h, zero_sub, abs_neg] at hdist; linarith [hbd.1]
    have hr1 : w.re ≠ 1 := by
      intro h; rw [h, abs_sub_comm] at hdist; linarith [hbd.2]
    refine ⟨1, one_mem _, ?_⟩
    rw [Matrix.mul_one]
    refine F.Θ_eq hr0 hr1 hs0 hs1 ?_ hw
    have hd : dist w (w.re : ℂ) = 0 := dist_eq_zero.mpr hwr
    rw [Metric.mem_ball, hd]
    exact F.rad_pos _ hr0 hr1

theorem locallyNormHol_g (p : ℕ) (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e)
    (FC : UnitaryFrame T.C.b T.C.e) :
    LocallyNormHol C(Kset (Idx m₁ m₂ m₃) p, ℂ) (fun z => Gcov p (Fz T FA FB FC z)) {0, 1}ᶜ := by
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  obtain ⟨hz0, hz1⟩ := hz
  have hne : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ w ≠ 1 :=
    (isOpen_ne.inter isOpen_ne).mem_nhds ⟨hz0, hz1⟩
  rcases lt_trichotomy 0 z.im with hpos | hzero | hneg
  · have hupO : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
    have hup := hupO.mem_nhds (show z ∈ {v : ℂ | 0 < v.im} from hpos)
    refine ⟨fun w => hmap p (transform ((w - 1)⁻¹ • T.tauZ w)
      (blk3 (FA.Ψp w) (FB.Ψp w) (FC.Ψp w))), ?_, ?_⟩
    · filter_upwards [hup, hne] with w hw hw01
      have ho := hupO.mem_nhds hw
      exact differentiableAt_hmap_frame p hw01.1 hw01.2
        (fun i j => (FA.hol_p i j).differentiableAt ho)
        (fun i j => (FB.hol_p i j).differentiableAt ho)
        (fun i j => (FC.hol_p i j).differentiableAt ho)
    · filter_upwards [hup] with w hw
      have hw' : 0 < w.im := hw
      simp only [Fz, UnitaryFrame.at, if_pos hw']
      rfl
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
    refine ⟨fun w => hmap p (transform ((w - 1)⁻¹ • T.tauZ w)
      (blk3 (FA.Θ s w) (FB.Θ s w) (FC.Θ s w))), ?_, ?_⟩
    · filter_upwards [hball, hne] with w hw hw01
      exact differentiableAt_hmap_frame p hw01.1 hw01.2
        (fun i j => (FA.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (hballA hw)))
        (fun i j => (FB.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (hballB hw)))
        (fun i j => (FC.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (hballC hw)))
    · filter_upwards [hball] with w hw
      obtain ⟨UA, hUA, hA⟩ := FA.at_eq_Θ_mul hs0 hs1 (hballA hw)
      obtain ⟨UB, hUB, hB⟩ := FB.at_eq_Θ_mul hs0 hs1 (hballB hw)
      obtain ⟨UC, hUC, hC⟩ := FC.at_eq_Θ_mul hs0 hs1 (hballC hw)
      show Gcov p (transform _ (blk3 (FA.at w) (FB.at w) (FC.at w))) = _
      rw [hA, hB, hC, ← blk3_mul, ← transform_transform,
        Gcov_transform_unitary _ _ (blk3_mem_unitaryGroup hUA hUB hUC)]
      rfl
  · have hdnO : IsOpen {v : ℂ | v.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hdn := hdnO.mem_nhds (show z ∈ {v : ℂ | v.im < 0} from hneg)
    refine ⟨fun w => hmap p (transform ((w - 1)⁻¹ • T.tauZ w)
      (blk3 (FA.Ψm w) (FB.Ψm w) (FC.Ψm w))), ?_, ?_⟩
    · filter_upwards [hdn, hne] with w hw hw01
      have ho := hdnO.mem_nhds hw
      exact differentiableAt_hmap_frame p hw01.1 hw01.2
        (fun i j => (FA.hol_m i j).differentiableAt ho)
        (fun i j => (FB.hol_m i j).differentiableAt ho)
        (fun i j => (FC.hol_m i j).differentiableAt ho)
    · filter_upwards [hdn] with w hw
      have hw' : w.im < 0 := hw
      have hw'' : ¬ 0 < w.im := by linarith
      simp only [Fz, UnitaryFrame.at, if_neg hw'', if_pos hw']
      rfl

/-! ### boundedness at `0` and `∞` by weights -/

theorem norm_transform_le {ι : Type*} [Fintype ι] (τ : ι → ι → ι → ℂ) (G : Matrix ι ι ℂ)
    (wt : ι → ℝ) (r Kτ KG : ℝ) (hKG : 0 ≤ KG)
    (hτ : ∀ u v x, ‖τ u v x‖ ≤ Kτ * Real.exp (-r * (wt u + wt v + wt x)))
    (hG : ∀ u a, ‖G u a‖ ≤ KG * Real.exp (r * wt u)) (a b d : ι) :
    ‖transform τ G a b d‖ ≤ (Fintype.card ι : ℝ) ^ 3 * (Kτ * KG ^ 3) := by
  simp only [transform]
  have hterm : ∀ u v x, ‖τ u v x * G u a * G v b * G x d‖ ≤ Kτ * KG ^ 3 := by
    intro u v x
    rw [norm_mul, norm_mul, norm_mul]
    have hKτ : 0 ≤ Kτ * Real.exp (-r * (wt u + wt v + wt x)) := (norm_nonneg _).trans (hτ u v x)
    calc ‖τ u v x‖ * ‖G u a‖ * ‖G v b‖ * ‖G x d‖
        ≤ (Kτ * Real.exp (-r * (wt u + wt v + wt x))) * (KG * Real.exp (r * wt u)) *
            (KG * Real.exp (r * wt v)) * (KG * Real.exp (r * wt x)) := by
          gcongr
          · exact hτ u v x
          · exact hG u a
          · exact hG v b
          · exact hG x d
      _ = Kτ * KG ^ 3 * (Real.exp (-r * (wt u + wt v + wt x)) * Real.exp (r * wt u) *
            Real.exp (r * wt v) * Real.exp (r * wt x)) := by ring
      _ = Kτ * KG ^ 3 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          rw [show -r * (wt u + wt v + wt x) + r * wt u + r * wt v + r * wt x = 0 by ring,
            Real.exp_zero, mul_one]
  calc ‖∑ u, ∑ v, ∑ x, τ u v x * G u a * G v b * G x d‖
      ≤ ∑ u, ∑ v, ∑ x, ‖τ u v x * G u a * G v b * G x d‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun v _ => norm_sum_le _ _))
    _ ≤ ∑ _u : ι, ∑ _v : ι, ∑ _x : ι, Kτ * KG ^ 3 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          Finset.sum_le_sum fun x _ => hterm u v x
    _ = (Fintype.card ι : ℝ) ^ 3 * (Kτ * KG ^ 3) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- start weights -/
def sW (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℝ := Sum.elim T.A.b (Sum.elim T.B.b T.C.b)

/-- end weights -/
def eW (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℝ := Sum.elim T.A.e (Sum.elim T.B.e T.C.e)

theorem norm_tauZ_exp_le (T : Trio m₁ m₂ m₃) (wt : Idx m₁ m₂ m₃ → ℝ) (w : ℂ) (r : ℝ)
    (hkey : ∀ i j k, ‖Complex.exp w ^ (-(T.K i j k))‖ ≤
      Real.exp (-r * (wt (Sum.inl i) + wt (Sum.inr (Sum.inl j)) + wt (Sum.inr (Sum.inr k)))))
    (u v x : Idx m₁ m₂ m₃) :
    ‖T.tauZ (Complex.exp w) u v x‖ ≤ Real.exp (-r * (wt u + wt v + wt x)) := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases x with i'' | j'' | k'' <;>
    simp only [Trio.tauZ, altExtend, norm_neg, norm_zero] <;>
    first
    | exact (Real.exp_pos _).le
    | (convert hkey _ _ _ using 3 <;> ring)

theorem norm_exp_zpow_neg (w : ℂ) (K : ℤ) : ‖Complex.exp w ^ (-K)‖ = Real.exp (-(K : ℝ) * w.re) := by
  rw [norm_zpow, Complex.norm_exp,
    show -(K : ℝ) * w.re = w.re * ((-K : ℤ) : ℝ) by push_cast; ring, Real.exp_mul,
    Real.rpow_intCast]

theorem start_le (X : ArcList m) (i α : Fin m) : X.b i ≤ X.b α + if α < i then 1 else 0 := by
  split_ifs with h
  · linarith [X.pos i, X.wrap α i]
  · rcases (not_lt.mp h).lt_or_eq with h' | rfl
    · linarith [X.pos i, X.ordered i α h']
    · linarith

theorem end_ge (X : ArcList m) (i α : Fin m) : X.e α - (if i < α then 1 else 0) ≤ X.e i := by
  split_ifs with h
  · linarith [X.pos i, X.wrap i α]
  · rcases (not_lt.mp h).lt_or_eq with h' | rfl
    · linarith [X.pos i, X.ordered α i h']
    · linarith

theorem norm_blk3_le {GA : Matrix (Fin m₁) (Fin m₁) ℂ} {GB : Matrix (Fin m₂) (Fin m₂) ℂ}
    {GC : Matrix (Fin m₃) (Fin m₃) ℂ} (wt : Idx m₁ m₂ m₃ → ℝ) (r K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ i α, ‖GA i α‖ ≤ K * Real.exp (r * wt (Sum.inl i)))
    (hB : ∀ i α, ‖GB i α‖ ≤ K * Real.exp (r * wt (Sum.inr (Sum.inl i))))
    (hC : ∀ i α, ‖GC i α‖ ≤ K * Real.exp (r * wt (Sum.inr (Sum.inr i)))) (u a : Idx m₁ m₂ m₃) :
    ‖blk3 GA GB GC u a‖ ≤ K * Real.exp (r * wt u) := by
  have h0 : ∀ v : Idx m₁ m₂ m₃, (0 : ℝ) ≤ K * Real.exp (r * wt v) :=
    fun v => mul_nonneg hK (Real.exp_pos _).le
  rcases u with i | j | k <;> rcases a with i' | j' | k'
  · exact hA i i'
  · simpa [blk3] using h0 (Sum.inl i)
  · simpa [blk3] using h0 (Sum.inl i)
  · simpa [blk3] using h0 (Sum.inr (Sum.inl j))
  · exact hB j j'
  · simpa [blk3] using h0 (Sum.inr (Sum.inl j))
  · simpa [blk3] using h0 (Sum.inr (Sum.inr k))
  · simpa [blk3] using h0 (Sum.inr (Sum.inr k))
  · exact hC k k'

theorem Gcov_Fz_at_zero (p : ℕ) (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e)
    (FC : UnitaryFrame T.C.b T.C.e) {w : ℂ} (hA : w.re < FA.c0) (hB : w.re < FB.c0)
    (hC : w.re < FC.c0) :
    Gcov p (Fz T FA FB FC (Complex.exp w)) =
      Gcov p (transform ((Complex.exp w - 1)⁻¹ • T.tauZ (Complex.exp w))
        (blk3 (FA.Fr0 w * FA.C0) (FB.Fr0 w * FB.C0) (FC.Fr0 w * FC.C0))) := by
  obtain ⟨MA, hMA, hA'⟩ := FA.at0 w hA
  obtain ⟨MB, hMB, hB'⟩ := FB.at0 w hB
  obtain ⟨MC, hMC, hC'⟩ := FC.at0 w hC
  simp only [Fz, UnitaryFrame.at]
  rw [hA', hB', hC', ← blk3_mul, ← transform_transform,
    Gcov_transform_unitary _ _ (blk3_mem_unitaryGroup hMA hMB hMC)]

theorem Gcov_Fz_at_infty (p : ℕ) (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e)
    (FC : UnitaryFrame T.C.b T.C.e) {w : ℂ} (hA : FA.cI < w.re) (hB : FB.cI < w.re)
    (hC : FC.cI < w.re) :
    Gcov p (Fz T FA FB FC (Complex.exp w)) =
      Gcov p (transform ((Complex.exp w - 1)⁻¹ • T.tauZ (Complex.exp w))
        (blk3 (FA.FrI w * FA.CI) (FB.FrI w * FB.CI) (FC.FrI w * FC.CI))) := by
  obtain ⟨MA, hMA, hA'⟩ := FA.atI w hA
  obtain ⟨MB, hMB, hB'⟩ := FB.atI w hB
  obtain ⟨MC, hMC, hC'⟩ := FC.atI w hC
  simp only [Fz, UnitaryFrame.at]
  rw [hA', hB', hC', ← blk3_mul, ← transform_transform,
    Gcov_transform_unitary _ _ (blk3_mem_unitaryGroup hMA hMB hMC)]

theorem differentiableAt_mul_const {m : ℕ} {Fr : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (C : Matrix (Fin m) (Fin m) ℂ) {w : ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun v => Fr v i j) w)
    (i j : Fin m) : DifferentiableAt ℂ (fun v => (Fr v * C) i j) w := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (h i k).mul_const _

theorem differentiableAt_hmap_log (p : ℕ) {GA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ}
    {GB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ} {GC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ} {w : ℂ}
    (hw1 : Complex.exp w ≠ 1)
    (hA : ∀ i j, DifferentiableAt ℂ (fun v => GA v i j) w)
    (hB : ∀ i j, DifferentiableAt ℂ (fun v => GB v i j) w)
    (hC : ∀ i j, DifferentiableAt ℂ (fun v => GC v i j) w) :
    DifferentiableAt ℂ (fun v => hmap p (transform ((Complex.exp v - 1)⁻¹ • T.tauZ (Complex.exp v))
      (blk3 (GA v) (GB v) (GC v)))) w := by
  refine differentiableAt_hmap p fun a b d => differentiableAt_transform (fun a b d => ?_)
    (differentiableAt_blk3 hA hB hC) a b d
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : DifferentiableAt ℂ (fun v : ℂ => (Complex.exp v - 1)⁻¹) w :=
    ((Complex.differentiableAt_exp (x := w)).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hw1)
  have h2 : DifferentiableAt ℂ (fun v => T.tauZ (Complex.exp v) a b d) w :=
    (differentiableAt_tauZ_entry T (Complex.exp_ne_zero w) a b d).comp w
      Complex.differentiableAt_exp
  exact h1.mul h2

theorem logBoundedAtZero_g (p : ℕ) (hav : T.LiftAvoid) (FA : UnitaryFrame T.A.b T.A.e)
    (FB : UnitaryFrame T.B.b T.B.e) (FC : UnitaryFrame T.C.b T.C.e) :
    LogBoundedAtZero C(Kset (Idx m₁ m₂ m₃) p, ℂ) (fun z => Gcov p (Fz T FA FB FC z)) := by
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
  refine ⟨c, fun w => hmap p (transform ((Complex.exp w - 1)⁻¹ • T.tauZ (Complex.exp w))
    (blk3 (FA.Fr0 w * FA.C0) (FB.Fr0 w * FB.C0) (FC.Fr0 w * FC.C0))), ?_, ?_, ?_⟩
  · intro w hw
    have hw' : w.re < c := hw
    have ho : ∀ c' : ℝ, c ≤ c' → {v : ℂ | v.re < c'} ∈ 𝓝 w := fun c' hc' =>
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show w ∈ {v : ℂ | v.re < c'} from lt_of_lt_of_le hw' hc')
    refine (differentiableAt_hmap_log p (hne1 w hw')
      (differentiableAt_mul_const _ fun i j => (FA.hol_Fr0 i j).differentiableAt (ho _ hcA))
      (differentiableAt_mul_const _ fun i j => (FB.hol_Fr0 i j).differentiableAt (ho _ hcB))
      (differentiableAt_mul_const _ fun i j => (FC.hol_Fr0 i j).differentiableAt (ho _ hcC)))
      |>.differentiableWithinAt
  · intro w hw
    exact Gcov_Fz_at_zero p FA FB FC (hw.trans_le hcA) (hw.trans_le hcB) (hw.trans_le hcC)
  · -- boundedness
    obtain ⟨KA, hKA⟩ := FA.growth0
    obtain ⟨KB, hKB⟩ := FB.growth0
    obtain ⟨KC, hKC⟩ := FC.growth0
    set K := max (max KA (max KB KC)) 0
    have hK0 : 0 ≤ K := le_max_right _ _
    obtain ⟨cT, hcT, htr⟩ := exists_Gcov_transform_le p (blk3 FA.C0 FB.C0 FC.C0)
    obtain ⟨ce, hce, hent⟩ := Gcov_le_of_entries (ι := Idx m₁ m₂ m₃) p
    set β := (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (2 * K ^ 3)
    refine ⟨cT * (ce * β ^ p), ?_⟩
    rintro _ ⟨z, ⟨hz0, hzc⟩, rfl⟩
    set w := Complex.log z
    have hzw : Complex.exp w = z := Complex.exp_log hz0
    have hwre : w.re < c := by
      rw [Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz0)]; exact hzc
    have hre0 : w.re ≤ 0 := by linarith
    show Gcov p (Fz T FA FB FC z) ≤ _
    rw [← hzw, Gcov_Fz_at_zero p FA FB FC (hwre.trans_le hcA) (hwre.trans_le hcB)
      (hwre.trans_le hcC)]
    have hblk : blk3 (FA.Fr0 w * FA.C0) (FB.Fr0 w * FB.C0) (FC.Fr0 w * FC.C0) =
        blk3 (FA.Fr0 w) (FB.Fr0 w) (FC.Fr0 w) * blk3 FA.C0 FB.C0 FC.C0 := (blk3_mul _ _ _ _ _ _).symm
    rw [hblk, ← transform_transform]
    refine (htr _).trans (mul_le_mul_of_nonneg_left ?_ hcT)
    refine hent _ β (by positivity) (norm_transform_le _ _ (sW T) w.re 2 K hK0 ?_ ?_)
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

theorem logBoundedAtInfty_g (p : ℕ) (hav : T.LiftAvoid) (FA : UnitaryFrame T.A.b T.A.e)
    (FB : UnitaryFrame T.B.b T.B.e) (FC : UnitaryFrame T.C.b T.C.e) :
    LogBoundedAtInfty C(Kset (Idx m₁ m₂ m₃) p, ℂ) (fun z => Gcov p (Fz T FA FB FC z)) := by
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
  refine ⟨c, fun w => hmap p (transform ((Complex.exp w - 1)⁻¹ • T.tauZ (Complex.exp w))
    (blk3 (FA.FrI w * FA.CI) (FB.FrI w * FB.CI) (FC.FrI w * FC.CI))), ?_, ?_, ?_⟩
  · intro w hw
    have hw' : c < w.re := hw
    have ho : ∀ c' : ℝ, c' ≤ c → {v : ℂ | c' < v.re} ∈ 𝓝 w := fun c' hc' =>
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show w ∈ {v : ℂ | c' < v.re} from lt_of_le_of_lt hc' hw')
    refine (differentiableAt_hmap_log p (hne1 w hw')
      (differentiableAt_mul_const _ fun i j => (FA.hol_FrI i j).differentiableAt (ho _ hcA))
      (differentiableAt_mul_const _ fun i j => (FB.hol_FrI i j).differentiableAt (ho _ hcB))
      (differentiableAt_mul_const _ fun i j => (FC.hol_FrI i j).differentiableAt (ho _ hcC)))
      |>.differentiableWithinAt
  · intro w hw
    exact Gcov_Fz_at_infty p FA FB FC (hcA.trans_lt hw) (hcB.trans_lt hw) (hcC.trans_lt hw)
  · obtain ⟨KA, hKA⟩ := FA.growthI
    obtain ⟨KB, hKB⟩ := FB.growthI
    obtain ⟨KC, hKC⟩ := FC.growthI
    set K := max (max KA (max KB KC)) 0
    have hK0 : 0 ≤ K := le_max_right _ _
    obtain ⟨cT, hcT, htr⟩ := exists_Gcov_transform_le p (blk3 FA.CI FB.CI FC.CI)
    obtain ⟨ce, hce, hent⟩ := Gcov_le_of_entries (ι := Idx m₁ m₂ m₃) p
    set β := (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (2 * K ^ 3)
    refine ⟨cT * (ce * β ^ p), ?_⟩
    rintro _ ⟨z, hzc, rfl⟩
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos c).trans hzc)
    set w := Complex.log z
    have hzw : Complex.exp w = z := Complex.exp_log hz0
    have hwre : c < w.re := by
      rw [Complex.log_re, Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hz0)]; exact hzc
    have hre0 : 0 ≤ w.re := by linarith
    show Gcov p (Fz T FA FB FC z) ≤ _
    rw [← hzw, Gcov_Fz_at_infty p FA FB FC (hcA.trans_lt hwre) (hcB.trans_lt hwre)
      (hcC.trans_lt hwre)]
    have hblk : blk3 (FA.FrI w * FA.CI) (FB.FrI w * FB.CI) (FC.FrI w * FC.CI) =
        blk3 (FA.FrI w) (FB.FrI w) (FC.FrI w) * blk3 FA.CI FB.CI FC.CI := (blk3_mul _ _ _ _ _ _).symm
    rw [hblk, ← transform_transform]
    refine (htr _).trans (mul_le_mul_of_nonneg_left ?_ hcT)
    refine hent _ β (by positivity) (norm_transform_le _ _ (eW T) w.re 2 K hK0 ?_ ?_)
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


theorem norm_Jform_le (p q r : Idx m₁ m₂ m₃) : ‖(Jform (F := ℂ)) p q r‖ ≤ 1 := by
  rcases p with i | j | k <;> rcases q with i' | j' | k' <;> rcases r with i'' | j'' | k'' <;>
    simp [Jform, altExtend]

/-- the transformed form in the frame at `1 + e^w` reduces to the local frame `W e^{wB}` -/
theorem Gcov_Fz_at_one (p : ℕ) (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e)
    (FC : UnitaryFrame T.C.b T.C.e) {w : ℂ} (hA : w.re < FA.c1) (hB : w.re < FB.c1)
    (hC : w.re < FC.c1) :
    Gcov p (Fz T FA FB FC (1 + Complex.exp w)) =
      Gcov p (transform (transform ((Complex.exp w)⁻¹ • T.tauZ (1 + Complex.exp w))
        (blk3 (FA.W1 (Complex.exp w) * expB T.A.b T.A.e w)
          (FB.W1 (Complex.exp w) * expB T.B.b T.B.e w)
          (FC.W1 (Complex.exp w) * expB T.C.b T.C.e w))) (blk3 FA.C1 FB.C1 FC.C1)) := by
  obtain ⟨MA, hMA, hA'⟩ := FA.at1 w hA
  obtain ⟨MB, hMB, hB'⟩ := FB.at1 w hB
  obtain ⟨MC, hMC, hC'⟩ := FC.at1 w hC
  have e1 : (1 + Complex.exp w - 1) = Complex.exp w := by ring
  simp only [Fz, UnitaryFrame.at, e1]
  rw [hA', hB', hC', ← blk3_mul, ← blk3_mul, ← transform_transform, ← transform_transform,
    Gcov_transform_unitary _ _ (blk3_mem_unitaryGroup hMA hMB hMC)]

theorem tendsto_g_one {a : ℝ} (hA : T.A.mass = a) (hB : T.B.mass = a) (hC : T.C.mass = a)
    (ha : 1 / 4 < a) (ha3 : a ≤ 1 / 3) (FA : UnitaryFrame T.A.b T.A.e)
    (FB : UnitaryFrame T.B.b T.B.e) (FC : UnitaryFrame T.C.b T.C.e) (k₂ : ℕ)
    (hk : ∀ x, (ctr (SD T) x).rank ≤ k₂) :
    Tendsto (fun z => Gcov (k₂ + 4) (Fz T FA FB FC z)) (𝓝[≠] 1) (𝓝 0) := by
  set p := k₂ + 4
  set ε : ℝ := 1 - 3 * a
  have hε : 0 ≤ ε := by simp only [ε]; linarith
  have hae : 0 < a - ε := by simp only [ε]; linarith
  have ha0 : 0 < a := by linarith
  -- the expansion (4)
  set c₁ := min FA.c1 (min FB.c1 FC.c1)
  obtain ⟨KA, hKA⟩ := FA.W1_lip
  obtain ⟨KB, hKB⟩ := FB.W1_lip
  obtain ⟨KC, hKC⟩ := FC.W1_lip
  set K₁ := max KA (max KB KC)
  have hc₁ : Real.exp c₁ ≤ Real.exp FA.c1 ∧ Real.exp c₁ ≤ Real.exp FB.c1 ∧
      Real.exp c₁ ≤ Real.exp FC.c1 :=
    ⟨Real.exp_le_exp.mpr (min_le_left _ _),
      Real.exp_le_exp.mpr ((min_le_right _ _).trans (min_le_left _ _)),
      Real.exp_le_exp.mpr ((min_le_right _ _).trans (min_le_right _ _))⟩
  have lipA : ∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j,
      ‖FA.W1 t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖ := fun t ht i j =>
    (hKA t (ht.trans_le hc₁.1) i j).trans (by gcongr; exact le_max_left _ _)
  have lipB : ∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j,
      ‖FB.W1 t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖ := fun t ht i j =>
    (hKB t (ht.trans_le hc₁.2.1) i j).trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  have lipC : ∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j,
      ‖FC.W1 t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖ := fun t ht i j =>
    (hKC t (ht.trans_le hc₁.2.2) i j).trans (by
      gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨c, K, hcc₁, hc0, hexp⟩ := expansion_at_one T hA hB hC ha0 (by linarith)
    FA.W1 FB.W1 FC.W1 lipA lipB lipC
  -- constants
  set μ : ℝ := ∑ p, ∑ q, ∑ r, ‖SD T p q r‖
  have hμ : ∀ p q r, ‖SD T p q r‖ ≤ μ := fun p q r =>
    (Finset.single_le_sum (f := fun r => ‖SD T p q r‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ r)).trans ((Finset.single_le_sum (f := fun q => ∑ r, ‖SD T p q r‖)
        (fun _ _ => by positivity) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun p => ∑ q, ∑ r, ‖SD T p q r‖)
        (fun _ _ => by positivity) (Finset.mem_univ p)))
  obtain ⟨Cs, ρ₀, hCs, hρ₀, hsplit⟩ := exists_Gcov_le_split (ι := Idx m₁ m₂ m₃) p μ
  obtain ⟨cT, hcT, htr⟩ := exists_Gcov_transform_le p (blk3 FA.C1 FB.C1 FC.C1)
  set K' := max K 1
  set c₂ := min c (Real.log (ρ₀ / K') / a)
  have hc₂ : c₂ ≤ c := min_le_left _ _
  -- the bound in terms of `w`
  have hbound : ∀ w : ℂ, w.re < c₂ → Gcov p (Fz T FA FB FC (1 + Complex.exp w)) ≤
      cT * Cs * K' ^ 2 * 4 * Real.exp (2 * (a - ε) * w.re) := by
    intro w hw
    have hwc : w.re < c := hw.trans_le hc₂
    have hwA : w.re < FA.c1 := hwc.trans_le (hcc₁.trans (min_le_left _ _))
    have hwB : w.re < FB.c1 :=
      hwc.trans_le (hcc₁.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hwC : w.re < FC.c1 :=
      hwc.trans_le (hcc₁.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Gcov_Fz_at_one p FA FB FC hwA hwB hwC]
    set FL := transform ((Complex.exp w)⁻¹ • T.tauZ (1 + Complex.exp w))
        (blk3 (FA.W1 (Complex.exp w) * expB T.A.b T.A.e w)
          (FB.W1 (Complex.exp w) * expB T.B.b T.B.e w)
          (FC.W1 (Complex.exp w) * expB T.C.b T.C.e w))
    set N : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
      fun p q r => Complex.exp (-((1 - 3 * a : ℝ) : ℂ) * w) * Jform p q r
    set R : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
      fun p q r => FL p q r - (N p q r + SD T p q r)
    have hFL : FL = fun p q r => SD T p q r + R p q r + N p q r := by
      funext p q r; simp only [R]; ring
    set ρ := K' * Real.exp (a * w.re)
    set ν := Real.exp (-ε * w.re)
    have hR : ∀ p q r, ‖R p q r‖ ≤ ρ := fun p q r =>
      (hexp w hwc p q r).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hN : ∀ p q r, ‖N p q r‖ ≤ ν := by
      intro p q r
      simp only [N, norm_mul, Complex.norm_exp]
      have : (-((1 - 3 * a : ℝ) : ℂ) * w).re = -ε * w.re := by simp [ε]
      rw [this]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_Jform_le p q r)
    have hρ : ρ ≤ ρ₀ := by
      have h1 : a * w.re ≤ Real.log (ρ₀ / K') := by
        have := hw.le.trans (min_le_right _ _)
        rw [le_div_iff₀ ha0] at this; linarith
      have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
      calc ρ = K' * Real.exp (a * w.re) := rfl
        _ ≤ K' * (ρ₀ / K') := by
            gcongr; exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (by positivity))
        _ = ρ₀ := by field_simp
    have hrN : ∀ x, (ctr N x).rank ≤ 2 := by
      intro x
      have : N = Complex.exp (-((1 - 3 * a : ℝ) : ℂ) * w) • Jform := by
        funext p q r; simp [N]
      rw [this, rank_ctr_smul _ (Complex.exp_ne_zero _)]
      exact rank_ctr_Jform_le_two x
    have hsp := hsplit (SD T) R N ρ ν (fun x => by have := hk x; omega) hrN hμ
      (by positivity) hρ hR (Real.exp_pos _).le hN
    rw [← hFL] at hsp
    have hν : 1 + ν ≤ 2 * ν := by
      have : 1 ≤ ν := Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (by linarith [hw.trans_le hc₂, hc0]))
      linarith
    calc Gcov p (transform FL (blk3 FA.C1 FB.C1 FC.C1)) ≤ cT * Gcov p FL := htr FL
      _ ≤ cT * (Cs * ρ ^ 2 * (1 + ν) ^ 2) := by gcongr
      _ ≤ cT * (Cs * ρ ^ 2 * (2 * ν) ^ 2) := by
          gcongr
      _ = cT * Cs * K' ^ 2 * 4 * (Real.exp (a * w.re) ^ 2 * ν ^ 2) := by ring
      _ = cT * Cs * K' ^ 2 * 4 * Real.exp (2 * (a - ε) * w.re) := by
          congr 1
          simp only [ν, ← Real.exp_natCast_mul, ← Real.exp_add]
          ring_nf
  -- translate to `z`
  have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), Gcov p (Fz T FA FB FC z) ≤
      cT * Cs * K' ^ 2 * 4 * ‖z - 1‖ ^ (2 * (a - ε)) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (Real.exp_pos c₂)] with z hz hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    set w := Complex.log (z - 1)
    have hzw : z = 1 + Complex.exp w := by rw [Complex.exp_log hz1']; ring
    have hwre : w.re = Real.log ‖z - 1‖ := Complex.log_re _
    have hw : w.re < c₂ := by
      rw [hwre, Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz1')]
      rwa [Metric.mem_ball, dist_eq_norm] at hz
    have := hbound w hw
    rw [← hzw] at this
    refine this.trans_eq ?_
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz1'), ← hwre]
    ring_nf
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) hev ?_
  have hcont : Tendsto (fun z : ℂ => ‖z - 1‖ ^ (2 * (a - ε))) (𝓝 1) (𝓝 0) := by
    have h0 : (0 : ℝ) = ‖(1 : ℂ) - 1‖ ^ (2 * (a - ε)) := by
      rw [sub_self, norm_zero, Real.zero_rpow (by linarith)]
    rw [h0]
    exact ((Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).tendsto.comp
      ((continuous_id.sub continuous_const).norm.tendsto 1))
  simpa using (hcont.const_mul (cT * Cs * K' ^ 2 * 4)).mono_left nhdsWithin_le_nhds

end Fuchs
