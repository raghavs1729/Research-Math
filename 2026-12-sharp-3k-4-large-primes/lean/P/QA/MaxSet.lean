import P.QA.AtOne
import P.QA.JointMono

/-!
# QA/MaxSet — the unitary test at one quarter from simultaneous rotations (Q5, Q9; w3-rank.tex
`prop:w3-covariant`, `thm:w3-rank`)

The source shows that the bounded covariant `P(F_u)` is one vector `C` with `ρ(g) C = C`, for a norm that is
strictly convex. Here the sup norm `Fuchs.Gcov` over the compact set `Kset` of unit triples is kept, and strict
convexity is replaced by the set where the sup is attained:

* `g(z) = Gcov p (F(z))` is a constant `C` (`Fuchs.exists_const_of_punctures`);
* on the upper half-plane let `N` be the set of `k ∈ Kset` where `|P(F_u(z))(k)| = C`; by the maximum principle for
  each scalar function `z ↦ P(F_u(z))(k)` it does not depend on `z` (`norm_eq_of_attained`), and it is not empty;
* continuation across the three intervals of the real axis shows that `N` is stable under the monodromy
  (`attained_cross`), hence under its closure `G` (`stable_closure`);
* if every vector `x` can be rotated by some `g ∈ G` to one with `⟨s_i, (g x)_i⟩ = 0` for the three lists, then `N`
  contains a point where the limit at `z → 1` is zero (`tendsto_minor_zero'`), so `C = 0` (`Gcov_eq_zero`).
-/

open Matrix Metric Circle Filter Topology Set
open CirclePlan.Poly (closureUV)

noncomputable section

namespace Fuchs

section abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- triples -/
abbrev Tri (ι : Type*) (p : ℕ) := (ι → ℂ) × (Fin p → ι → ℂ) × (Fin p → ι → ℂ)

/-- the action of a matrix on triples -/
def act (M : Matrix ι ι ℂ) (k : Tri ι p) : Tri ι p :=
  (M *ᵥ k.1, fun i => M *ᵥ k.2.1 i, fun j => M *ᵥ k.2.2 j)

/-- the minor of a form at a triple -/
def mval (τ : ι → ι → ι → ℂ) (k : Tri ι p) : ℂ := (compress τ k.1 k.2.1 k.2.2).det

theorem hmap_apply (τ : ι → ι → ι → ℂ) (k : Kset ι p) : hmap p τ k = mval τ k.1 := rfl

theorem mval_transform (τ : ι → ι → ι → ℂ) (M : Matrix ι ι ℂ) (k : Tri ι p) :
    mval (transform τ M) k = mval τ (act M k) := by
  simp only [mval, act, compress_transform]

theorem act_mul (M N : Matrix ι ι ℂ) (k : Tri ι p) : act (M * N) k = act M (act N k) := by
  simp only [act, mulVec_mulVec]

theorem act_one (k : Tri ι p) : act (1 : Matrix ι ι ℂ) k = k := by simp [act]

theorem act_mem {M : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) {k : Tri ι p} (hk : k ∈ Kset ι p) :
    act M k ∈ Kset ι p := mapK_mem hM hk

theorem continuous_act (k : Tri ι p) : Continuous fun M : Matrix ι ι ℂ => act M k := by
  unfold act
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact continuous_id.matrix_mulVec continuous_const
  · exact continuous_pi fun i => continuous_id.matrix_mulVec continuous_const
  · exact continuous_pi fun i => continuous_id.matrix_mulVec continuous_const

/-- **the point where the norm is attained does not move** -/
theorem norm_eq_of_attained {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {τ : ℂ → ι → ι → ι → ℂ} (hd : ∀ z ∈ U, DifferentiableAt ℂ (fun z => hmap p (τ z)) z) {C : ℝ}
    (hC : ∀ z ∈ U, Gcov p (τ z) = C) {k : Tri ι p} (hk : k ∈ Kset ι p) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h0 : ‖mval (τ z₀) k‖ = C) : ∀ z ∈ U, ‖mval (τ z) k‖ = C := by
  have hd' : DifferentiableOn ℂ (fun z => mval (τ z) k) U := fun z hz => by
    have h := (ContinuousMap.evalCLM ℂ (⟨k, hk⟩ : Kset ι p)).differentiableAt.comp z (hd z hz)
    exact h.differentiableWithinAt
  have hmax : IsMaxOn (norm ∘ fun z => mval (τ z) k) U z₀ := fun z hz => by
    show ‖mval (τ z) k‖ ≤ ‖mval (τ z₀) k‖
    rw [h0, ← hC z hz]
    exact (hmap p (τ z)).norm_coe_le_norm ⟨k, hk⟩
  intro z hz
  have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hUo hd' hz₀ hmax hz
  rw [← h0]; exact congrArg norm this

/-- a set of triples given by a condition on the minor of one form -/
def Nset (p : ℕ) (τ : ι → ι → ι → ℂ) (C : ℝ) : Set (Tri ι p) := {k | k ∈ Kset ι p ∧ ‖mval τ k‖ = C}

theorem isClosed_Nset (τ : ι → ι → ι → ℂ) (C : ℝ) : IsClosed (Nset p τ C) := by
  have h : Continuous fun k : Tri ι p => ‖mval τ k‖ := by
    unfold mval
    refine (Continuous.matrix_det ?_).norm
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [compress, ctr, dotProduct, mulVec]
    fun_prop
  exact (isCompact_Kset p).isClosed.inter (isClosed_eq h continuous_const)

theorem Nset_nonempty (τ : ι → ι → ι → ℂ) (h : Gcov p τ ≠ 0) : (Nset p τ (Gcov p τ)).Nonempty := by
  have hne : Nonempty (Kset ι p) := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    apply h
    show ‖hmap p τ‖ = 0
    rw [show hmap p τ = 0 from ContinuousMap.ext fun k => (hE.false k).elim, norm_zero]
  obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Kset ι p))
    (hmap p τ).continuous.norm.continuousOn
  refine ⟨k.1, k.2, le_antisymm ((hmap p τ).norm_coe_le_norm k) ?_⟩
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun k' => hk (mem_univ k')

/-- a closed set of triples stable under two matrices is stable under the closure of the monoid -/
theorem stable_closure {N : Set (Tri ι p)} (hN : IsClosed N) (u v : unitary (Matrix ι ι ℂ))
    (hu : ∀ k ∈ N, act (u : Matrix ι ι ℂ) k ∈ N) (hv : ∀ k ∈ N, act (v : Matrix ι ι ℂ) k ∈ N) :
    ∀ g ∈ closureUV u v, ∀ k ∈ N, act g k ∈ N := by
  have hcl : IsClosed {M : Matrix ι ι ℂ | ∀ k ∈ N, act M k ∈ N} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => hN.preimage (continuous_act k)
  refine fun g hg => (closure_minimal ?_ hcl) hg
  intro M hM
  refine Submonoid.closure_induction (motive := fun M _ => ∀ k ∈ N, act M k ∈ N) ?_ ?_ ?_ hM
  · rintro M (rfl | rfl)
    · exact hu
    · exact hv
  · intro k hk; rwa [act_one]
  · intro M M' _ _ h1 h2 k hk
    rw [act_mul]; exact h1 _ (h2 k hk)

end abstract

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}


section cross

variable (p : ℕ) (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)


/-- **continuation across the real axis at `s`** with monodromy matrix `M` -/
theorem attained_cross {C : ℝ}
    (hC : ∀ z, z ≠ 0 → z ≠ 1 → Gcov p (Fz T FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame z) = C)
    {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) {M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ}
    (hMu : M ∈ unitaryGroup (Idx m₁ m₂ m₃) ℂ) {r : ℝ} (hr : 0 < r)
    (hrA : r ≤ FA.rad s) (hrB : r ≤ FB.rad s) (hrC : r ≤ FC.rad s)
    (hM : ∀ z ∈ ball (s : ℂ) r, z.im < 0 → blk3 (FA.Ψm z) (FB.Ψm z) (FC.Ψm z) =
      blk3 (FA.Θ s z) (FB.Θ s z) (FC.Θ s z) * M) :
    ∀ k ∈ Kset (Idx m₁ m₂ m₃) p,
      ((∀ z : ℂ, 0 < z.im → ‖mval (Fp FA FB FC z) (act M k)‖ = C) ↔
        ∀ z : ℂ, z.im < 0 → ‖mval (Fm FA FB FC z) k‖ = C) := by
  intro k hk
  have hk' := act_mem hMu hk
  have hball : ∀ z ∈ ball (s : ℂ) r, z ≠ 0 ∧ z ≠ 1 := by
    intro z hz
    have hbd := FA.rad_le s hs0 hs1
    have hz' : ‖z - s‖ < FA.rad s := (mem_ball_iff_norm.mp hz).trans_le hrA
    constructor
    · rintro rfl
      rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hz'
      linarith [hbd.1]
    · rintro rfl
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        at hz'
      linarith [hbd.2]
  have hupO : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdnO : IsOpen {v : ℂ | v.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  -- the three families have norm `C`
  have gθ : ∀ z ∈ ball (s : ℂ) r, Gcov p (Fθ FA FB FC s z) = C := by
    intro z hz
    rw [← hC z (hball z hz).1 (hball z hz).2]
    obtain ⟨UA, hUA, hA⟩ := FA.toUnitaryFrame.at_eq_Θ_mul hs0 hs1 (ball_subset_ball hrA hz)
    obtain ⟨UB, hUB, hB⟩ := FB.toUnitaryFrame.at_eq_Θ_mul hs0 hs1 (ball_subset_ball hrB hz)
    obtain ⟨UC, hUC, hC'⟩ := FC.toUnitaryFrame.at_eq_Θ_mul hs0 hs1 (ball_subset_ball hrC hz)
    simp only [Fz]
    rw [hA, hB, hC', ← blk3_mul, ← transform_transform,
      Gcov_transform_unitary _ _ (blk3_mem_unitaryGroup hUA hUB hUC)]
    rfl
  have gp : ∀ z ∈ {v : ℂ | 0 < v.im}, Gcov p (Fp FA FB FC z) = C := by
    intro z hz
    have hz' : 0 < z.im := hz
    rw [← hC z (fun h => by simp [h] at hz') (fun h => by simp [h] at hz')]
    simp only [Fz, UnitaryFrame.at, if_pos hz']; rfl
  have gm : ∀ z ∈ {v : ℂ | v.im < 0}, Gcov p (Fm FA FB FC z) = C := by
    intro z hz
    have hz' : z.im < 0 := hz
    rw [← hC z (fun h => by simp [h] at hz') (fun h => by simp [h] at hz')]
    simp only [Fz, UnitaryFrame.at, if_neg hz'.le.not_gt, if_pos hz']; rfl
  have dθ : ∀ z ∈ ball (s : ℂ) r, DifferentiableAt ℂ (fun z => hmap p (Fθ FA FB FC s z)) z :=
    fun z hz => differentiableAt_hmap_frame p (hball z hz).1 (hball z hz).2
      (fun i j => (FA.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hrA hz)))
      (fun i j => (FB.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hrB hz)))
      (fun i j => (FC.hol_Θ s hs0 hs1 i j).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hrC hz)))
  have dp : ∀ z ∈ {v : ℂ | 0 < v.im}, DifferentiableAt ℂ (fun z => hmap p (Fp FA FB FC z)) z := by
    intro z hz
    have hz' : 0 < z.im := hz
    exact differentiableAt_hmap_frame p (fun h => by simp [h] at hz') (fun h => by simp [h] at hz')
      (fun i j => (FA.hol_p i j).differentiableAt (hupO.mem_nhds hz))
      (fun i j => (FB.hol_p i j).differentiableAt (hupO.mem_nhds hz))
      (fun i j => (FC.hol_p i j).differentiableAt (hupO.mem_nhds hz))
  have dm : ∀ z ∈ {v : ℂ | v.im < 0}, DifferentiableAt ℂ (fun z => hmap p (Fm FA FB FC z)) z := by
    intro z hz
    have hz' : z.im < 0 := hz
    exact differentiableAt_hmap_frame p (fun h => by simp [h] at hz') (fun h => by simp [h] at hz')
      (fun i j => (FA.hol_m i j).differentiableAt (hdnO.mem_nhds hz))
      (fun i j => (FB.hol_m i j).differentiableAt (hdnO.mem_nhds hz))
      (fun i j => (FC.hol_m i j).differentiableAt (hdnO.mem_nhds hz))
  -- two points of the disc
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
    rw [FA.above s hs0 hs1 zp (ball_subset_ball hrA hzp) hzpi,
      FB.above s hs0 hs1 zp (ball_subset_ball hrB hzp) hzpi,
      FC.above s hs0 hs1 zp (ball_subset_ball hrC hzp) hzpi]
  have em : mval (Fm FA FB FC zm) k = mval (Fθ FA FB FC s zm) (act M k) := by
    simp only [Fm, Fθ]
    rw [hM zm hzm hzmi, ← transform_transform, mval_transform]
  have cb := (convex_ball (s : ℂ) r).isPreconnected
  constructor
  · intro h
    have h1 : ‖mval (Fθ FA FB FC s zp) (act M k)‖ = C := by rw [ep]; exact h zp hzpi
    have h2 := norm_eq_of_attained isOpen_ball cb dθ gθ hk' hzp h1 zm hzm
    rw [← em] at h2
    exact norm_eq_of_attained hdnO (convex_halfSpace_im_lt 0).isPreconnected dm gm hk hzmi h2
  · intro h
    have h1 : ‖mval (Fθ FA FB FC s zm) (act M k)‖ = C := by rw [← em]; exact h zm hzmi
    have h2 := norm_eq_of_attained isOpen_ball cb dθ gθ hk' hzm h1 zp hzp
    rw [ep] at h2
    exact norm_eq_of_attained hupO (convex_halfSpace_im_gt 0).isPreconnected dp gp hk' hzpi h2

end cross

theorem ctr_Jform_eq_zero {x : Idx m₁ m₂ m₃ → ℂ}
    (hA : ∑ i, x (Sum.inl i) = 0) (hB : ∑ i, x (Sum.inr (Sum.inl i)) = 0)
    (hC : ∑ i, x (Sum.inr (Sum.inr i)) = 0) : ctr (Jform (F := ℂ)) x = 0 := by
  ext v w
  simp only [ctr, Jform_eq, Fintype.sum_sum_type, listOf, ← Finset.sum_mul, hA, hB, hC, zero_mul, add_zero,
    Matrix.zero_apply]

/-- **the unitary test at one quarter, from simultaneous rotations**: `C = 0` -/
theorem Gcov_eq_zero
    (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4) (hav : T.LiftAvoid)
    (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)
    (k₂ : ℕ) (hk : ∀ x, (ctr (SD T) x).rank ≤ k₂)
    (hrot : ∀ x : Idx m₁ m₂ m₃ → ℂ, ∃ g ∈ closureUV (gU T) (gV T),
      sv T.A.b T.A.e ⬝ᵥ (fun i => (g *ᵥ x) (Sum.inl i)) = 0 ∧
      sv T.B.b T.B.e ⬝ᵥ (fun i => (g *ᵥ x) (Sum.inr (Sum.inl i))) = 0 ∧
      sv T.C.b T.C.e ⬝ᵥ (fun i => (g *ᵥ x) (Sum.inr (Sum.inr i))) = 0) :
    ∀ z, z ≠ 0 → z ≠ 1 →
      Gcov (k₂ + 4) (Fz T FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame z) = 0 := by
  obtain ⟨C, hconst⟩ := exists_const_of_punctures
    (locallyNormHol_g (k₂ + 4) FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame)
    (logBoundedAtZero_g (k₂ + 4) hav FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame)
    (logBoundedAtInfty_g (k₂ + 4) hav FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame)
    (logBoundedAtOne_g hA hB hC FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame k₂ hk)
  suffices hC0 : C = 0 from fun z hz0 hz1 => (hconst z hz0 hz1).trans hC0
  by_contra hCne
  set p := k₂ + 4
  set P : Tri (Idx m₁ m₂ m₃) p → Prop := fun k => ∀ z : ℂ, 0 < z.im → ‖mval (Fp FA FB FC z) k‖ = C
  set Q : Tri (Idx m₁ m₂ m₃) p → Prop := fun k => ∀ z : ℂ, z.im < 0 → ‖mval (Fm FA FB FC z) k‖ = C
  -- the three crossings
  have rmin : ∀ s : ℝ, s ≠ 0 → s ≠ 1 → 0 < min (FA.rad s) (min (FB.rad s) (FC.rad s)) :=
    fun s h0 h1 => lt_min (FA.rad_pos s h0 h1) (lt_min (FB.rad_pos s h0 h1) (FC.rad_pos s h0 h1))
  have lA : ∀ s, min (FA.rad s) (min (FB.rad s) (FC.rad s)) ≤ FA.rad s := fun s => min_le_left _ _
  have lB : ∀ s, min (FA.rad s) (min (FB.rad s) (FC.rad s)) ≤ FB.rad s := fun s =>
    (min_le_right _ _).trans (min_le_left _ _)
  have lC : ∀ s, min (FA.rad s) (min (FB.rad s) (FC.rad s)) ≤ FC.rad s := fun s =>
    (min_le_right _ _).trans (min_le_right _ _)
  have x1 : ∀ k ∈ Kset (Idx m₁ m₂ m₃) p, (P k ↔ Q k) := by
    intro k hk
    have h := attained_cross p FA FB FC hconst (s := -1) (by norm_num) (by norm_num) (one_mem _)
      (rmin _ (by norm_num) (by norm_num)) (lA _) (lB _) (lC _) (fun z hz hi => by
        rw [FA.below_neg _ (by norm_num) z (ball_subset_ball (lA _) hz) hi,
          FB.below_neg _ (by norm_num) z (ball_subset_ball (lB _) hz) hi,
          FC.below_neg _ (by norm_num) z (ball_subset_ball (lC _) hz) hi, Matrix.mul_one]) k hk
    rwa [act_one] at h
  have x2 : ∀ k ∈ Kset (Idx m₁ m₂ m₃) p, (P (act (jU T) k) ↔ Q k) := fun k hk =>
    attained_cross p FA FB FC hconst (s := 1 / 2) (by norm_num) (by norm_num) (jU_mem T)
      (rmin _ (by norm_num) (by norm_num)) (lA _) (lB _) (lC _) (fun z hz hi => by
        rw [FA.below_mid _ (by norm_num) (by norm_num) z (ball_subset_ball (lA _) hz) hi,
          FB.below_mid _ (by norm_num) (by norm_num) z (ball_subset_ball (lB _) hz) hi,
          FC.below_mid _ (by norm_num) (by norm_num) z (ball_subset_ball (lC _) hz) hi, jU, blk3_mul]) k hk
  have x3 : ∀ k ∈ Kset (Idx m₁ m₂ m₃) p, (P (act (jR T * jU T) k) ↔ Q k) := fun k hk =>
    attained_cross p FA FB FC hconst (s := 2) (by norm_num) (by norm_num) (mul_mem (jR_mem T) (jU_mem T))
      (rmin _ (by norm_num) (by norm_num)) (lA _) (lB _) (lC _) (fun z hz hi => by
        rw [FA.below_pos _ (by norm_num) z (ball_subset_ball (lA _) hz) hi,
          FB.below_pos _ (by norm_num) z (ball_subset_ball (lB _) hz) hi,
          FC.below_pos _ (by norm_num) z (ball_subset_ball (lC _) hz) hi, jR, jU, blk3_mul, blk3_mul]) k hk
  have sU : ∀ k ∈ Kset (Idx m₁ m₂ m₃) p, P k → P (act (jU T) k) := fun k hk h =>
    (x2 k hk).mpr ((x1 k hk).mp h)
  have hUU : jU T * star (jU T) = 1 := mem_unitaryGroup_iff.mp (jU_mem T)
  have sR : ∀ k ∈ Kset (Idx m₁ m₂ m₃) p, P k → P (act (jR T) k) := by
    intro k hk h
    have hk' := act_mem (p := p) (Unitary.star_mem (jU_mem T)) hk
    have h1 : act (jU T) (act (star (jU T)) k) = k := by rw [← act_mul, hUU, act_one]
    have h2 : Q (act (star (jU T)) k) := (x2 _ hk').mp (by rwa [h1])
    have h3 := (x3 _ hk').mpr h2
    rwa [act_mul, h1] at h3
  -- the attained set
  have hI : Gcov p (Fp FA FB FC Complex.I) = C := by
    rw [← hconst Complex.I Complex.I_ne_zero (fun h => by simpa using congrArg Complex.im h)]
    have : 0 < Complex.I.im := by simp
    simp only [Fz, UnitaryFrame.at, if_pos this]; rfl
  have hupO : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
  have hNP : ∀ k, k ∈ Nset p (Fp FA FB FC Complex.I) C ↔ k ∈ Kset (Idx m₁ m₂ m₃) p ∧ P k := by
    intro k
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, h.2 _ (by simp)⟩⟩
    refine norm_eq_of_attained hupO (convex_halfSpace_im_gt 0).isPreconnected (fun z hz => ?_)
      (fun z hz => ?_) h.1 (z₀ := Complex.I) (by simp) h.2
    · have hz' : 0 < z.im := hz
      exact differentiableAt_hmap_frame p (fun h => by simp [h] at hz') (fun h => by simp [h] at hz')
        (fun i j => (FA.hol_p i j).differentiableAt (hupO.mem_nhds hz))
        (fun i j => (FB.hol_p i j).differentiableAt (hupO.mem_nhds hz))
        (fun i j => (FC.hol_p i j).differentiableAt (hupO.mem_nhds hz))
    · have hz' : 0 < z.im := hz
      rw [← hconst z (fun h => by simp [h] at hz') (fun h => by simp [h] at hz')]
      simp only [Fz, UnitaryFrame.at, if_pos hz']; rfl
  have hstab := stable_closure (isClosed_Nset (p := p) (Fp FA FB FC Complex.I) C) (gU T) (gV T)
    (fun k hk => by
      rw [hNP] at hk ⊢
      exact ⟨act_mem (jU_mem T) hk.1, sU k hk.1 hk.2⟩)
    (fun k hk => by
      rw [hNP] at hk ⊢
      refine ⟨act_mem (gV T).2 hk.1, ?_⟩
      show P (act (jU T * jR T) k)
      rw [act_mul]
      exact sU _ (act_mem (jR_mem T) hk.1) (sR k hk.1 hk.2))
  obtain ⟨k, hkN⟩ := Nset_nonempty (p := p) (Fp FA FB FC Complex.I) (by rw [hI]; exact hCne)
  rw [hI] at hkN
  obtain ⟨g, hg, gA, gB, gC⟩ := hrot k.1
  have hgk := (hNP _).mp (hstab g hg k hkN)
  set k' := act g k
  -- the limit at `1`
  set C₁ := blk3 FA.C1 FB.C1 FC.C1
  have hC₁ : IsUnit C₁.det := isUnit_det_blk3 FA.inv_C1 FB.inv_C1 FC.inv_C1
  have hx0 : C₁ *ᵥ k'.1 ≠ 0 := by
    intro h
    have h1 : k'.1 = 0 := by
      have := congrArg (fun v => C₁⁻¹ *ᵥ v) h
      simpa [mulVec_mulVec, nonsing_inv_mul _ hC₁] using this
    have h2 : k'.1 ∈ usph _ := hgk.1.1
    rw [h1] at h2; simp [usph] at h2
  have hJ : ctr (Jform (F := ℂ)) (C₁ *ᵥ k'.1) = 0 := by
    refine ctr_Jform_eq_zero ?_ ?_ ?_
    · rw [← FA.C1_cov _ gA]
      exact Finset.sum_congr rfl fun i _ => blk3_mulVec_apply_inl _ _ _ _ _
    · rw [← FB.C1_cov _ gB]
      exact Finset.sum_congr rfl fun i _ => blk3_mulVec_apply_inl' _ _ _ _ _
    · rw [← FC.C1_cov _ gC]
      exact Finset.sum_congr rfl fun i _ => blk3_mulVec_apply_inr' _ _ _ _ _
  have hlim := tendsto_minor_zero' hA hB hC FA.toUnitaryFrame FB.toUnitaryFrame FC.toUnitaryFrame k₂ hk hx0 hJ
    (fun i => C₁ *ᵥ k'.2.1 i) (fun i => C₁ *ᵥ k'.2.2 i)
  -- the path `z = 1 + i ε`
  set zz : ℝ → ℂ := fun ε => 1 + (ε : ℂ) * Complex.I
  have hw : Tendsto (fun ε : ℝ => bL (zz ε - 1)) (𝓝[>] 0) (comap Complex.re atBot) := by
    rw [tendsto_comap_iff]
    refine Real.tendsto_log_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    simp [zz, bL_re, abs_of_pos hε']
  have hnorm := (hlim.comp hw).norm
  rw [norm_zero] at hnorm
  refine hCne (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hnorm)
  have hsm : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min (Real.exp FA.c1) (min (Real.exp FB.c1) (Real.exp FC.c1)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (Real.exp_pos _) (lt_min (Real.exp_pos _) (Real.exp_pos _))))
  filter_upwards [self_mem_nhdsWithin, hsm] with ε hε hεs
  have hε' : (0 : ℝ) < ε := hε
  have hzim : 0 < (zz ε).im := by simp [zz, hε']
  have hzn : ‖zz ε - 1‖ = ε := by simp [zz, abs_of_pos hε']
  have hz1 : zz ε - 1 ≠ 0 := norm_pos_iff.mp (by rw [hzn]; exact hε')
  have e1 := FA.at1p _ hzim (by rw [hzn]; exact hεs.trans_le (min_le_left _ _))
  have e2 := FB.at1p _ hzim (by rw [hzn]; exact hεs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have e3 := FC.at1p _ hzim (by rw [hzn]; exact hεs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hF : Fp FA FB FC (zz ε) = transform (FL T FA.W1 FB.W1 FC.W1 (bL (zz ε - 1))) C₁ := by
    simp only [Fp, FL]
    rw [e1, e2, e3, ← blk3_mul, transform_transform, exp_bL hz1]
    rw [show (1 : ℂ) + (zz ε - 1) = zz ε by ring]
    rfl
  rw [← hgk.2 (zz ε) hzim, hF, mval_transform]
  rfl

end Fuchs
