import P.S45.BranchLibQBase
import P.S45.BranchLibQFocalProductProof
import P.Circle.ChartStatements

/-!
# Chart points: bridging lemmas and the tangent space (B3.2 (i))

w2-a6.tex Lemma `w2-normal`. Notation in the outline (`P/Circle/Chart.lean`): `tau3 T t a b c` is the trilinear form
`τ(t)`, `G.Kker T t v = ker L_t(y)` with `y = G.y t v`. Here:

* `tau3_eq_tri`, `mem_Kker_iff`: objects in terms of `the trio` (used by the section 3 files);
* `pt_rank`, `finrank_Kker`: rank `2k` and `dim K = |D| − 2k` at every chart point;
* `tg`, `hasFDerivAt_y`: the tangent vectors `w + t e(∂_w p)`, `w ∈ E`, are the derivatives of `v ↦ y(t, v)`;
* `chart_tangent_kills`: at every chart point, tangent vectors kill `K × K` (from `tangent_kills`, with a principal
  block of the adapted contraction chosen at the point);
* `normalData_of_nondeg`: abstract; if `τ(u₀, u₁, u₂) ≠ 0` for `uᵢ ∈ K` and a subspace `T'` with `V = T' + e(ℂ³)` kills
  `K × K`, then `u` are normal data and the kernel of the normal map is exactly `T'`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

/-! ### bridging -/

theorem tau3_eq_tri (T : Trio m₁ m₂ m₃) (t : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) :
    tau3 T t a b c = tri (T.tauExp t) a b c := by
  rw [tri_apply, tau3]
  simp only [dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
  rw [eq_comm, Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

theorem tri_eq_zero_iff (T : Trio m₁ m₂ m₃) (t : ℂ) (y h : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) y h = 0 ↔ contract (T.tauExp t) y *ᵥ h = 0 := by
  have hA := alt3_tauExp T t
  constructor
  · intro H
    funext a
    have := LinearMap.congr_fun H (Pi.single a 1)
    rw [hA.h23, tri_apply, single_one_dotProduct, LinearMap.zero_apply, neg_eq_zero] at this
    exact this
  · intro H
    refine LinearMap.ext fun u => ?_
    rw [hA.h23, tri_apply, H, dotProduct_zero, neg_zero, LinearMap.zero_apply]

theorem mem_Kker_iff (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v h : Idx m₁ m₂ m₃ → ℂ) :
    h ∈ G.Kker T t v ↔ tri (T.tauExp t) (G.y t v) h = 0 := by
  rw [tri_eq_zero_iff]; rfl

theorem mem_ker_iff (T : Trio m₁ m₂ m₃) (t : ℂ) (y h : Idx m₁ m₂ m₃ → ℂ) :
    h ∈ LinearMap.ker (T.Lt t y).mulVecLin ↔ tri (T.tauExp t) y h = 0 := by
  rw [tri_eq_zero_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]; rfl

theorem y_eq (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) :
    G.y t v = v + t • eOf (G.p t v) := rfl

/-- `det3` is the explicit one -/
theorem det3_eq (a b c : Fin 3 → ℂ) : FocalChart.det3 a b c = det3 a b c := by
  rw [FocalChart.det3, det_fin_three, det3]
  simp
  ring

/-! ### chart points -/

variable (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)

/-- the chart function, uncurried -/
def pu (G : FocalChart m₁ m₂ m₃) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : Fin 3 → ℂ := G.p z.1 z.2

/-- the chart box -/
def box (G : FocalChart m₁ m₂ m₃) : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ

theorem isOpen_box : IsOpen (box G) := Metric.isOpen_ball.prod Metric.isOpen_ball

theorem mem_box_iff (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : z ∈ box G ↔ ‖z.1‖ < G.ε ∧ ‖z.2 - G.v₀‖ < G.ρ := by
  simp [box, dist_eq_norm]

theorem pt_mem_box {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) : (t, v) ∈ box G :=
  (mem_box_iff G _).2 ⟨hpt.2.1, hpt.2.2.2⟩

theorem pt_of_box {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) (ht : z.1 ≠ 0)
    (hv : z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) : G.Pt z.1 z.2 := by
  rw [mem_box_iff] at hz
  exact ⟨norm_pos_iff.2 ht, hz.1, hv, hz.2⟩

variable {T Rsp G}

theorem differentiableAt_pu (hG : IsFocalChart T Rsp G) {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) :
    DifferentiableAt ℂ (pu G) z :=
  (hG.2.2.2.1 z hz).differentiableAt ((isOpen_box G).mem_nhds hz)

theorem differentiableAt_p (hG : IsFocalChart T Rsp G) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hz : (t, v) ∈ box G) :
    DifferentiableAt ℂ (fun w => G.p t w) v :=
  DifferentiableAt.comp (g := pu G) (f := fun w => (t, w)) v (differentiableAt_pu hG hz)
    ((differentiableAt_const t).prodMk differentiableAt_id)

theorem pt_rank (hG : IsFocalChart T Rsp G) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) :
    (T.Lt t (G.y t v)).rank = twoK T :=
  hG.2.2.2.2.2.1 t v hpt.1 hpt.2.1 hpt.2.2.1 hpt.2.2.2

theorem finrank_ker_Lt (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) :
    finrank ℂ (LinearMap.ker (T.Lt t y).mulVecLin) + (T.Lt t y).rank = Fintype.card (Idx m₁ m₂ m₃) := by
  have h := LinearMap.finrank_range_add_finrank_ker (T.Lt t y).mulVecLin
  rw [Module.finrank_pi, Matrix.finrank_range_mulVecLin] at h
  omega

theorem finrank_Kker (hG : IsFocalChart T Rsp G) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) :
    finrank ℂ (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin) = Fintype.card (Idx m₁ m₂ m₃) - twoK T := by
  have h := finrank_ker_Lt (T := T) t (G.y t v)
  rw [pt_rank hG hpt] at h
  omega

/-- tangent vectors of the graph -/
def tg (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  w + t • eOf (fderiv ℂ (fun w' => G.p t w') v w)

theorem hasFDerivAt_y {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hp : DifferentiableAt ℂ (fun w => G.p t w) v) :
    HasFDerivAt (fun v' => G.y t v')
      (ContinuousLinearMap.id ℂ _ + t • ((LinearMap.toContinuousLinearMap
        (eOfL : (Fin 3 → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))).comp (fderiv ℂ (fun w => G.p t w) v))) v := by
  have h1 : HasFDerivAt (fun v' => (eOfL : (Fin 3 → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) (G.p t v'))
      ((LinearMap.toContinuousLinearMap (eOfL : (Fin 3 → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))).comp
        (fderiv ℂ (fun w => G.p t w) v)) v :=
    (LinearMap.toContinuousLinearMap eOfL).hasFDerivAt.comp v hp.hasFDerivAt
  exact (hasFDerivAt_id v).add (h1.const_smul t)

theorem fderiv_y_apply {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hp : DifferentiableAt ℂ (fun w => G.p t w) v)
    (w : Idx m₁ m₂ m₃ → ℂ) : fderiv ℂ (fun v' => G.y t v') v w = tg G t v w := by
  rw [(hasFDerivAt_y hp).fderiv]
  rfl

theorem tg_add (t : ℂ) (v w w' : Idx m₁ m₂ m₃ → ℂ) : tg G t v (w + w') = tg G t v w + tg G t v w' := by
  simp only [tg, map_add, eOf_add, smul_add]; abel

theorem tg_smul (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) : tg G t v (c • w) = c • tg G t v w := by
  simp only [tg, map_smul, eOf_smul, smul_add, smul_comm t c]

/-- the tangent space as a submodule -/
def Tsp (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) where
  carrier := {d | ∃ w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), d = tg G t v w}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp [tg, eOf]⟩
  add_mem' := by
    rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    exact ⟨w + w', Submodule.add_mem _ hw hw', (tg_add t v w w').symm⟩
  smul_mem' := by
    rintro c _ ⟨w, hw, rfl⟩
    exact ⟨c • w, Submodule.smul_mem _ c hw, (tg_smul t v w c).symm⟩

/-- every vector is tangent plus a combination of the `e_l` -/
theorem eq_tg_add (hn : Nonempty3 m₁ m₂ m₃) {t : ℂ} (ht : t ≠ 0) (v d : Idx m₁ m₂ m₃ → ℂ) :
    ∃ w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ∃ c : Fin 3 → ℂ, d = tg G t v w + eOf c := by
  have hs : ∀ a b : Fin 3 → ℂ, (eOf (a - b) : Idx m₁ m₂ m₃ → ℂ) = eOf a - eOf b := fun a b =>
    map_sub (eOfL : (Fin 3 → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) a b
  refine ⟨piE d, piE_mem hn d, t • ((t⁻¹ • fun l => listSum l d) - fderiv ℂ (fun w' => G.p t w') v (piE d)), ?_⟩
  conv_lhs => rw [eq_piE_add ht d]
  simp only [tg, eOf_smul, hs, smul_sub, smul_smul]
  abel

/-- the adapted contraction is skew -/
theorem Mt_transpose (hn : Nonempty3 m₁ m₂ m₃) {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)}
    (hz : z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (ht : z.1 ≠ 0) (q : Fin 3 → ℂ) :
    (Mt T hn z q)ᵀ = -Mt T hn z q := by
  have hA := alt3_tauExp T z.1
  ext a b
  have h1 := tri_y T hn hz q (Pi.single b 1) (Pi.single a 1)
  have h2 := tri_y T hn hz q (Pi.single a 1) (Pi.single b 1)
  rw [hA.h23, h2, mulVec_single_one, single_one_dotProduct, mulVec_single_one, single_one_dotProduct,
    ← mul_neg] at h1
  exact (mul_left_cancel₀ ht h1).symm

theorem Mt_skew (hn : Nonempty3 m₁ m₂ m₃) {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)}
    (hz : z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (ht : z.1 ≠ 0) (q : Fin 3 → ℂ) (a b : Idx m₁ m₂ m₃) :
    Mt T hn z q b a = -Mt T hn z q a b := by
  have := congrFun (congrFun (Mt_transpose (T := T) hn hz ht q) a) b
  simpa using this

theorem rank_Mt_eq (hn : Nonempty3 m₁ m₂ m₃) {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)}
    (hz : z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (ht : z.1 ≠ 0) (q : Fin 3 → ℂ) :
    (Mt T hn z q).rank = (T.Lt z.1 (z.2 + z.1 • eOf q)).rank := by
  have hB := isUnit_det_Bm hn
  rw [rank_Lt_eq_rank_M T hz ht, Mt, rank_mul_eq_left_of_isUnit_det _ _ hB,
    rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact hB)]

theorem continuousAt_Mt_det (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    {p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ} {z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hpc : ContinuousAt p z₀) :
    ContinuousAt (fun z => ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det) z₀ := by
  have hpair : ContinuousAt (fun z => (z, p z)) z₀ := continuousAt_id.prodMk hpc
  have cMt : ∀ i j, ContinuousAt (fun z => Mt T hn z (p z) i j) z₀ := fun i j =>
    ContinuousAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => Mt T hn x.1 x.2 i j)
      (f := fun z => (z, p z)) (contDiff_Mt T hn 0 i j).continuous.continuousAt hpair
  have h : ContinuousAt (fun z => (Mt T hn z (p z)).submatrix (jv J) (jv J)) z₀ :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => cMt _ _
  exact (Continuous.matrix_det continuous_id).continuousAt.comp h

/-- a principal block of the adapted contraction at a chart point, nonsingular near it -/
theorem exists_block (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}
    (hpt : G.Pt t v) : ∃ J : Finset (Idx m₁ m₂ m₃), J.card = twoK T ∧
      ((Mt T hn (t, v) (pu G (t, v))).submatrix (jv J) (jv J)).det ≠ 0 ∧
      ∀ᶠ z' in 𝓝 (t, v), z'.1 ≠ 0 → z'.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
        (T.Lt z'.1 (z'.2 + z'.1 • eOf (pu G z'))).rank = J.card ∧
          ((Mt T hn z' (pu G z')).submatrix (jv J) (jv J)).det ≠ 0 := by
  have ht : t ≠ 0 := norm_pos_iff.1 hpt.1
  obtain ⟨J, hJ, hdet⟩ := exists_principal_det_ne_zero (Mt T hn (t, v) (pu G (t, v)))
    (Mt_skew hn (z := (t, v)) hpt.2.2.1 ht _)
  have hcard : J.card = twoK T := by
    rw [hJ, rank_Mt_eq hn (z := (t, v)) hpt.2.2.1 ht]; exact pt_rank hG hpt
  refine ⟨J, hcard, hdet, ?_⟩
  have hbox : ∀ᶠ z' in 𝓝 (t, v), z' ∈ box G := (isOpen_box G).mem_nhds (pt_mem_box G hpt)
  have hc := continuousAt_Mt_det (T := T) hn J (p := pu G) (differentiableAt_pu hG (pt_mem_box G hpt)).continuousAt
  filter_upwards [hbox, hc.eventually_ne hdet] with z' hz' hd' ht' hv'
  exact ⟨(pt_rank hG (pt_of_box G hz' ht' hv')).trans hcard.symm, hd'⟩

/-- **tangent vectors kill `K × K`**, at every chart point -/
theorem chart_tangent_kills (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) {t : ℂ}
    {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {k k' : Idx m₁ m₂ m₃ → ℂ}
    (hk : tri (T.tauExp t) (G.y t v) k = 0) (hk' : tri (T.tauExp t) (G.y t v) k' = 0) :
    tri (T.tauExp t) (tg G t v w) k k' = 0 := by
  have ht : t ≠ 0 := norm_pos_iff.1 hpt.1
  obtain ⟨J, -, hδ, hr⟩ := exists_block hn hG hpt
  exact tangent_kills T hn (z := (t, v)) (p := pu G) hpt.2.2.1 ht
    (differentiableAt_pu hG (pt_mem_box G hpt)) hδ hr hw hk hk'

/-! ### nondegenerate points: normal data -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem _root_.S3.Alt3.nrm_uComb_Q {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (h : Alt3 τ) (u : Fin 3 → V) (a : Fin 3 → ℂ) :
    nrm τ u (uComb u a) = τ (u 0) (u 1) (u 2) • a := by
  funext l
  rw [uComb_eq]
  fin_cases l
  · show nrm τ u _ 0 = _
    simp only [nrm_zero, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.self12, h.self13, Pi.smul_apply]
    simp; ring
  · show nrm τ u _ 1 = _
    simp only [nrm_one, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.self12, h.self13, h.cyc (u 0) (u 1) (u 2), Pi.smul_apply]
    simp; ring
  · show nrm τ u _ 2 = _
    simp only [nrm_two, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.self12, h.self13, h.cyc' (u 0) (u 1) (u 2), Pi.smul_apply]
    simp; ring

/-- **normal data at a nondegenerate point** -/
theorem normalData_of_nondeg {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hτ : Alt3 τ) {y : V} {u : Fin 3 → V}
    (hu : ∀ l, τ y (u l) = 0) (hvol : τ (u 0) (u 1) (u 2) ≠ 0) (T' : Submodule ℂ V)
    (hkill : ∀ d ∈ T', ∀ k k', τ y k = 0 → τ y k' = 0 → τ d k k' = 0)
    (e : (Fin 3 → ℂ) →ₗ[ℂ] V) (hspan : ∀ d, ∃ w ∈ T', ∃ c, d = w + e c) :
    NormalData τ y u ∧ (∀ d, nrm τ u d = 0 ↔ d ∈ T') := by
  have hT0 : ∀ d ∈ T', nrm τ u d = 0 := fun d hd => by
    funext l
    fin_cases l
    · exact hkill d hd _ _ (hu 1) (hu 2)
    · exact hkill d hd _ _ (hu 2) (hu 0)
    · exact hkill d hd _ _ (hu 0) (hu 1)
  have hsurj : Function.Surjective ((nrm τ u).comp e) := by
    intro b
    obtain ⟨w, hw, c, hc⟩ := hspan (uComb u ((τ (u 0) (u 1) (u 2))⁻¹ • b))
    refine ⟨c, ?_⟩
    have h1 := hτ.nrm_uComb_Q u ((τ (u 0) (u 1) (u 2))⁻¹ • b)
    rw [smul_smul, mul_inv_cancel₀ hvol, one_smul, hc, map_add, hT0 w hw, zero_add] at h1
    exact h1
  have hinj : Function.Injective ((nrm τ u).comp e) :=
    (LinearMap.injective_iff_surjective).2 hsurj
  have hker : ∀ d, nrm τ u d = 0 ↔ d ∈ T' := by
    intro d
    refine ⟨fun hd => ?_, hT0 d⟩
    obtain ⟨w, hw, c, rfl⟩ := hspan d
    have hc : (nrm τ u).comp e c = 0 := by
      rw [LinearMap.comp_apply]
      rw [map_add, hT0 w hw, zero_add] at hd; exact hd
    have hc0 : c = 0 := hinj (by rw [hc, map_zero])
    rw [hc0, map_zero, add_zero]; exact hw
  exact ⟨⟨hτ, hu, hvol, fun d hd k k' hk hk' => hkill d ((hker d).1 hd) k k' hk hk'⟩, hker⟩

end Abstract

/-- `τ(t)` does not vanish on `K × K × K` -/
def Nondeg (T : Trio m₁ m₂ m₃) (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∃ u : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ l, tri (T.tauExp t) y (u l) = 0) ∧
    tri (T.tauExp t) (u 0) (u 1) (u 2) ≠ 0

/-- at a nondegenerate chart point: normal data, and the kernel of the normal map is the tangent space -/
theorem chart_normalData (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) {t : ℂ}
    {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) {u : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
    (hu : ∀ l, tri (T.tauExp t) (G.y t v) (u l) = 0) (hvol : tri (T.tauExp t) (u 0) (u 1) (u 2) ≠ 0) :
    NormalData (tri (T.tauExp t)) (G.y t v) u ∧
      ∀ d, nrm (tri (T.tauExp t)) u d = 0 ↔ d ∈ Tsp G t v := by
  have ht : t ≠ 0 := norm_pos_iff.1 hpt.1
  refine normalData_of_nondeg (alt3_tauExp T t) hu hvol (Tsp G t v) ?_ eOfL ?_
  · rintro _ ⟨w, hw, rfl⟩ k k' hk hk'
    exact chart_tangent_kills hn hG hpt hw hk hk'
  · intro d
    obtain ⟨w, hw, c, hc⟩ := eq_tg_add (G := G) hn ht v d
    exact ⟨_, ⟨w, hw, rfl⟩, c, hc⟩

end S3Q
