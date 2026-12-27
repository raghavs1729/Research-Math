import P.S3.Chart0MainR
import P.S3.Chart0Holo2
import P.S3.Chart0Ident

/-!
# S3/Chart1Diff — holomorphy of the chart quantities on the box (for `ChartBase`)

Determinants, `τ(t)(a, b, c)`, the eliminated block determinant `δ_J(z) = det (M_t(z, p(z)))_{J}`, and the normal
map `ν_{t,v}(h)` (which involves `dG = −∂_v p`, holomorphic by `holo_fderiv_differentiableOn`).
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ}

theorem differentiableAt_prod {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α] {ι : Type*}
    (s : Finset ι) {f : ι → α → ℂ} {x : α} (hf : ∀ i, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a).mul ih

theorem differentiableAt_det {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α] {n : Type*} [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} {x : α} (hA : ∀ i j, DifferentiableAt ℂ (fun y => A y i j) x) :
    DifferentiableAt ℂ (fun y => (A y).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul (differentiableAt_prod _ fun i => hA _ _)

theorem differentiable_tauExp (T : Trio m₁ m₂ m₃) (i j k : Idx m₁ m₂ m₃) :
    Differentiable ℂ (fun t => T.tauExp t i j k) := by
  rcases i with i | i | i <;> rcases j with j | j | j <;> rcases k with k | k | k <;>
    simp only [Trio.tauExp, altExtend] <;> first | exact differentiable_const _ | fun_prop

theorem differentiableAt_tau3 (T : Trio m₁ m₂ m₃) {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {t : α → ℂ} {a b c : α → Idx m₁ m₂ m₃ → ℂ} {x : α} (ht : DifferentiableAt ℂ t x)
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x) (hc : DifferentiableAt ℂ c x) :
    DifferentiableAt ℂ (fun y => tau3 T (t y) (a y) (b y) (c y)) x := by
  simp only [tau3]
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ => ?_
  exact (((differentiableAt_pi.1 ha i).mul (differentiableAt_pi.1 hb j)).mul (differentiableAt_pi.1 hc k)).mul
    ((differentiable_tauExp T i j k).differentiableAt.comp x ht)

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- the block determinant -/
def delta (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ℂ :=
  ((Mt T hn z (pu G z)).submatrix (jv J) (jv J)).det

theorem differentiableAt_delta (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G)
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) : DifferentiableAt ℂ (delta T hn J G) z := by
  refine differentiableAt_det fun i j => ?_
  have hM := (contDiff_Mt T hn 1 i.1 j.1).differentiable (by decide) (z, pu G z)
  exact DifferentiableAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => Mt T hn x.1 x.2 i.1 j.1)
    (f := fun z => (z, pu G z)) z hM
    (DifferentiableAt.prodMk (f₁ := fun z => z) differentiableAt_id (differentiableAt_pu hG hz))

theorem differentiableAt_fderiv_p (hG : IsFocalChart T Rsp G) (j : Fin 3) {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)}
    (hz : z ∈ box G) :
    DifferentiableAt ℂ (fun z => fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 j) z) z := by
  have h := holo_fderiv_differentiableOn (isOpen_box G) (f := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 j)
    (fun z hz => (differentiableAt_pi.1 (differentiableAt_pu hG hz) j).differentiableWithinAt)
  exact (h z hz).differentiableAt ((isOpen_box G).mem_nhds hz)

theorem nu_add (t : ℂ) (v z z' : Idx m₁ m₂ m₃ → ℂ) : G.nu t v (z + z') = G.nu t v z + G.nu t v z' := by
  funext i
  have : FocalChart.projL i (z + z') = FocalChart.projL i z + FocalChart.projL i z' := by
    funext a; simp only [FocalChart.projL, Pi.add_apply, map_add]; split_ifs <;> ring
  simp only [FocalChart.nu, Pi.add_apply, map_add, this]
  ring

theorem nu_sum (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (c : Fin 3 → ℂ) (h : Fin 3 → Idx m₁ m₂ m₃ → ℂ) :
    G.nu t v (∑ l, c l • h l) = ∑ l, c l • G.nu t v (h l) := by
  simp only [Fin.sum_univ_three, nu_add, nu_smul]

/-- holomorphy of `ν` along holomorphic chart points and vectors -/
theorem differentiableAt_nu (hG : IsFocalChart T Rsp G) {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {zf : α → ℂ × (Idx m₁ m₂ m₃ → ℂ)} {hf : α → Idx m₁ m₂ m₃ → ℂ} {x : α} (hzf : DifferentiableAt ℂ zf x)
    (hzb : zf x ∈ box G) (hhf : DifferentiableAt ℂ hf x) (j : Fin 3) :
    DifferentiableAt ℂ (fun y => G.nu (zf y).1 (zf y).2 (hf y) j) x := by
  have hev : ∀ᶠ y in 𝓝 x, G.nu (zf y).1 (zf y).2 (hf y) j = listSum j (hf y) + (zf y).1 *
      (-((fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 j) (zf y)).comp
        (ContinuousLinearMap.inr ℂ ℂ (Idx m₁ m₂ m₃ → ℂ)))) (FocalChart.projL j (hf y)) := by
    filter_upwards [hzf.continuousAt.preimage_mem_nhds ((isOpen_box G).mem_nhds hzb)] with y hy
    simp only [FocalChart.nu]
    rw [dG_eq hG hy j]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hl : DifferentiableAt ℂ (fun y => listSum j (hf y)) x :=
    (LinearMap.toContinuousLinearMap (listSum j : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)).differentiableAt.comp x hhf
  have hP : DifferentiableAt ℂ (fun y => FocalChart.projL j (hf y)) x := by
    rw [differentiableAt_pi]
    intro a
    simp only [FocalChart.projL]
    by_cases h : listOf a = j
    · simp only [h, if_true]
      exact (differentiableAt_pi.1 hhf a).sub ((differentiableAt_const _).mul hl)
    · simp only [h, if_false]; exact differentiableAt_const _
  have hD : DifferentiableAt ℂ (fun y => fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 j) (zf y)) x :=
    DifferentiableAt.comp (g := fun z => fderiv ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2 j) z)
      (f := zf) x (differentiableAt_fderiv_p hG j hzb) hzf
  exact hl.add ((differentiableAt_fst.comp x hzf).mul
    (((hD.clm_comp (differentiableAt_const _)).neg).clm_apply hP))

end S3.CZ
