import P.S3.Chart0Defs

/-!
# S3/Chart0Diff — `Psi` is complex-differentiable on the open set `W G`

`W G = {(q, x) : |s| < 1/2, (log(1+s), πv + s ṽ) ∈ box G}`.
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ}

/-- the domain of the equation -/
def W (G : FocalChart m₁ m₂ m₃) : Set (QS m₁ m₂ m₃ × XS m₁ m₂ m₃) :=
  {qx | ‖sOf qx.1‖ < 1 / 2 ∧ zOf qx.1 qx.2 ∈ box G}

theorem differentiable_sOf : Differentiable ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => sOf qx.1) :=
  (differentiable_apply none).comp differentiable_fst

theorem differentiable_piQ : Differentiable ℂ (piQ : QS m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) := by
  rw [differentiable_pi]
  intro a
  simp only [piQ, vOf, listSum, LinearMap.coe_mk, AddHom.coe_mk]
  have h : Differentiable ℂ fun q : QS m₁ m₂ m₃ =>
      ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), q (some (Sum.inl b)) :=
    Differentiable.fun_sum fun b _ => differentiable_apply (some (Sum.inl b))
  exact (differentiable_apply _).sub (h.mul_const _)

theorem differentiable_tOf (l : Fin 3) : Differentiable ℂ (fun q : QS m₁ m₂ m₃ => tOf q l) :=
  differentiable_apply _

theorem differentiableAt_lg' {s : ℂ} (hs : ‖s‖ < 1 / 2) : DifferentiableAt ℂ lg s :=
  differentiableAt_lg (by linarith)

theorem differentiableOn_ball_ex (b : ℂ) : DifferentiableOn ℂ (ex b) (Metric.ball 0 1) := fun s hs =>
  (differentiableAt_ex b (by simpa using hs)).differentiableWithinAt

theorem differentiableAt_gS (b : ℂ) {s : ℂ} (hs : ‖s‖ < 1 / 2) : DifferentiableAt ℂ (gS b) s := by
  have h := (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) one_pos)).2 (differentiableOn_ball_ex b)
  exact (h s (by simp; linarith)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp; linarith))

theorem differentiableAt_hS {s : ℂ} (hs : ‖s‖ < 1 / 2) : DifferentiableAt ℂ hS s := by
  have h0 : DifferentiableOn ℂ lg (Metric.ball 0 1) := fun s hs =>
    (differentiableAt_lg (by simpa using hs)).differentiableWithinAt
  have h := (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) one_pos)).2 h0
  exact (h s (by simp; linarith)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp; linarith))

theorem differentiableAt_zOf {qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃} (hs : ‖sOf qx.1‖ < 1 / 2) :
    DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => zOf qx.1 qx.2) qx := by
  show DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ =>
    (lg (sOf qx.1), piQ qx.1 + sOf qx.1 • qx.2.1)) qx
  refine DifferentiableAt.prodMk (DifferentiableAt.comp (g := lg) (f := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => sOf qx.1)
    qx (differentiableAt_lg' hs) (differentiable_sOf qx)) ?_
  exact ((differentiable_piQ.comp differentiable_fst) qx).add
    ((differentiable_sOf qx).smul (differentiable_fst.comp differentiable_snd qx))

theorem continuousOn_zOf :
    ContinuousOn (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => zOf qx.1 qx.2) {qx | ‖sOf qx.1‖ < 1 / 2} :=
  fun _ hqx => (differentiableAt_zOf hqx).continuousAt.continuousWithinAt

theorem isOpen_W (G : FocalChart m₁ m₂ m₃) : IsOpen (W G) := by
  have h1 : IsOpen {qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ | ‖sOf qx.1‖ < 1 / 2} :=
    isOpen_lt (continuous_norm.comp differentiable_sOf.continuous) continuous_const
  have := continuousOn_zOf.isOpen_inter_preimage h1 (isOpen_box G)
  exact this

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

theorem differentiableAt_uz (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G)
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) (l : Fin 3) :
    DifferentiableAt ℂ (fun z => uz T hn J (pu G) z l) z := by
  have hk := (contDiffAt_kv T hn J 1 (Pi.single (rep hn l) 1) (z, pu G z)).differentiableAt (by decide)
  show DifferentiableAt ℂ (fun z => kv T hn J z (pu G z) (Pi.single (rep hn l) 1)) z
  exact DifferentiableAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) =>
      kv T hn J x.1 x.2 (Pi.single (rep hn l) 1)) (f := fun z => (z, pu G z)) z hk
    (DifferentiableAt.prodMk (f₁ := fun z => z) differentiableAt_id (differentiableAt_pu hG hz))

theorem differentiableOn_Psi (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G) :
    DifferentiableOn ℂ (Psi T hn J G) (W G) := by
  intro qx hqx
  obtain ⟨hs, hz⟩ := hqx
  have dz := differentiableAt_zOf hs
  have dpu : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => pu G (zOf qx.1 qx.2)) qx :=
    DifferentiableAt.comp (g := pu G) (f := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => zOf qx.1 qx.2) qx
      (differentiableAt_pu hG hz) dz
  have duz : ∀ l, DifferentiableAt ℂ
      (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => uz T hn J (pu G) (zOf qx.1 qx.2) l) qx :=
    fun l => DifferentiableAt.comp (g := fun z => uz T hn J (pu G) z l)
      (f := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => zOf qx.1 qx.2) qx (differentiableAt_uz hn J hG hz l) dz
  have ds := differentiable_sOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) qx
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.prodMk ?_ ?_)
  · -- first component
    have hA : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => Aq T qx.1) qx := by
      rw [differentiableAt_pi]
      intro a
      simp only [Aq, eOf_apply]
      refine ((differentiableAt_pi.1 ((differentiable_piQ.comp differentiable_fst) qx) a).mul
        ((differentiableAt_gS _ hs).comp qx ds)).add
        ((((differentiable_tOf _).comp differentiable_fst) qx |>.mul_const _).mul
          ((differentiableAt_ex _ (by linarith)).comp qx ds))
    have hE : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ =>
        hS (sOf qx.1) • (eOf (pu G (zOf qx.1 qx.2)) : Idx m₁ m₂ m₃ → ℂ)) qx := by
      have dh : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => hS (sOf qx.1)) qx :=
        DifferentiableAt.comp (g := hS) (f := fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => sOf qx.1) qx
          (differentiableAt_hS hs) ds
      have de : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ =>
          (eOf (pu G (zOf qx.1 qx.2)) : Idx m₁ m₂ m₃ → ℂ)) qx := by
        rw [differentiableAt_pi]
        intro a
        simp only [eOf_apply]
        exact (differentiableAt_pi.1 dpu _).mul_const _
      exact dh.smul de
    have hWc : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => Wc T hn J G qx.1 qx.2) qx := by
      simp only [Wc]
      refine DifferentiableAt.fun_sum fun l _ => ?_
      have dc : DifferentiableAt ℂ (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => qx.2.2 l) qx :=
        differentiableAt_pi.1 (differentiable_snd.comp differentiable_snd qx) l
      exact dc.smul (duz l)
    exact ((hA.sub (differentiable_fst.comp differentiable_snd qx)).sub hE).sub hWc
  · rw [differentiableAt_pi]
    intro l
    have : (fun qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃ => listSum l qx.2.1) =
        (LinearMap.toContinuousLinearMap (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)) ∘ fun qx => qx.2.1 := rfl
    rw [this]
    exact (ContinuousLinearMap.differentiableAt _).comp qx (differentiable_fst.comp differentiable_snd qx)

end S3.CZ
