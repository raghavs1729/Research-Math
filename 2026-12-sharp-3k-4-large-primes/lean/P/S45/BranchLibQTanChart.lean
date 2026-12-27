import P.S45.BranchLibQBase
import P.S45.BranchLibQTanAlg
import P.S45.BranchLibQChartHessGen

/-!
# B3.9(b): a chart with the global product structure near a base point

B3.7 statements (and the lemmas of ChartFirst... ChartHessGen) take the product structure `Sep G`
for all `v, v' ∈ E`; a focal chart has it only on its ball (`FocalProduct`, proved in FocalProductProof.lean from
claim (4)). `FocalChart.star_Q G v₁ δ` has chart function `p*_l(t, v) = p_l(t, v₁ + P_l (v − v₁))` (`P_l` the
restriction to list `l`): it has `Sep` everywhere, equals `G` on `E` near `v₁`, and is a focal chart when `v₁` is
close to `G.v₀` (inside the locality radius) and `δ` is small (`isFocalChart_star`).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

/-- the modified chart -/
def _root_.Circle.FocalChart.star_Q (G : FocalChart m₁ m₂ m₃) (v₁ : Idx m₁ m₂ m₃ → ℂ) (δ : ℝ) : FocalChart m₁ m₂ m₃ :=
  ⟨v₁, δ, δ, fun t v i => G.p t (v₁ + restr i (v - v₁)) i⟩

theorem norm_restr_le (i : Fin 3) (d : Idx m₁ m₂ m₃ → ℂ) : ‖restr i d‖ ≤ ‖d‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  simp only [restr]
  split_ifs
  · exact norm_le_pi_norm d a
  · simp

theorem sep_star (G : FocalChart m₁ m₂ m₃) (v₁ : Idx m₁ m₂ m₃ → ℂ) (δ : ℝ) : Sep (G.star_Q v₁ δ) := by
  intro t v v' l _ _ h
  show G.p t (v₁ + restr l (v - v₁)) l = G.p t (v₁ + restr l (v' - v₁)) l
  rw [show restr l (v - v₁) = restr l (v' - v₁) from funext fun a => by
    by_cases ha : listOf a = l
    · simp [restr, ha, h a ha]
    · simp [restr, ha]]

/-- the projection to `E` along `span(e_l)` -/
def projPi (hn : Nonempty3 m₁ m₂ m₃) : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.id - (eOfL : (Fin 3 → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)).comp
    (LinearMap.pi fun l => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)))

theorem projPi_apply (hn : Nonempty3 m₁ m₂ m₃) (d : Idx m₁ m₂ m₃ → ℂ) :
    projPi hn d = d - eOf (fun l => listSum l d) := rfl

theorem projPi_of_mem (hn : Nonempty3 m₁ m₂ m₃) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) : projPi hn v = v := by
  rw [projPi_apply, show (fun l => listSum l v) = 0 from funext fun l => listSum_of_mem_E hv l]
  simp [eOf]

theorem projPi_y (hn : Nonempty3 m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) : projPi hn (G.y t v) = v := by
  rw [FocalChart.y, map_add, map_smul, projPi_of_mem hn hv]
  have : projPi hn (∑ l, G.p t v l • eVec l) = 0 := by
    rw [projPi_apply]
    have e : (∑ l, G.p t v l • eVec l : Idx m₁ m₂ m₃ → ℂ) = eOf (G.p t v) := rfl
    rw [e, show (fun l => listSum l (eOf (G.p t v) : Idx m₁ m₂ m₃ → ℂ)) = G.p t v from
      funext fun l => listSum_eOf hn _ l, sub_self]
  rw [this, smul_zero, add_zero]

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- the base-point conditions on `(v₁, δ)` -/
structure StarOK (G : FocalChart m₁ m₂ m₃) (v₁ : Idx m₁ m₂ m₃ → ℂ) (δ : ℝ) : Prop where
  hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
  hδ : 0 < δ
  hδε : δ ≤ G.ε
  hδρ : ‖v₁ - G.v₀‖ + δ < G.ρ

theorem StarOK.ball (h : StarOK G v₁ δ) {v : Idx m₁ m₂ m₃ → ℂ} (hv : ‖v - v₁‖ < δ) (i : Fin 3) :
    ‖v₁ + restr i (v - v₁) - G.v₀‖ < G.ρ := by
  have h1 := norm_restr_le i (v - v₁)
  calc ‖v₁ + restr i (v - v₁) - G.v₀‖ = ‖(v₁ - G.v₀) + restr i (v - v₁)‖ := by congr 1; abel
    _ ≤ ‖v₁ - G.v₀‖ + ‖restr i (v - v₁)‖ := norm_add_le _ _
    _ < G.ρ := by linarith [h.hδρ]

theorem StarOK.ball' (h : StarOK G v₁ δ) {v : Idx m₁ m₂ m₃ → ℂ} (hv : ‖v - v₁‖ < δ) : ‖v - G.v₀‖ < G.ρ := by
  calc ‖v - G.v₀‖ = ‖(v₁ - G.v₀) + (v - v₁)‖ := by congr 1; abel
    _ ≤ ‖v₁ - G.v₀‖ + ‖v - v₁‖ := norm_add_le _ _
    _ < G.ρ := by linarith [h.hδρ]

theorem StarOK.mem_E (h : StarOK G v₁ δ) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (i : Fin 3) :
    v₁ + restr i (v - v₁) ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
  Submodule.add_mem _ h.hv₁ (restr_mem (Submodule.sub_mem _ hv h.hv₁) i)

/-- on `E` near `v₁`, the modified chart is the chart -/
theorem StarOK.p_eq (h : StarOK G v₁ δ) (hprod : FocalProduct G) {t : ℂ} (ht : ‖t‖ < δ)
    {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hvr : ‖v - v₁‖ < δ) :
    (G.star_Q v₁ δ).p t v = G.p t v := by
  funext i
  show G.p t (v₁ + restr i (v - v₁)) i = G.p t v i
  exact hprod t _ v i (lt_of_lt_of_le ht h.hδε) (h.mem_E hv i) hv (h.ball hvr i) (h.ball' hvr)
    (fun a ha => by simp [restr, ha])

theorem StarOK.y_eq (h : StarOK G v₁ δ) (hprod : FocalProduct G) {t : ℂ} (ht : ‖t‖ < δ)
    {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hvr : ‖v - v₁‖ < δ) :
    (G.star_Q v₁ δ).y t v = G.y t v := by
  simp only [FocalChart.y, h.p_eq hprod ht hv hvr]

/-- graph points of the modified chart are graph points of the chart -/
theorem StarOK.graphPoints_sub (h : StarOK G v₁ δ) (hprod : FocalProduct G) :
    (G.star_Q v₁ δ).graphPoints T ⊆ G.graphPoints T := by
  rintro _ ⟨t, v, ht0, ht, hv, hvr, rfl⟩
  refine ⟨t, v, ht0, lt_of_lt_of_le ht h.hδε, hv, h.ball' hvr, ?_⟩
  rw [h.y_eq hprod ht hv hvr]

/-- the modified chart is a focal chart, for `v₁` inside the locality radius and `δ` small -/
theorem isFocalChart_star (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hprod : FocalProduct G)
    {v₁ : Idx m₁ m₂ m₃ → ℂ} (hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    {R : ℝ} (hloc : ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - v₁‖ < R → (T.Lt t y').rank ≤ twoK T →
      ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ ∧ y' = G.y t v)
    {δ : ℝ} (hok : StarOK G v₁ δ) (hδ1 : δ ≤ R) : IsFocalChart T Rsp (G.star_Q v₁ δ) := by
  obtain ⟨-, hε, hρ, hhol, hp0, hrk, -⟩ := hG
  refine ⟨hv₁, hok.hδ, hok.hδ, ?_, ?_, ?_, ?_⟩
  · -- holomorphy
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [Metric.mem_ball, dist_eq_norm] at hv
    refine differentiableWithinAt_pi.2 fun i => ?_
    have hmem : (t, v₁ + restr i (v - v₁)) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le ht hok.hδε,
        by rw [Metric.mem_ball, dist_eq_norm]; exact hok.ball hv i⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ) := Metric.isOpen_ball.prod Metric.isOpen_ball
    have h1 := (differentiableAt_pi.1 ((hhol _ hmem).differentiableAt (hopen.mem_nhds hmem))) i
    have hrl : DifferentiableAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (q.1, v₁ + restr i (q.2 - v₁))) (t, v) := by
      refine differentiableAt_fst.prodMk ?_
      have hr : restr i = fun d : Idx m₁ m₂ m₃ → ℂ => (fun a => if listOf a = i then d a else 0) := rfl
      refine (differentiableAt_const _).add ?_
      rw [differentiableAt_pi]
      intro a
      simp only [restr]
      split_ifs
      · exact ((differentiableAt_pi.1 differentiableAt_snd) a).sub (differentiableAt_const _)
      · exact differentiableAt_const _
    exact (h1.comp (t, v) hrl).differentiableWithinAt
  · -- `p(0, ·) = −F`
    intro v hv l
    show G.p 0 (v₁ + restr l (v - v₁)) l = -Rsp.F l v
    rw [hp0 _ (hok.ball hv l), F_congr Rsp l (v' := v) (fun a ha => by simp [restr, ha])]
  · -- rank
    intro t v ht0 ht hv hvr
    rw [hok.y_eq hprod ht hv hvr]
    exact hrk t v ht0 (lt_of_lt_of_le ht hok.hδε) hv (hok.ball' hvr)
  · -- locality
    set C := ‖projPi (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) hn‖
    refine ⟨δ / (C + 1), div_pos hok.hδ (by positivity), fun t y' ht0 ht hy' hr => ?_⟩
    have hC : δ / (C + 1) ≤ R := by
      refine le_trans ?_ hδ1
      exact div_le_self hok.hδ.le (by linarith [norm_nonneg (projPi (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) hn)])
    obtain ⟨v, hv, hvr, rfl⟩ := hloc t y' ht0 (lt_of_lt_of_le ht hok.hδε) (lt_of_lt_of_le hy' hC) hr
    have hvv : ‖v - v₁‖ < δ := by
      have e : v - v₁ = projPi hn (G.y t v - v₁) := by
        rw [map_sub, projPi_y hn G t hv, projPi_of_mem hn hv₁]
      rw [e]
      calc ‖projPi hn (G.y t v - v₁)‖ ≤ C * ‖G.y t v - v₁‖ := (projPi hn).le_opNorm _
        _ ≤ C * (δ / (C + 1)) := by gcongr; exact hy'.le
        _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [hok.hδ, norm_nonneg (projPi (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) hn)]
    exact ⟨v, hv, hvv, (hok.y_eq hprod ht hv hvv).symm⟩

end S3Q
