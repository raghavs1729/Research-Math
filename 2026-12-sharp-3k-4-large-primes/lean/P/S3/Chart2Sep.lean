import P.S3.Chart1Final
import P.S3.FocalProductProof
import P.Fuchs.UnitaryTest

/-!
# S3/Chart2Sep — a separated focal chart with the same graph (`ChartSep` everywhere)

`S3.G16.ChartSep G` asks separation for ALL `t, v, v'`; `IsFocalChart` constrains `G.p` only on the box, so
it is not a consequence of `IsFocalChart` (finding, see STATE). Here: from any focal chart `G` the chart
`sepChart G` with `p'(t, v, l) = p(t, σ_l v, l)`, `σ_l v` = `v` on list `l` and `v₀` on the other lists. It is
separated everywhere by construction (`chartSep_sepChart`), and agrees with `G` on `box ∩ E` by the product structure
(`focalProduct_proof`, B3.3–B3.4, needs claim (4) `bDs ≤ bEs`; `UnitaryRankBound` is `Fuchs.unitaryRankBound`), hence
is again a focal chart with the same graph points (**`exists_sepChart`**).
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ}

/-- `v` on list `l`, `v₀` elsewhere -/
def sigmaL (v₀ v : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => if listOf a = l then v a else v₀ a

/-- the separated chart -/
def sepChart (G : FocalChart m₁ m₂ m₃) : FocalChart m₁ m₂ m₃ :=
  ⟨G.v₀, G.ε, G.ρ, fun t v l => G.p t (sigmaL G.v₀ v l) l⟩

theorem sigmaL_mem {v₀ v : Idx m₁ m₂ m₃ → ℂ} (h₀ : v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (l : Fin 3) :
    sigmaL v₀ v l ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  rw [Fuchs.mem_zeroSum_iff'] at h₀ hv ⊢
  intro m
  by_cases h : m = l
  · subst h
    rw [← hv m]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [sigmaL, if_pos (Finset.mem_filter.1 ha).2]
  · rw [← h₀ m]
    refine Finset.sum_congr rfl fun a ha => ?_
    have : listOf a ≠ l := fun e => h ((Finset.mem_filter.1 ha).2.symm.trans e)
    simp only [sigmaL, if_neg this]

theorem norm_sigmaL_sub (v₀ v : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) : ‖sigmaL v₀ v l - v₀‖ ≤ ‖v - v₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  simp only [sigmaL, Pi.sub_apply]
  split_ifs
  · exact norm_le_pi_norm (v - v₀) a
  · simp

theorem sigmaL_agree (v₀ v : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) : ∀ a, listOf a = l → sigmaL v₀ v l a = v a :=
  fun a ha => by simp [sigmaL, ha]

theorem sigmaL_congr (v₀ : Idx m₁ m₂ m₃ → ℂ) {v v' : Idx m₁ m₂ m₃ → ℂ} {l : Fin 3}
    (h : ∀ a, listOf a = l → v a = v' a) : sigmaL v₀ v l = sigmaL v₀ v' l := by
  funext a; simp only [sigmaL]; split_ifs with ha
  · exact h a ha
  · rfl

theorem differentiable_sigmaL (v₀ : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) :
    Differentiable ℂ (fun v : Idx m₁ m₂ m₃ → ℂ => sigmaL v₀ v l) := by
  rw [differentiable_pi]
  intro a
  simp only [sigmaL]
  split_ifs
  · exact differentiable_apply a
  · exact differentiable_const _

/-- separated everywhere -/
theorem chartSep_sepChart (G : FocalChart m₁ m₂ m₃) : G16.ChartSep (sepChart G) := by
  intro t v v' l _ _ h
  show G.p t (sigmaL G.v₀ v l) l = G.p t (sigmaL G.v₀ v' l) l
  rw [sigmaL_congr G.v₀ h]

/-- `F_l` sees only list `l` -/
theorem F_congr (Rsp : SeparatedResponse m₁ m₂ m₃) {l : Fin 3} {v v' : Idx m₁ m₂ m₃ → ℂ}
    (h : ∀ a, listOf a = l → v a = v' a) : Rsp.F l v = Rsp.F l v' := by
  have hn : ∀ c ∈ (Rsp.num l).support, ∀ a, c a ≠ 0 → listOf a = l := fun c hc =>
    Rsp.local_vars l c (Finset.mem_union_left _ hc)
  have hd : ∀ c ∈ (Rsp.den l).support, ∀ a, c a ≠ 0 → listOf a = l := fun c hc =>
    Rsp.local_vars l c (Finset.mem_union_right _ hc)
  simp only [SeparatedResponse.F, eval_congr_list hn h, eval_congr_list hd h]

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- agreement on `box ∩ E` from the product structure -/
theorem sepChart_p (hprod : FocalProduct G) (hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (ht : ‖t‖ < G.ε) (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hvρ : ‖v - G.v₀‖ < G.ρ) : (sepChart G).p t v = G.p t v := by
  funext l
  exact hprod t (sigmaL G.v₀ v l) v l ht (sigmaL_mem hv₀ hv l) hv
    (lt_of_le_of_lt (norm_sigmaL_sub _ _ _) hvρ) hvρ (sigmaL_agree _ _ _)

theorem sepChart_y (hprod : FocalProduct G) (hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (ht : ‖t‖ < G.ε) (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hvρ : ‖v - G.v₀‖ < G.ρ) : (sepChart G).y t v = G.y t v := by
  simp only [FocalChart.y]
  rw [sepChart_p hprod hv₀ ht hv hvρ]

theorem isFocalChart_sepChart (hG : IsFocalChart T Rsp G) (hprod : FocalProduct G) :
    IsFocalChart T Rsp (sepChart G) := by
  obtain ⟨hv₀, hε, hρ, hhol, hp0, hrk, δ, hδ, hloc⟩ := hG
  refine ⟨hv₀, hε, hρ, ?_, ?_, ?_, δ, hδ, ?_⟩
  · -- holomorphy on the box
    rw [differentiableOn_pi]
    intro l
    have hmaps : MapsTo (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (tv.1, sigmaL G.v₀ tv.2 l))
        (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ) (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ) := by
      intro tv htv
      refine ⟨htv.1, ?_⟩
      have := htv.2
      rw [Metric.mem_ball, dist_eq_norm] at this ⊢
      exact lt_of_le_of_lt (norm_sigmaL_sub _ _ _) this
    have hd : DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (tv.1, sigmaL G.v₀ tv.2 l))
        (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ) :=
      (differentiable_fst.prodMk ((differentiable_sigmaL G.v₀ l).comp differentiable_snd)).differentiableOn
    exact (differentiableOn_pi.1 hhol l).comp hd hmaps
  · intro v hv l
    show G.p 0 (sigmaL G.v₀ v l) l = -Rsp.F l v
    rw [hp0 _ (lt_of_le_of_lt (norm_sigmaL_sub _ _ _) hv) l, F_congr Rsp (sigmaL_agree G.v₀ v l)]
  · intro t v h1 h2 hv hvρ
    show (T.Lt t ((sepChart G).y t v)).rank = twoK T
    rw [sepChart_y hprod hv₀ h2 hv hvρ]
    exact hrk t v h1 h2 hv hvρ
  · intro t y' h1 h2 hy hr
    obtain ⟨v, hv, hvρ, rfl⟩ := hloc t y' h1 h2 hy hr
    exact ⟨v, hv, hvρ, (sepChart_y hprod hv₀ h2 hv hvρ).symm⟩

/-- **a separated focal chart with the same data and graph** -/
theorem exists_sepChart (MM : MatchedMinimum m₁ m₂ m₃) (hb4 : bDs MM.T ≤ bEs MM.T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) :
    ∃ G' : FocalChart m₁ m₂ m₃, IsFocalChart MM.T Rsp G' ∧ G16.ChartSep G' ∧
      G'.v₀ = G.v₀ ∧ G'.ε = G.ε ∧ G'.ρ = G.ρ ∧
      (∀ t v, ‖t‖ < G.ε → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - G.v₀‖ < G.ρ →
        G'.p t v = G.p t v) ∧
      G'.graphPoints MM.T = G.graphPoints MM.T := by
  have hprod := focalProduct_proof Fuchs.unitaryRankBound MM Rsp hb4 G hG
  have hv₀ := hG.1
  refine ⟨sepChart G, isFocalChart_sepChart hG hprod, chartSep_sepChart G, rfl, rfl, rfl,
    fun t v ht hv hvρ => sepChart_p hprod hv₀ ht hv hvρ, ?_⟩
  ext pt
  constructor
  · rintro ⟨t, v, h1, h2, hv, hvρ, rfl⟩
    exact ⟨t, v, h1, h2, hv, hvρ, by rw [sepChart_y hprod hv₀ h2 hv hvρ]⟩
  · rintro ⟨t, v, h1, h2, hv, hvρ, rfl⟩
    exact ⟨t, v, h1, h2, hv, hvρ, by rw [sepChart_y hprod hv₀ h2 hv hvρ]⟩

end S3.CZ
