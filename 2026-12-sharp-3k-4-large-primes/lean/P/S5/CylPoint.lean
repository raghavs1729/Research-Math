import P.S5.CylAlg

/-!
# S5/CylPoint — a point of maximal rank on the cylinder `f_i = 0`; the field `cylinder`

The focal chart's locality (`IsFocalChart`, last clause: near `v₀`, for small `t ≠ 0`, rank `≤ 2K` only on
the graph) gives the point. Take the graph point `y = y(t, v₀)` and `y' = y + s·e_j` (`j ≠ i`, `s ≠ 0`
small): writing `D = E ⊕ span(e_1, e_2, e_3)`, `y'` is not of the form `y(t, v')`, `v' ∈ E`; so
`rank L_t(y') > 2K`; ranks are even and at most `2r = 2K + 2` (claim (1)), so the rank is `2r`. List
`i` of `y'` is that of the graph point, where `f_i` vanishes. `cylinder_of_point` (CylAlg) then gives
`CylinderRank'` (w2-a7, Lemma (focaleq)(b) maximal rank; the source's route through the Gauss map
fibres is not needed for this half).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

theorem sum_first (m : ℕ) (h : 0 < m) : ∑ k : Fin m, (if (k : ℕ) = 0 then (1 : ℂ) else 0) = 1 := by
  rw [Finset.sum_eq_single ⟨0, h⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext h'))
    (fun h' => absurd (Finset.mem_univ _) h')]
  simp

theorem listSum_eVec (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (l l' : Fin 3) :
    listSum l (eVec l' : Idx m₁ m₂ m₃ → ℂ) = if l = l' then 1 else 0 := by
  change ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), eVec l' v = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  fin_cases l <;> fin_cases l' <;> simp [listOf, eVec, sum_first _ h₁, sum_first _ h₂, sum_first _ h₃]

theorem norm_eVec_le (l : Fin 3) : ‖(eVec l : Idx m₁ m₂ m₃ → ℂ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
  fin_cases l <;> rcases a with a | a | a <;> simp only [eVec] <;> (try split_ifs) <;> simp <;> (split_ifs <;> simp)

theorem eVec_listOf_ne (l : Fin 3) (a : Idx m₁ m₂ m₃) (h : listOf a ≠ l) :
    (eVec l : Idx m₁ m₂ m₃ → ℂ) a = 0 := by
  fin_cases l <;> rcases a with a | a | a <;> simp_all [eVec, listOf]

/-- **a point of maximal rank on the cylinder `f_i = 0`** -/
theorem exists_cyl_point (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3)
    (h1 : twoR MM.T = twoK MM.T + 2) :
    ∃ (z₀ : ℂ) (x₀ : Idx m₁ m₂ m₃ → ℂ), z₀ ≠ 0 ∧ evalZX (z₀, x₀) (S3.f i) = 0 ∧
      (omegaAt MM.T z₀ x₀).rank = twoR MM.T := by
  classical
  set G := S3.G
  obtain ⟨hv₀, hε, hρ, hdiff, -, -, δ, hδ, hloc⟩ := S3.hG
  obtain ⟨hc₁, hc₂, hc₃⟩ := MM.counts
  have hE : ∀ l : Fin 3, ∀ l' : Fin 3, listSum l (eVec l' : Idx m₁ m₂ m₃ → ℂ) = if l = l' then 1 else 0 :=
    listSum_eVec (by omega) (by omega) (by omega)
  set j : Fin 3 := i + 1
  have hji : j ≠ i := by fin_cases i <;> decide
  -- continuity of `t ↦ y(t, v₀)` at `0`
  have hp : ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) (0, G.v₀) :=
    hdiff.continuousOn.continuousAt (IsOpen.mem_nhds (Metric.isOpen_ball.prod Metric.isOpen_ball)
      ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hρ⟩)
  have hpl : ∀ l, ContinuousAt (fun t : ℂ => G.p t G.v₀ l) 0 := fun l =>
    (continuous_apply l).continuousAt.comp
      (ContinuousAt.comp (f := fun t : ℂ => (t, G.v₀)) hp (continuousAt_id.prodMk continuousAt_const))
  have hcont : ContinuousAt (fun t : ℂ => G.y t G.v₀) 0 := by
    simp only [FocalChart.y, Fin.sum_univ_three]
    exact continuousAt_const.add (continuousAt_id.smul
      ((((hpl 0).smul continuousAt_const).add ((hpl 1).smul continuousAt_const)).add
        ((hpl 2).smul continuousAt_const)))
  have hy0 : G.y 0 G.v₀ = G.v₀ := by simp [FocalChart.y]
  obtain ⟨η, hη, hηy⟩ := Metric.continuousAt_iff.mp hcont (δ / 2) (by positivity)
  set τ : ℝ := min η G.ε / 2
  have hτ0 : 0 < τ := by positivity
  have hτη : τ < η := by have := min_le_left η G.ε; simp only [τ]; linarith
  have hτε : τ < G.ε := by have := min_le_right η G.ε; simp only [τ]; linarith
  set t : ℂ := (τ : ℂ)
  have htn : ‖t‖ = τ := by simp [t, abs_of_pos hτ0]
  set s : ℂ := ((δ / 4 : ℝ) : ℂ)
  have hs0 : s ≠ 0 := by simp [s]; exact hδ.ne'
  set y' := G.y t G.v₀ + s • eVec j
  have hy'δ : ‖y' - G.v₀‖ < δ := by
    have h1' : ‖G.y t G.v₀ - G.v₀‖ < δ / 2 := by
      have := hηy (x := t) (by rw [dist_zero_right, htn]; exact hτη)
      rwa [hy0, dist_eq_norm] at this
    have h2' : ‖s • (eVec j : Idx m₁ m₂ m₃ → ℂ)‖ ≤ δ / 4 := by
      rw [norm_smul]
      have : ‖s‖ = δ / 4 := by simp [s, abs_of_pos hδ]
      rw [this]
      nlinarith [norm_eVec_le (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) j]
    calc ‖y' - G.v₀‖ = ‖(G.y t G.v₀ - G.v₀) + s • eVec j‖ := by congr 1; simp only [y']; abel
      _ ≤ ‖G.y t G.v₀ - G.v₀‖ + ‖s • (eVec j : Idx m₁ m₂ m₃ → ℂ)‖ := norm_add_le _ _
      _ < δ := by linarith
  -- `y'` is off the graph
  have hgt : twoK MM.T < (MM.T.Lt t y').rank := by
    by_contra hle
    push Not at hle
    obtain ⟨v', hv'E, -, hy'⟩ := hloc t y' (by rw [htn]; exact hτ0) (by rw [htn]; exact hτε) hy'δ hle
    have hz : ∀ (v : Idx m₁ m₂ m₃ → ℂ), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
        ∀ l, listSum l v = 0 := fun v hv => (mem_zeroSum_iff v).mp hv
    -- the list sums
    have E1 : ∀ l, t * G.p t G.v₀ l + s * (if l = j then 1 else 0) = t * G.p t v' l := by
      intro l
      have := congrArg (listSum l) hy'
      have hv0' : ∀ l, listSum l G.v₀ = 0 := fun l => hz _ hv₀ l
      simp only [y', FocalChart.y, map_add, map_smul, map_sum, smul_eq_mul, hE, hv0',
        hz _ hv'E] at this
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        zero_add] at this
      convert this using 2
      split_ifs <;> simp
    -- so `v' = v₀`
    have hv : v' = G.v₀ := by
      funext a
      have ha := congrFun hy' a
      simp only [y', FocalChart.y, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        Fin.sum_univ_three] at ha
      have hej : (eVec j : Idx m₁ m₂ m₃ → ℂ) a = ∑ l : Fin 3, (if l = j then 1 else 0) * eVec l a := by
        simp [Finset.sum_ite_eq']
      rw [Fin.sum_univ_three] at hej
      have e0 := E1 0
      have e1 := E1 1
      have e2 := E1 2
      linear_combination -ha + s * hej + eVec 0 a * e0 + eVec 1 a * e1 + eVec 2 a * e2
    have := E1 j
    rw [hv, if_pos rfl, mul_one] at this
    exact hs0 (by linear_combination this)
  -- the point
  set x₀ : Idx m₁ m₂ m₃ → ℂ := fun a => Complex.exp (t * MM.T.startOf a) * y' a
  refine ⟨Complex.exp t, x₀, Complex.exp_ne_zero _, ?_, ?_⟩
  · obtain ⟨⟨hO, hiff⟩, -⟩ := S3.hf i
    have hvan := (hiff (S3.f i) hO).mpr dvd_rfl
    have hgr : (Complex.exp t, fun a => Complex.exp (t * (MM.T.startOf a : ℂ)) * G.y t G.v₀ a) ∈
        G.graphPoints MM.T :=
      ⟨t, G.v₀, by rw [htn]; exact hτ0, by rw [htn]; exact hτε, hv₀, by simp; exact hρ, rfl⟩
    rw [evalZX_congr_list' hO _ (x' := fun a => Complex.exp (t * (MM.T.startOf a : ℂ)) * G.y t G.v₀ a)
      fun a ha => ?_]
    · exact hvan _ hgr
    · simp only [x₀, y', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        eVec_listOf_ne j a (by rw [ha]; exact hji.symm), mul_zero, add_zero]
  · have hr := rank_omega_exp MM.T t y'
    have hle := rank_omegaAt_le MM.T (Complex.exp t) (Complex.exp_ne_zero _) x₀
    have hs := (contract_altExtend_alt (fun i j k => Complex.exp t ^ (-(MM.T.K i j k))) x₀)
    have hev := even_rank_of_alt (omegaAt MM.T (Complex.exp t) x₀) (fun v => hs.1 v) (fun v w => hs.2 v w)
    have h2 := twoR_eq_two_mul MM.T
    obtain ⟨k, hk⟩ := hev
    change (omegaAt MM.T (Complex.exp t) x₀).rank = _ at hr
    omega

/-- **the field `cylinder`** (`CylinderRank'`), from claim (1) -/
theorem cylinderRank'_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3)
    (h1 : twoR MM.T = twoK MM.T + 2) : CylinderRank' MM S3 i := by
  obtain ⟨z₀, x₀, hz₀, hf₀, hr₀⟩ := exists_cyl_point MM S3 i h1
  obtain ⟨g, hgO, hgH, hfg, hg⟩ := cylinder_of_point MM.T i (S3.f i) z₀ x₀ hz₀ hf₀ hr₀
  exact ⟨g, hgO, hgH, hfg, fun z x hz _ hgz => hg z x hz hgz⟩

end Circle.S5c
