import P.S45.BranchLibQBase
import P.S45.BranchLibQProjNonzero

/-!
# The projected chart and its irreducible equation (B3.8)

`phiL l` is the graph map followed by the projection to the coordinates `z, x_l`. At every parameter point its
differential has rank `card (z, x_l) − 1 = m_l`: at least `m_l` because the coordinates `z = e^t` and `x_a = e^{t b_a} w_a`
(`a` a non-representative of list `l`) are independent functions of the parameters (`rank_phiL_ge`), at most `m_l`
because a nonzero polynomial vanishes on the image (`exists_projPoly`). The library fact L3 + M9
(`exists_irreducible_vanishingIdeal'`) then gives one irreducible equation (`exists_projEq_irred`).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)

instance instFintypeSL (l : Fin 3) : Fintype (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := Fintype.ofFinite _

/-- the graph map projected to `z, x_l` -/
def phiL (l : Fin 3) (q : ℂ × (NRi hn → ℂ)) : sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l → ℂ :=
  fun o => gMap T hn G q o.1

theorem differentiableOn_phiL
    (hhol : DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
      (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ)) (l : Fin 3) :
    DifferentiableOn ℂ (phiL T hn G l) (gU hn G) := by
  intro q hq
  have h := differentiableOn_gMap T hn G hhol q hq
  rw [differentiableWithinAt_pi] at h ⊢
  exact fun o => h o.1

theorem eval_phiL (l : Fin 3) (q : ℂ × (NRi hn → ℂ)) (g : MvPolynomial (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ℂ) :
    eval (phiL T hn G l q) g = eval (gMap T hn G q) (rename Subtype.val g) := by
  rw [eval_rename]; rfl

/-- a non-representative coordinate of the graph does not involve `p` -/
theorem gMap_nr (q : ℂ × (NRi hn → ℂ)) (a : Idx m₁ m₂ m₃) (ha : ¬ IsRep hn a) :
    gMap T hn G q (some a) = Complex.exp (q.1 * (T.startOf a : ℂ)) * q.2 ⟨a, ha⟩ := by
  show Complex.exp (q.1 * (T.startOf a : ℂ)) * G.y q.1 (gE hn ℂ *ᵥ q.2) a = _
  congr 1
  have h0 : ∀ j : Fin 3, (eVec j : Idx m₁ m₂ m₃ → ℂ) a = 0 := by
    intro j
    rw [eVec_eq_single hn, Pi.single_apply, if_neg]
    intro h; apply ha; unfold IsRep; rw [h, listOf_rep]
  simp only [FocalChart.y, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h0, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact gE_mulVec_nr hn q.2 ⟨a, ha⟩

/-- the representative coordinate of `z, x_l` -/
def oRep (l : Fin 3) : sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l := ⟨some (rep hn l), listOf_rep hn l⟩

theorem card_sL_ne (l : Fin 3) :
    Fintype.card {o : sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l // ¬ (o = oRep hn l)} + 1 =
      Fintype.card (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := Fintype.card_pos_iff.2 ⟨oRep hn l⟩
  omega

/-- **the differential has rank at least `m_l`** -/
theorem rank_phiL_ge
    (hhol : DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
      (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ)) (l : Fin 3) {x₀ : ℂ × (NRi hn → ℂ)} (hx₀ : x₀ ∈ gU hn G) :
    Fintype.card (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ≤
      finrank ℂ (LinearMap.range (fderiv ℂ (phiL T hn G l) x₀).toLinearMap) + 1 := by
  classical
  set L := fderiv ℂ (phiL T hn G l) x₀
  set S' := {o : sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l // ¬ (o = oRep hn l)}
  have hdiff : ∀ o, DifferentiableAt ℂ (fun q => phiL T hn G l q o) x₀ := by
    have h := (differentiableOn_phiL T hn G hhol l x₀ hx₀).differentiableAt ((isOpen_gU hn G).mem_nhds hx₀)
    exact fun o => differentiableAt_pi.1 h o
  have hL : ∀ v o, L v o = fderiv ℂ (fun q => phiL T hn G l q o) x₀ v := by
    intro v o
    have h := fderiv_pi (𝕜 := ℂ) (φ := fun o q => phiL T hn G l q o) (x := x₀) hdiff
    rw [show L = fderiv ℂ (fun q o => phiL T hn G l q o) x₀ from rfl, h]; rfl
  -- the coordinate `z`
  have hnone : ∀ v, L v ⟨none, trivial⟩ = Complex.exp x₀.1 * v.1 := by
    intro v
    rw [hL]
    have h : HasFDerivAt (fun q : ℂ × (NRi hn → ℂ) => phiL T hn G l q ⟨none, trivial⟩)
        (Complex.exp x₀.1 • ContinuousLinearMap.fst ℂ ℂ (NRi hn → ℂ)) x₀ :=
      (Complex.hasDerivAt_exp x₀.1).comp_hasFDerivAt x₀ (hasFDerivAt_fst)
    rw [h.fderiv]; rfl
  -- the non-representative coordinates of list `l`
  have hnr : ∀ v (a : Idx m₁ m₂ m₃) (ha : ¬ IsRep hn a) (hal : listOf a = l),
      L v ⟨some a, hal⟩ = Complex.exp (x₀.1 * (T.startOf a : ℂ)) *
        ((T.startOf a : ℂ) * v.1 * x₀.2 ⟨a, ha⟩ + v.2 ⟨a, ha⟩) := by
    intro v a ha hal
    rw [hL]
    have e : (fun q : ℂ × (NRi hn → ℂ) => phiL T hn G l q ⟨some a, hal⟩) =
        fun q => Complex.exp (q.1 * (T.startOf a : ℂ)) * q.2 ⟨a, ha⟩ := funext fun q => gMap_nr T hn G q a ha
    have h1 : HasFDerivAt (fun q : ℂ × (NRi hn → ℂ) => Complex.exp (q.1 * (T.startOf a : ℂ)))
        (Complex.exp (x₀.1 * (T.startOf a : ℂ)) • ((T.startOf a : ℂ) • ContinuousLinearMap.fst ℂ ℂ (NRi hn → ℂ))) x₀ := by
      have h2 : HasFDerivAt (fun q : ℂ × (NRi hn → ℂ) => q.1 * (T.startOf a : ℂ))
          ((T.startOf a : ℂ) • ContinuousLinearMap.fst ℂ ℂ (NRi hn → ℂ)) x₀ := by
        have := (hasFDerivAt_fst (p := x₀) (𝕜 := ℂ)).mul_const (T.startOf a : ℂ)
        convert this using 1
      exact (Complex.hasDerivAt_exp _).comp_hasFDerivAt x₀ h2
    have h3 : HasFDerivAt (fun q : ℂ × (NRi hn → ℂ) => q.2 ⟨a, ha⟩)
        ((ContinuousLinearMap.proj (⟨a, ha⟩ : NRi hn)).comp (ContinuousLinearMap.snd ℂ ℂ (NRi hn → ℂ))) x₀ :=
      ((ContinuousLinearMap.proj (⟨a, ha⟩ : NRi hn)).comp (ContinuousLinearMap.snd ℂ ℂ (NRi hn → ℂ))).hasFDerivAt
    have h4 : HasFDerivAt (fun q : ℂ × (NRi hn → ℂ) => Complex.exp (q.1 * (T.startOf a : ℂ)) * q.2 ⟨a, ha⟩) _ x₀ :=
      h1.mul h3
    rw [e, h4.fderiv]
    simp
    ring
  -- surjectivity onto the coordinates other than the representative
  set π : (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l → ℂ) →ₗ[ℂ] (S' → ℂ) := LinearMap.funLeft ℂ ℂ Subtype.val
  have hsurj : Function.Surjective (π ∘ₗ L.toLinearMap) := by
    intro g
    have hne : ¬ ((⟨none, trivial⟩ : sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) = oRep hn l) := by
      intro h; cases congrArg Subtype.val h
    set τ := g ⟨⟨none, trivial⟩, hne⟩ / Complex.exp x₀.1
    have hS : ∀ (b : NRi hn) (hb : listOf b.1 = l),
        ¬ ((⟨some b.1, hb⟩ : sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) = oRep hn l) := by
      intro b hb h
      have h1 : b.1 = rep hn l := Option.some.inj (congrArg Subtype.val h)
      apply b.2; unfold IsRep; rw [h1, listOf_rep]
    refine ⟨(τ, fun b => if hb : listOf b.1 = l then
      g ⟨⟨some b.1, hb⟩, hS b hb⟩ / Complex.exp (x₀.1 * (T.startOf b.1 : ℂ)) -
        (T.startOf b.1 : ℂ) * τ * x₀.2 b else 0), ?_⟩
    funext ⟨⟨o, ho⟩, hor⟩
    show L _ ⟨o, ho⟩ = g ⟨⟨o, ho⟩, hor⟩
    rcases o with _ | a
    · rw [hnone]; simp only [τ]; field_simp
    · have hal : listOf a = l := ho
      have ha : ¬ IsRep hn a := fun h => hor (Subtype.ext (by
        show some a = some (rep hn l); rw [h, hal]))
      rw [hnr _ a ha hal]
      simp only [hal, dite_true]
      field_simp
      ring
  have h1 : finrank ℂ (LinearMap.range (π ∘ₗ L.toLinearMap)) = Fintype.card S' := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]
  have h2 : finrank ℂ (LinearMap.range (π ∘ₗ L.toLinearMap)) ≤
      finrank ℂ (LinearMap.range L.toLinearMap) := by
    rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
  have h3 : Fintype.card S' + 1 = Fintype.card (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := by
    convert card_sL_ne hn l
  omega

/-- **one irreducible equation for the projected graph** -/
theorem exists_projEq_irred (hU : True) (MM : TrioN m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hb4 : bDs MM.T ≤ bEs MM.T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) (l : Fin 3) :
    ∃ f : MvPolynomial (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ℂ, Irreducible f ∧
      vanishingIdeal ℂ (phiL MM.T (nonempty3_of_MM MM) G l '' gU (nonempty3_of_MM MM) G) = Ideal.span {f} := by
  classical
  set hn := nonempty3_of_MM MM
  obtain ⟨q, hq0, hqI⟩ := exists_projPoly hU MM Rsp hb4 G hG l
  obtain ⟨hv₀, hε, hρ, hhol, -, -, -⟩ := hG
  obtain ⟨x₀, hx₀⟩ := gU_nonempty hn G hv₀ hε hρ
  have hgU := gPts_eq MM.T hn G
  have hvan : ∀ x ∈ gU hn G, eval (phiL MM.T hn G l x) q = 0 := by
    intro x hx
    rw [eval_phiL]
    have := (mem_vanishingIdeal_iff.1 hqI) _ (show gMap MM.T hn G x ∈ gPts MM.T G by rw [hgU]; exact ⟨x, hx, rfl⟩)
    exact this
  have hdφ := differentiableOn_phiL MM.T hn G hhol l
  refine exists_irreducible_vanishingIdeal' (isOpen_gU hn G) (isPreconnected_gU hn G) hdφ hx₀ ?_ hq0 hvan
  apply le_antisymm _ (rank_phiL_ge MM.T hn G hhol l hx₀)
  -- the differential is not surjective
  by_contra hlt
  push Not at hlt
  set L := fderiv ℂ (phiL MM.T hn G l) x₀
  have hle : finrank ℂ (LinearMap.range L.toLinearMap) ≤
      Fintype.card (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := by
    have := Submodule.finrank_le (LinearMap.range L.toLinearMap)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have htop : LinearMap.range L.toLinearMap = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]; omega
  apply hq0
  refine CirclePlan.Curve.eq_zero_of_eventually_eval_eq_zero q
    ((hdφ.differentiableAt ((isOpen_gU hn G).mem_nhds hx₀)).hasFDerivAt) (LinearMap.range_eq_top.1 htop) ?_
  filter_upwards [(isOpen_gU hn G).mem_nhds hx₀] with x hx
  exact hvan x hx

end S3Q
