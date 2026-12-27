import P.S3.ProjRank
import P.Curve.Homog

/-!
# B3.8 `projectedEquations` (positiveorbit.md l.259–277)

For each list `l`, `f l = rename (f₀ l)` with `f₀ l` the irreducible generator of the vanishing ideal of the projected
chart (`exists_projEq_irred`):
* `IsProjEq`: polynomials in `z, x_l` vanish on the graph iff `f₀ l` divides them (vanishing ideal = `(f₀ l)`);
* irreducible: prime in a UFD, and `rename` along a subtype preserves primes (mathlib `prime_rename_iff`);
* Laurent-primitive: a factor `z` or `z − c` would vanish on the graph, but `z = e^t` takes two values;
* `HomogX`: `f l` divides `f l(z, 2x)` (library `homogX_of_dvd_scale`), since the graph is a cone near the base point
  (locality of the focal chart: `λ y` is again a graph point for `λ` near `1`) and the identity theorem.

`projectedEquations` has no hypothesis giving the product structure of the graph, which the
source uses ("by the product graphs"); here it enters as claim (4), `hb4 : bDs ≤ bEs`.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {m₁ m₂ m₃ : ℕ}

theorem onlyList_rename (l : Fin 3) (g : MvPolynomial (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ℂ) :
    OnlyList l (rename Subtype.val g) := by
  classical
  intro c hc a ha
  have h1 : some a ∈ (rename Subtype.val g).vars := (mem_vars_iff_mem_support _).2 ⟨c, hc, Finsupp.mem_support_iff.2 ha⟩
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ h1)
  have := o.2
  rw [ho] at this
  exact this

theorem exists_rename_of_onlyList (l : Fin 3) {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : OnlyList l g) :
    ∃ g' : MvPolynomial (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ℂ, g = rename Subtype.val g' := by
  classical
  obtain ⟨g', hg'⟩ := exists_rename_eq_of_vars_subset_range g
    (Subtype.val : sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l → ZX m₁ m₂ m₃) Subtype.val_injective (by
    intro o ho
    obtain ⟨c, hc, hoc⟩ := (mem_vars_iff_mem_support _).1 ho
    refine ⟨⟨o, ?_⟩, rfl⟩
    rcases o with _ | a
    · trivial
    · exact hg c hc a (Finsupp.mem_support_iff.1 hoc))
  exact ⟨g', hg'.symm⟩

theorem dvd_rename_iff {σ : Type*} {s : Set σ} (f g : MvPolynomial s ℂ) :
    rename Subtype.val f ∣ rename Subtype.val g ↔ f ∣ g := by
  constructor
  · intro h
    have := map_dvd (killCompl (Subtype.val_injective (p := (· ∈ s)))) h
    rwa [killCompl_rename_app, killCompl_rename_app] at this
  · exact map_dvd (rename Subtype.val)

variable (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)

theorem vanish_iff (l : Fin 3) (g : MvPolynomial (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ℂ) :
    (∀ pt ∈ G.graphPoints T, evalZX pt (rename Subtype.val g) = 0) ↔
      g ∈ vanishingIdeal ℂ (phiL T hn G l '' gU hn G) := by
  have hgU := gPts_eq T hn G
  constructor
  · rintro h _ ⟨q, hq, rfl⟩
    obtain ⟨pt, hpt, he⟩ : gMap T hn G q ∈ gPts T G := by rw [hgU]; exact ⟨q, hq, rfl⟩
    have h1 := h pt hpt
    have h2 : eval (phiL T hn G l q) g = evalZX pt (rename Subtype.val g) := by
      rw [eval_phiL, evalZX_eq]; exact congrArg (fun x => eval x (rename Subtype.val g)) he.symm
    show eval (phiL T hn G l q) g = 0
    rw [h2, h1]
  · intro h pt hpt
    have hp : (fun o => Option.elim o pt.1 pt.2) ∈ gPts T G := ⟨pt, hpt, rfl⟩
    rw [hgU] at hp
    obtain ⟨q, hq, he⟩ := hp
    rw [evalZX_eq, ← he, ← eval_phiL]
    exact (mem_vanishingIdeal_iff.1 h) _ ⟨q, hq, rfl⟩

/-- a polynomial taking two different values is not a unit -/
theorem not_isUnit_of_eval {σ : Type*} {p : MvPolynomial σ ℂ} {x y : σ → ℂ} (h : eval x p ≠ eval y p) :
    ¬ IsUnit p := by
  intro hu
  obtain ⟨c, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
  simp at h

/-- a non-unit factor of an irreducible polynomial is the polynomial up to a nonzero constant -/
theorem eq_mul_C_of_dvd {σ : Type*} {F g : MvPolynomial σ ℂ} (hF : Irreducible F) (hg : g ∣ F) (hgu : ¬ IsUnit g) :
    ∃ c : ℂ, c ≠ 0 ∧ F = g * C c := by
  obtain ⟨r, hr⟩ := hg
  rcases hF.isUnit_or_isUnit hr with h | h
  · exact absurd h hgu
  · obtain ⟨c, hc, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 h
    exact ⟨c, hc.ne_zero, hr⟩

/-- the graph point with real parameter `t` over the base point -/
theorem graphPoint_real (hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hρ : 0 < G.ρ) {t : ℝ}
    (ht : 0 < t) (htε : t < G.ε) :
    ((Complex.exp t), fun a => Complex.exp ((t : ℂ) * (T.startOf a : ℂ)) * G.y t G.v₀ a) ∈ G.graphPoints T :=
  ⟨t, G.v₀, by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht,
    by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact htε, hv₀, by rw [sub_self, norm_zero]; exact hρ, rfl⟩

/-- the scaling weights: `0` on `z`, `1` on `x` -/
def wXZ : ZX m₁ m₂ m₃ → ℕ := fun o => Option.elim o 0 fun _ => 1

/-- **B3.8** -/
theorem projectedEquations_of (hU : UnitaryRankBound) (MM : MatchedMinimum m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hb4 : bDs MM.T ≤ bEs MM.T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) :
    ∃ f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∀ l,
      IsProjEq (G.graphPoints MM.T) l (f l) ∧ Irreducible (f l) ∧ LaurentPrimitive (f l) ∧
        HomogX (f l) := by
  classical
  set T := MM.T
  set hn := nonempty3_of_MM MM
  choose f₀ hf₀ hI using fun l => exists_projEq_irred hU MM Rsp hb4 G hG l
  refine ⟨fun l => rename Subtype.val (f₀ l), fun l => ?_⟩
  obtain ⟨hv₀, hε, hρ, hhol, -, hrk, δL, hδL, hloc⟩ := hG
  set F := rename Subtype.val (f₀ l)
  -- IsProjEq
  have hproj : IsProjEq (G.graphPoints T) l F := by
    refine ⟨onlyList_rename l _, fun g hg => ?_⟩
    obtain ⟨g', rfl⟩ := exists_rename_of_onlyList l hg
    rw [vanish_iff T hn G l, hI l, Ideal.mem_span_singleton, dvd_rename_iff]
  have hFv : ∀ pt ∈ G.graphPoints T, evalZX pt F = 0 := (hproj.2 F hproj.1).2 dvd_rfl
  -- irreducible
  have hirr : Irreducible F := by
    have hp : Prime (f₀ l) := (hf₀ l).prime
    exact ((prime_rename_iff (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l)).2 hp).irreducible
  refine ⟨hproj, hirr, ⟨?_, ?_⟩, ?_⟩
  · -- `z ∤ F`
    intro hdvd
    obtain ⟨c, hc, hF⟩ := eq_mul_C_of_dvd hirr hdvd (not_isUnit_of_eval (x := fun _ => 0) (y := fun _ => 1)
      (by simp))
    have hε2 : (0 : ℝ) < G.ε / 2 := by positivity
    have h := hFv _ (graphPoint_real T G hv₀ hρ hε2 (by linarith))
    rw [hF, evalZX, map_mul, eval_X, eval_C] at h
    exact mul_ne_zero (Complex.exp_ne_zero _) hc h
  · -- `z − c ∤ F`
    intro c hc hdvd
    obtain ⟨c', hc', hF⟩ := eq_mul_C_of_dvd hirr hdvd (not_isUnit_of_eval (x := fun _ => c)
      (y := fun _ => c + 1) (by simp))
    have hval : ∀ t : ℝ, 0 < t → t < G.ε → Complex.exp t = c := by
      intro t ht htε
      have h := hFv _ (graphPoint_real T G hv₀ hρ ht htε)
      rw [hF, evalZX, map_mul, map_sub, eval_X, eval_C, eval_C] at h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hc')
    have h1 := hval (G.ε / 2) (by positivity) (by linarith)
    have h2 := hval (G.ε / 4) (by positivity) (by linarith)
    rw [← h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj] at h1
    have := Real.exp_injective h1
    linarith
  · -- homogeneity
    refine CirclePlan.Curve.homogX_of_dvd_scale hirr.ne_zero ?_
    set w : ZX m₁ m₂ m₃ → ℕ := fun o => Option.elim o 0 fun _ => 1
    have hsupp : OnlyList l (CirclePlan.Curve.scale w 2 F) := by
      intro c hc a ha
      rw [CirclePlan.Curve.support_scale w two_ne_zero] at hc
      exact hproj.1 c hc a ha
    refine (hproj.2 _ hsupp).1 ?_
    -- the scaled polynomial vanishes on the graph
    have hgU := gPts_eq T hn G
    have hdU := differentiableOn_gMap T hn G hhol
    set yM : ℂ × (NRi hn → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun q => G.y q.1 (gE hn ℂ *ᵥ q.2)
    have hyM : ∀ q, yM q = fun a => (shift T q.1 a)⁻¹ * gMap T hn G q (some a) := fun q => by
      funext a
      show _ = (shift T q.1 a)⁻¹ * (shift T q.1 a * yM q a)
      rw [← mul_assoc, inv_mul_cancel₀ (show shift T q.1 a ≠ 0 from Complex.exp_ne_zero _), one_mul]
    have hyc : ContinuousOn yM (gU hn G) := by
      rw [show yM = fun q a => (shift T q.1 a)⁻¹ * gMap T hn G q (some a) from funext hyM]
      refine continuousOn_pi.2 fun a => ContinuousOn.mul ?_ ?_
      · exact (Continuous.continuousOn (by
          have : Continuous fun q : ℂ × (NRi hn → ℂ) => shift T q.1 a :=
            Complex.continuous_exp.comp (continuous_fst.mul continuous_const)
          exact this)).inv₀ fun q _ => Complex.exp_ne_zero _
      · exact continuousOn_pi.1 hdU.continuousOn (some a)
    set W := gU hn G ∩ yM ⁻¹' {y | ‖y - G.v₀‖ < δL}
    have hWo : IsOpen W := hyc.isOpen_inter_preimage (isOpen_gU hn G)
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    -- a point of `W`
    have hp0 : ContinuousAt (fun t : ℂ => G.y t G.v₀) 0 := by
      have hmem : ((0 : ℂ), G.v₀) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
        ⟨by simpa using hε, by simpa using hρ⟩
      have hpc : ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) ((0 : ℂ), G.v₀) :=
        (hhol _ hmem).continuousWithinAt.continuousAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)
      have hc2 : ContinuousAt (fun t : ℂ => G.p t G.v₀) 0 :=
        ContinuousAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
          (f := fun t : ℂ => (t, G.v₀)) hpc (continuousAt_id.prodMk continuousAt_const)
      show ContinuousAt (fun t : ℂ => G.v₀ + t • ∑ l, G.p t G.v₀ l • (eVec l : Idx m₁ m₂ m₃ → ℂ)) 0
      exact continuousAt_const.add (continuousAt_id.smul (tendsto_finsetSum _ fun l _ =>
        ((continuous_apply l).continuousAt.comp hc2).smul continuousAt_const))
    have hy0 : G.y 0 G.v₀ = G.v₀ := by simp [FocalChart.y]
    obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.1 hp0 δL hδL
    set t₀ : ℝ := min η G.ε / 2
    have hmin : 0 < min η G.ε := lt_min hη hε
    have ht₀ : 0 < t₀ := by positivity
    have ht₀ε : t₀ < G.ε := by linarith [min_le_right η G.ε, show t₀ = min η G.ε / 2 from rfl]
    have ht₀η : t₀ < η := by linarith [min_le_left η G.ε, show t₀ = min η G.ε / 2 from rfl]
    set q₀ : ℂ × (NRi hn → ℂ) := ((t₀ : ℂ), fun b => G.v₀ b.1)
    have hq₀v : gE hn ℂ *ᵥ q₀.2 = G.v₀ := gE_mulVec_restrict hn hv₀
    have hq₀ : q₀ ∈ W := by
      have hnt : ‖(q₀.1 : ℂ)‖ = t₀ := by simp [q₀, abs_of_pos ht₀]
      refine ⟨⟨by rw [hnt]; exact ht₀, by rw [hnt]; exact ht₀ε, by rw [hq₀v, sub_self, norm_zero]; exact hρ⟩, ?_⟩
      show ‖G.y q₀.1 (gE hn ℂ *ᵥ q₀.2) - G.v₀‖ < δL
      rw [hq₀v]
      have := hηb (x := q₀.1) (by rw [dist_zero_right, hnt]; exact ht₀η)
      rwa [hy0, dist_eq_norm] at this
    -- vanishing on `W`
    have hW : ∀ q ∈ W, eval (gMap T hn G q) (CirclePlan.Curve.scale w 2 F) = 0 := by
      rintro q ⟨hqU, hqW⟩
      set y := yM q
      set t := q.1
      have ht : t ≠ 0 := norm_pos_iff.1 hqU.1
      have hrq : (T.Lt t y).rank = twoK T := hrk t _ hqU.1 hqU.2.1 (gE_mulVec_mem hn _) hqU.2.2
      -- `λ y` is a graph point for `λ` near `1`
      have hev : ∀ᶠ μ in 𝓝 (1 : ℂ), eval (fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * μ)) F = 0 := by
        have hc : ContinuousAt (fun μ : ℂ => μ • y) 1 := continuousAt_id.smul continuousAt_const
        have h1 : ∀ᶠ μ in 𝓝 (1 : ℂ), ‖μ • y - G.v₀‖ < δL := by
          have : ‖(1 : ℂ) • y - G.v₀‖ < δL := by rw [one_smul]; exact hqW
          exact (hc.sub continuousAt_const).norm.eventually_lt continuousAt_const this
        filter_upwards [h1, eventually_ne_nhds (one_ne_zero (α := ℂ))] with μ hμ hμ0
        have hrank : (T.Lt t (μ • y)).rank ≤ twoK T := by
          rw [Trio.Lt, contract_smul_vec, rank_smul_ne_zero hμ0]; exact hrq.le
        obtain ⟨v'', hv'', hv''r, hy''⟩ := hloc t (μ • y) hqU.1 hqU.2.1 hμ hrank
        have h := hFv _ ⟨t, v'', hqU.1, hqU.2.1, hv'', hv''r, rfl⟩
        rw [evalZX_eq, ← hy''] at h
        have e : (fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * μ)) =
            fun o => Option.elim o (Complex.exp t)
              (fun a => Complex.exp (t * (T.startOf a : ℂ)) * (μ • y) a) := by
          funext o; rcases o with _ | a
          · rfl
          · show shV T t y a * μ = Complex.exp (t * (T.startOf a : ℂ)) * (μ • y) a
            simp only [shV, Pi.smul_apply, smul_eq_mul, shift]; ring
        rw [e]; exact h
      -- the polynomial in `λ`
      set Pq : Polynomial ℂ := aeval (fun o => Option.elim o (Polynomial.C (Complex.exp t))
        (fun a => Polynomial.C (shV T t y a) * Polynomial.X)) F
      have hPq : ∀ μ, Pq.eval μ = eval (fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * μ)) F := by
        intro μ
        have e : (fun o : ZX m₁ m₂ m₃ => Polynomial.aeval μ (Option.elim o (Polynomial.C (Complex.exp t))
            (fun a => Polynomial.C (shV T t y a) * Polynomial.X))) =
            fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * μ) := by
          funext o; rcases o with _ | a <;> simp
        rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, e]
        rfl
      have hP0 : Pq = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot Pq ?_
        refine infinite_of_mem_nhds (1 : ℂ) ?_
        filter_upwards [hev] with μ hμ
        show Pq.IsRoot μ
        rw [Polynomial.IsRoot, hPq]; exact hμ
      have h2 := hPq 2
      rw [hP0, Polynomial.eval_zero] at h2
      have e : (fun i => (2 : ℂ) ^ w i * gMap T hn G q i) =
          fun o => Option.elim o (Complex.exp t) (fun a => shV T t y a * 2) := by
        funext o; rcases o with _ | a
        · show (2 : ℂ) ^ 0 * Complex.exp t = Complex.exp t
          rw [pow_zero, one_mul]
        · show (2 : ℂ) ^ 1 * gMap T hn G q (some a) = shV T t y a * 2
          rw [pow_one, mul_comm]; rfl
      rw [CirclePlan.Curve.eval_scale, h2, e]
    have hh : DifferentiableOn ℂ (fun q => eval (gMap T hn G q) (CirclePlan.Curve.scale w 2 F)) (gU hn G) :=
      ((contDiff_eval 1 _).differentiable one_ne_zero).comp_differentiableOn hdU
    have hz := eqOn_zero' (isOpen_gU hn G) (isPreconnected_gU hn G) hh hq₀.1
      (Filter.eventually_of_mem (hWo.mem_nhds hq₀) hW)
    intro pt hpt
    have hp : (fun o => Option.elim o pt.1 pt.2) ∈ gPts T G := ⟨pt, hpt, rfl⟩
    rw [hgU] at hp
    obtain ⟨q, hq, he⟩ := hp
    rw [evalZX_eq, ← he]
    exact hz q hq

/-- **`Circle.projectedEquations`, the original statement, given claim (4)** -/
theorem projectedEquations_statement
    (hc4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T ≤ bEs MM.T) :
    ∀ (hU : UnitaryRankBound) (_hstrip : StripTheorem) {m₁ m₂ m₃ : ℕ}
      (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
      (_hR : IsLineResponse MM.T Rsp) (G : FocalChart m₁ m₂ m₃) (_hG : IsFocalChart MM.T Rsp G),
      ∃ f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∀ l,
        IsProjEq (G.graphPoints MM.T) l (f l) ∧ Irreducible (f l) ∧ LaurentPrimitive (f l) ∧
          HomogX (f l) :=
  fun hU _ _ _ _ MM Rsp _ G hG => projectedEquations_of hU MM Rsp (hc4 MM) G hG

end S3
