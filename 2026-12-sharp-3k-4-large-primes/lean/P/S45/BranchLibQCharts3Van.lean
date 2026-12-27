import P.S45.BranchLibQBase
import P.S45.BranchLibQCharts3Chart
import P.S45.BranchLibQProjGraph
import P.Circle.S45Statements

/-!
# Charts3Van — the field `charts` (`S5c.ChartsHyp MM S3`, MarkedPoints.lean)

w2-a6.tex Lemma `w2-graph` (charts at generic points, holomorphic `p`), w2-a89.tex l.183–187 ("the graph exists
near every generic point of `E` … the `f_j` vanish on the projected graph"). The propagation of the vanishing is
done without Taylor coefficients:

* `VanNear T f v`: `f` vanishes at the points `(e^t, e^{tb} y)` of the rank-drop locus (`rank L_t(y) ≤ 2k`) with
  `0 < |t| < r`, `‖y − v‖ < r`, for some `r > 0`. It is chart-free and open in `v` (`vanNear_nhds`).
* `vanNear_of_chart`: by the locality clause of a focal chart, vanishing on its graph gives `VanNear` at its base
  point (whether generic or not).
* `chart_van`: conversely, `VanNear` at one point of a chart's ball gives vanishing on the whole graph (the rank
  clause puts nearby graph points in the rank-drop locus; identity theorem on the connected domain `gU`).
* `vanNear_propagate`: `VanNear` passes between any two generic points `x_a`, `x_b` along the complex line
  `x_a + s (x_b − x_a)`, minus the finitely many `s` where the genericity polynomial vanishes (connected: the
  complement of a countable set in `ℂ`); on it the `VanNear` set is open, and so is its complement, by the two
  lemmas above applied to the chart at each point.
* `charts_proof`: the field, verbatim (unfolded `S5c.ChartsHyp MM S3`), from `UnitaryRankBound` alone.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

/-- the point `(e^t, e^{t b} y)` in full arc coordinates -/
def ptOf (T : Trio m₁ m₂ m₃) (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) : ℂ × (Idx m₁ m₂ m₃ → ℂ) :=
  (Complex.exp t, fun a => Complex.exp (t * (T.startOf a : ℂ)) * y a)

/-- `f` vanishes on the rank-drop locus near `(t = 0, y = v)` -/
def VanNear (T : Trio m₁ m₂ m₃) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∃ r > 0, ∀ t y, 0 < ‖t‖ → ‖t‖ < r → ‖y - v‖ < r → (T.Lt t y).rank ≤ twoK T → evalZX (ptOf T t y) f = 0

variable {T : Trio m₁ m₂ m₃} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ}

theorem vanNear_nhds {v : Idx m₁ m₂ m₃ → ℂ} (h : VanNear T f v) :
    ∃ r > 0, ∀ v', ‖v' - v‖ < r → VanNear T f v' := by
  obtain ⟨r, hr, hP⟩ := h
  refine ⟨r / 2, by linarith, fun v' hv' => ⟨r / 2, by linarith, fun t y ht0 ht hy hrk => ?_⟩⟩
  refine hP t y ht0 (by linarith) ?_ hrk
  calc ‖y - v‖ = ‖(y - v') + (v' - v)‖ := by congr 1; abel
    _ ≤ ‖y - v'‖ + ‖v' - v‖ := norm_add_le _ _
    _ < r := by linarith

/-- vanishing on a chart's graph gives `VanNear` at its base point (locality clause) -/
theorem vanNear_of_chart {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (hvan : ∀ pt ∈ G.graphPoints T, evalZX pt f = 0) : VanNear T f G.v₀ := by
  obtain ⟨-, hε, -, -, -, -, δ, hδ, hloc⟩ := hG
  refine ⟨min G.ε δ, lt_min hε hδ, fun t y ht0 ht hy hrk => ?_⟩
  obtain ⟨v, hv, hvr, rfl⟩ := hloc t y ht0 (lt_of_lt_of_le ht (min_le_left _ _))
    (lt_of_lt_of_le hy (min_le_right _ _)) hrk
  exact hvan _ ⟨t, v, ht0, lt_of_lt_of_le ht (min_le_left _ _), hv, hvr, rfl⟩

/-- `VanNear` at one point of a chart's ball gives vanishing on the whole graph -/
theorem chart_van (hn : Nonempty3 m₁ m₂ m₃) {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) {v' : Idx m₁ m₂ m₃ → ℂ}
    (hv' : v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hv'r : ‖v' - G.v₀‖ < G.ρ)
    (hP : VanNear T f v') : ∀ pt ∈ G.graphPoints T, evalZX pt f = 0 := by
  obtain ⟨-, hε, hρ, hhol, -, hrk, -⟩ := hG
  obtain ⟨r, hr, hPr⟩ := hP
  set h : ℂ × (NRi hn → ℂ) → ℂ := fun q => eval (gMap T hn G q) f with hh
  have hdiff : DifferentiableOn ℂ h (gU hn G) :=
    ((contDiff_eval 1 f).differentiable one_ne_zero).comp_differentiableOn
      (differentiableOn_gMap T hn G hhol)
  -- the graph map near `t = 0`
  set w' : NRi hn → ℂ := fun b => v' b.1
  have hw' : gE hn ℂ *ᵥ w' = v' := gE_mulVec_restrict hn hv'
  set φ : ℂ × (NRi hn → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun q => G.y q.1 (gE hn ℂ *ᵥ q.2)
  set qs : ℂ × (NRi hn → ℂ) := (0, w')
  have hopen : IsOpen (Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hmem : ((0 : ℂ), v') ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
    ⟨by simpa using hε, by simpa [dist_eq_norm] using hv'r⟩
  have hpc : ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) ((0 : ℂ), v') :=
    ((hhol _ hmem).differentiableAt (hopen.mem_nhds hmem)).continuousAt
  have hL : Continuous fun q : ℂ × (NRi hn → ℂ) => gE hn ℂ *ᵥ q.2 :=
    continuous_const.matrix_mulVec continuous_snd
  have hφc : ContinuousAt φ qs := by
    have h1 : ContinuousAt (fun q : ℂ × (NRi hn → ℂ) => G.p q.1 (gE hn ℂ *ᵥ q.2)) qs := by
      have h2 : ContinuousAt (fun q : ℂ × (NRi hn → ℂ) => (q.1, gE hn ℂ *ᵥ q.2)) qs :=
        (continuous_fst.prodMk hL).continuousAt
      refine ContinuousAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) ?_ h2
      simpa [qs, hw'] using hpc
    have hE : Continuous (eOfL : (Fin 3 → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) :=
      LinearMap.continuous_of_finiteDimensional _
    have h3 : ContinuousAt (fun q : ℂ × (NRi hn → ℂ) =>
        gE hn ℂ *ᵥ q.2 + q.1 • eOfL (G.p q.1 (gE hn ℂ *ᵥ q.2))) qs :=
      hL.continuousAt.add (continuous_fst.continuousAt.smul (hE.continuousAt.comp h1))
    exact h3
  have hφqs : φ qs = v' := by simp [φ, qs, FocalChart.y, hw']
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp hφc r hr
  set η' := min η (min r G.ε) with hη'
  have hη'0 : 0 < η' := lt_min hη (lt_min hr hε)
  set q₀ : ℂ × (NRi hn → ℂ) := (((η' / 2 : ℝ) : ℂ), w')
  have hq₀n : ‖(((η' / 2 : ℝ) : ℂ))‖ = η' / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hq₀ : q₀ ∈ gU hn G := by
    refine ⟨?_, ?_, ?_⟩
    · show 0 < ‖(((η' / 2 : ℝ) : ℂ))‖; rw [hq₀n]; linarith
    · show ‖(((η' / 2 : ℝ) : ℂ))‖ < G.ε
      rw [hq₀n]; linarith [min_le_right η (min r G.ε), min_le_right r G.ε]
    · show ‖gE hn ℂ *ᵥ w' - G.v₀‖ < G.ρ; rw [hw']; exact hv'r
  have hq₀b : q₀ ∈ Metric.ball qs η' := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm, sub_zero, hq₀n]
    exact max_lt (by linarith) hη'0
  have h0 : h =ᶠ[𝓝 q₀] 0 := by
    filter_upwards [(isOpen_gU hn G).mem_nhds hq₀, Metric.isOpen_ball.mem_nhds hq₀b] with q hq hqb
    rw [Metric.mem_ball] at hqb
    have hq1 : ‖q.1‖ < η' := by
      have : dist q.1 qs.1 ≤ dist q qs := by rw [Prod.dist_eq]; exact le_max_left _ _
      rw [dist_zero_right] at this
      linarith
    have hφq : ‖φ q - v'‖ < r := by
      have := hηc (lt_of_lt_of_le hqb (min_le_left _ _))
      rwa [hφqs, dist_eq_norm] at this
    have hrk' := hrk q.1 (gE hn ℂ *ᵥ q.2) hq.1 hq.2.1 (gE_mulVec_mem hn _) hq.2.2
    have := hPr q.1 (φ q) hq.1 (lt_of_lt_of_le hq1 ((min_le_right _ _).trans (min_le_left _ _))) hφq
      hrk'.le
    exact this
  have hall := eqOn_zero' (isOpen_gU hn G) (isPreconnected_gU hn G) hdiff hq₀ h0
  rintro _ ⟨t, v, ht0, ht, hv, hvr, rfl⟩
  have hu : ((t, fun b => v b.1) : ℂ × (NRi hn → ℂ)) ∈ gU hn G := by
    refine ⟨ht0, ht, ?_⟩
    show ‖gE hn ℂ *ᵥ (fun b => v b.1) - G.v₀‖ < G.ρ
    rw [gE_mulVec_restrict hn hv]; exact hvr
  have h1 := hall _ hu
  have e : gMap T hn G (t, fun b => v b.1) =
      fun o => Option.elim o (Complex.exp t) (fun a => Complex.exp (t * (T.startOf a : ℂ)) * G.y t v a) := by
    funext o; rcases o with _ | a
    · rfl
    · show Complex.exp (t * (T.startOf a : ℂ)) * G.y t (gE hn ℂ *ᵥ fun b => v b.1) a = _
      rw [gE_mulVec_restrict hn hv]; rfl
  rw [evalZX_eq]
  simp only [hh, e] at h1
  exact h1

/-- polynomials restricted to a complex line -/
theorem exists_poly_line {σ : Type*} (c : MvPolynomial σ ℂ) (x d : σ → ℂ) :
    ∃ q : Polynomial ℂ, ∀ s, q.eval s = eval (x + s • d) c := by
  refine ⟨MvPolynomial.aeval (fun a => Polynomial.C (x a) + Polynomial.X * Polynomial.C (d a)) c, fun s => ?_⟩
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **propagation of `VanNear` between generic points** -/
theorem vanNear_propagate (hn : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (c : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hc : ∀ x, eval x c ≠ 0 → ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart T Rsp G)
    {xa xb : Idx m₁ m₂ m₃ → ℂ} (ha : eval xa c ≠ 0) (hb : eval xb c ≠ 0)
    (hP : VanNear T f (projE' xa)) : VanNear T f (projE' xb) := by
  set L : ℂ → Idx m₁ m₂ m₃ → ℂ := fun s => xa + s • (xb - xa) with hLdef
  have hLc : Continuous fun s => projE' (L s) :=
    continuous_projE'.comp (continuous_const.add (continuous_id.smul continuous_const))
  set Z : Set ℂ := {s | eval (L s) c = 0}
  -- `Z` is finite
  obtain ⟨q, hq⟩ := exists_poly_line c xa (xb - xa)
  have hq0 : q ≠ 0 := by
    intro h0
    have := hq 0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact ha this.symm
  have hZc : Z.Countable := by
    refine (q.roots.toFinset.countable_toSet).mono fun s hs => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot.def, hq]
    exact hs
  have hZcl : IsClosed Z :=
    isClosed_eq ((MvPolynomial.continuous_eval c).comp
      (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
  have hconn : IsPreconnected Zᶜ := by
    refine (hZc.isConnected_compl_of_one_lt_rank ?_).isPreconnected
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  -- the two open sets
  set A : Set ℂ := {s | VanNear T f (projE' (L s))}
  set B : Set ℂ := {s | s ∈ Zᶜ ∧ ¬ VanNear T f (projE' (L s))}
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    obtain ⟨r, hr, hr'⟩ := vanNear_nhds hs
    filter_upwards [hLc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with s' hs'
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hs'
    exact hr' _ hs'
  have hBo : IsOpen B := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    obtain ⟨G, hGv, hG⟩ := hc (L s) hs.1
    have hρ : 0 < G.ρ := hG.2.2.1
    filter_upwards [hZcl.isOpen_compl.mem_nhds hs.1,
      hLc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (projE' (L s)) hρ)] with s' hs1 hs2
    refine ⟨hs1, fun hP' => hs.2 ?_⟩
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← hGv] at hs2
    have hvan := chart_van hn hG (projE'_mem _) hs2 hP'
    rw [← hGv]
    exact vanNear_of_chart hG hvan
  have hcov : Zᶜ ⊆ A ∪ B := fun s hs => by
    by_cases h : VanNear T f (projE' (L s))
    · exact Or.inl h
    · exact Or.inr ⟨hs, h⟩
  have hL0 : L 0 = xa := by simp [L]
  have hL1 : L 1 = xb := by simp [L]
  by_contra hne
  obtain ⟨s, -, hsA, hsB⟩ := hconn A B hAo hBo hcov
    ⟨0, show eval (L 0) c ≠ 0 by rw [hL0]; exact ha, show VanNear T f (projE' (L 0)) by rw [hL0]; exact hP⟩
    ⟨1, show eval (L 1) c ≠ 0 by rw [hL1]; exact hb,
      show eval (L 1) c ≠ 0 by rw [hL1]; exact hb, show ¬ VanNear T f (projE' (L 1)) by rw [hL1]; exact hne⟩
  exact hsB.2 hsA

/-- **the field `charts`**: `S5c.ChartsHyp MM S3` (MarkedPoints.lean), unfolded verbatim -/
theorem charts_proof (hU : True) (MM : TrioN m₁ m₂ m₃) (S3 : S3Data MM.T) :
    Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
      ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart MM.T S3.Rsp G ∧
        AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀) ∧
        ∀ l, ∀ pt ∈ G.graphPoints MM.T, evalZX pt (S3.f l) = 0 := by
  have hn := nonempty3_of_MM MM
  obtain ⟨c, hc0, hc⟩ := focalGraph_exists_an hU MM S3.Rsp S3.hR
  have hc' : ∀ x, eval x c ≠ 0 → ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart MM.T S3.Rsp G :=
    fun x hx => by obtain ⟨G, h1, h2, -⟩ := hc x hx; exact ⟨G, h1, h2⟩
  refine ⟨c, hc0, fun x hx => ?_⟩
  obtain ⟨G, hGv, hG, han⟩ := hc x hx
  refine ⟨G, hGv, hG, han, fun l => ?_⟩
  -- `VanNear` at the base point of the section 3 chart
  have hv0 : VanNear MM.T (S3.f l) S3.G.v₀ :=
    vanNear_of_chart S3.hG fun pt hpt => ((S3.hf l).1.2 (S3.f l) (S3.hf l).1.1).2 dvd_rfl pt hpt
  obtain ⟨r, hr, hr'⟩ := vanNear_nhds hv0
  -- a generic point near it
  obtain ⟨xa, hxa, hxav⟩ : ∃ xa, eval xa c ≠ 0 ∧ ‖projE' xa - S3.G.v₀‖ < r := by
    have hd := dense_eval_ne_zero hc0
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - S3.G.v₀‖ < r} :=
      isOpen_lt (continuous_projE'.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨S3.G.v₀, by
      show ‖projE' S3.G.v₀ - S3.G.v₀‖ < r
      rw [projE'_of_mem S3.hG.1, sub_self, norm_zero]; exact hr⟩
    exact ⟨x, hx', hx⟩
  have hP := vanNear_propagate hn S3.Rsp c hc' hxa hx (hr' _ hxav)
  rw [← hGv] at hP
  exact chart_van hn hG hG.1 (by rw [sub_self, norm_zero]; exact hG.2.2.1) hP

end S3Q
