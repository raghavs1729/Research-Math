import P.S45.Chart4Inputs
import P.QD.QGOneBridge
import P.S45.PdExist
import P.S45.DualPotential

/-!
# QD/QGChartSpec — `QuarterChartAtOneInput` from the assembly `chartInputs_of_spec` at the quarter

the specialization argument (`P/S45/Chart4Inputs.lean` and the `Chart4Bridge*` files, copied
unchanged) proves the four chart inputs (N), (C), (L), (Sub) over `K̄` from ONE specialization `Sp` of a finite
family (closed under the `Dx a`, with derivative compatibility) and the pointwise chart inputs `PtNormal`, `PtSub`,
`PtLog`, `PtConst` at the points of its open set; all stated for any trio.

The quarter-specific rest:
* the quantifier shape: `QuarterChartInput` asks for one `N` serving every `Dx` with `PdExt Dx`; this holds since
  such a `Dx` is unique (`pdExt_unique`: two derivations of `K̄` extending `∂/∂x_a` agree, by the cover argument's
  `derivation_eq_zero`), and one exists (`exists_pdExt`);
* `s₀ ∈ Δ` (B3.16 at the quarter: the chart's eigenform is a member of the quarter's `Δ`, `prop:w3-orbit` (iv));
* the value at `t = 0` (`ChartAtOne`) for the normal data that the specialization produces (`N.e = e`).

`QuarterChartSpecInput` (named input, quarter) collects, at every active quarter orbit, `s₀ ∈ Δ`, and for the
derivations `Dx` with `PdExt Dx` the data and hypotheses of `chartInputs_of_spec` at `s₀`, together with
`ChartAtOne N` for every `N : DistNormal ED s₀` with `N.e = e`. `quarterChartAtOne_of_spec` proves
`QuarterChartAtOneInput` from it (hence `QuarterChartInput`, and `QuarterOneInput` with `PuiseuxAtOne`,
`ResidueBridge`: `QGOneBridge`).
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- derivations of `K̄` extending `∂/∂x_a` are unique -/
theorem pdExt_unique {Dx Dx' : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    (h : PdExt Dx) (h' : PdExt Dx') : Dx = Dx' := by
  funext a
  have := derivation_eq_zero (Dx a - Dx' a) fun f => by
    simp only [Derivation.coe_sub, Pi.sub_apply, h a f, h' a f, sub_self]
  exact sub_eq_zero.1 this

set_option maxHeartbeats 1000000 in
/-- `chartInputs_of_spec`, keeping `N.e = e` in the conclusion (same proof) -/
theorem chartInputs_of_spec_e {T : Trio m₁ m₂ m₃} {ED : EigenData T}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) (hcl : DxClosed f Dx) (hSD : SpecDeriv Sp Dx)
    (e : Fin 3 → Idx m₁ m₂ m₃) (he : ∀ i, listOf (e i) = i)
    (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hb : ∀ t j a, b t j a ∈ specAlg f) (hbK : ∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t))
    (hbsp : ∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t)))
    (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) (s₀ : Fin ED.n)
    (hci : ∀ i j j', (tauF (Kbar m₁ m₂ m₃) T (b s₀ j) (b s₀ j') (Pi.single (e i) 1))⁻¹ ∈ specAlg f)
    (HN : ∀ p (hp : p ∈ Sp.V), ∃ ρ ν, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt (b s₀) (hb s₀) hp) ρ ν)
    (HSub : PtSub T e Sp.V (Sp.KptF (b s₀) (hb s₀)))
    (HLog : PtLog T e Sp.V (Sp.KptF (b s₀) (hb s₀)))
    (HC : ∀ t, PtConst Sp.V (Sp.KptF (b s₀) (hb s₀)) (Sp.KptF (b t) (hb t))) :
    ∃ N : DistNormal ED s₀, N.e = e ∧ DistConst ED Dx s₀ ∧ DistLog N Dx ∧ DistSub N Dx := by
  obtain ⟨N, hNe, hν, hval⟩ := distNormal_of_spec Sp (b s₀) (hb s₀) ED s₀ e he hzi (hbK s₀) (hbsp s₀) hci HN
  have hdν : ∀ a i c, Dx a (N.ν i c) ∈ specAlg f := fun a i c => hcl a _ (hν i c)
  have hfn : ∀ i a, DifferentiableOn ℂ (Sp.fn (N.ν i a) (hν i a)) Sp.V := fun i a => (hSD _ (hν i a)).1
  have hD : ∀ p (hp : p ∈ Sp.V) a i c, pdx a (Sp.fn (N.ν i c) (hν i c)) p = Sp.val hp (Dx a (N.ν i c)) (hdν a i c) :=
    fun p hp a i c => (hSD _ (hν i c)).2 a _ p hp
  have hN : ∀ q (hq : q ∈ Sp.V), ∃ ρ, PtNormal T N.e (q none) (fun a => q (some a)) (Sp.Kpt (b s₀) (hb s₀) hq) ρ
      (fun i a => Sp.val hq (N.ν i a) (hν i a)) := by
    intro q hq
    obtain ⟨ρ, ν, hPN⟩ := HN q hq
    refine ⟨ρ, ?_⟩
    have : (fun i a => Sp.val hq (N.ν i a) (hν i a)) = ν := by funext i a; exact hval q hq ρ ν hPN i a
    rw [this, hNe]; exact hPN
  refine ⟨N, hNe, ?_, ?_, ?_⟩
  · exact distConst_of_spec Sp (b s₀) (hb s₀) (hbK s₀) (hbsp s₀) rt b hb hbK hbsp
      (fun t j c a => hcl c _ (hb t j a)) (fun t j a => (hSD _ (hb t j a)).1)
      (fun p hp t j c a => (hSD _ (hb t j a)).2 c _ p hp) HC
  · refine distLog_of_spec N Sp (b s₀) (hb s₀) (hbsp s₀) hν hdν hfn hD hN ?_
    rw [hNe]; exact HLog
  · refine distSub_of_spec N Sp (Sp.KptF (b s₀) (hb s₀)) hν (fun b' i a => hdν b' i a) hfn
      (fun p hp b' i a => hD p hp b' i a) (fun q hq => by rw [Sp.KptF_eq _ _ hq]; exact hN q hq) ?_
    rw [hNe]; exact HSub

/-- **the data of `chartInputs_of_spec` at `s₀`** for one family of derivations, with the value at `t = 0` -/
def SpecChartData {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) : Prop :=
  ∃ (k : ℕ) (f : Fin k → Kbar m₁ m₂ m₃) (Sp : Spec f), DxClosed f Dx ∧ SpecDeriv Sp Dx ∧
    ∃ (e : Fin 3 → Idx m₁ m₂ m₃) (he : ∀ i, listOf (e i) = i)
      (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
      (hb : ∀ t j a, b t j a ∈ specAlg f),
      (∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t)) ∧
      (∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t))) ∧
      (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f ∧
      (∀ i j j', (tauF (Kbar m₁ m₂ m₃) T (b s₀ j) (b s₀ j') (Pi.single (e i) 1))⁻¹ ∈ specAlg f) ∧
      (∀ p (hp : p ∈ Sp.V), ∃ ρ ν, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt (b s₀) (hb s₀) hp) ρ ν) ∧
      PtSub T e Sp.V (Sp.KptF (b s₀) (hb s₀)) ∧ PtLog T e Sp.V (Sp.KptF (b s₀) (hb s₀)) ∧
      (∀ t, PtConst Sp.V (Sp.KptF (b s₀) (hb s₀)) (Sp.KptF (b t) (hb t))) ∧
      ∀ N : DistNormal ED s₀, N.e = e → ChartAtOne N

/-- **named input (quarter)**: at every active quarter orbit, a member `s₀ ∈ Δ` (the chart's eigenform) and, for
the derivations extending `∂/∂x_a`, the specialization data of `chartInputs_of_spec` with the value at `t = 0` -/
def QuarterChartSpecInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ s₀ ∈ Δ, ∀ Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃), PdExt Dx →
      SpecChartData ED s₀ Dx

/-- **`QuarterChartAtOneInput`** from the quarter specialization data (the assembly) -/
theorem quarterChartAtOne_of_spec (hC : QuarterChartSpecInput) : QuarterChartAtOneInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨s₀, hs₀, H⟩ := hC QM S3 ED Δ hΔ
  obtain ⟨Dx₀, hDx₀⟩ := exists_pdExt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  obtain ⟨k, f, Sp, hcl, hSD, e, he, rt, b, hb, hbK, hbsp, hzi, hci, HN, HSub, HLog, HC, HA⟩ := H Dx₀ hDx₀
  obtain ⟨N, hNe, hc, hl, hs⟩ :=
    chartInputs_of_spec_e Sp hcl hSD e he rt b hb hbK hbsp hzi s₀ hci HN HSub HLog HC
  refine ⟨s₀, hs₀, N, fun Dx hDx => ?_, HA N hNe⟩
  rw [pdExt_unique hDx hDx₀]
  exact ⟨hc, hl, hs⟩

end Circle.QD
