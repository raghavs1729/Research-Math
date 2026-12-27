import P.S45.TanGraphPtAdaptNd
import P.S3.Chart4UniqueT
import P.S3.Chart3MaxRank
import P.Circle.QActiveStatements

/-!
# S3/Chart4QGraph — `QGraphEigenAll` (B3.16 at points, at the quarter) from `GraphPtAt` at the quarter

`Circle.S45.TG.QGraphEigenAll QM S3 ED Δ` (P/QD/QGTanGraph2.lean; the tangent graph's
`GraphEigenAll` with `MM.T ↦ QM.T`) is copied verbatim as `QGraphEigenAllC` (same body). the main-case adapter
`graphEigenAll_of_nd` / `graphEigenAll_of_c1` (P/S45/TanGraphPtAdaptNd.lean) ported to the
quarter model:

* `QGraphPtAt QM S3 ED Δ` — `GraphPtAt MM S3 ED Δ` with `MM.T ↦ QM.T` (named input at the quarter,
  B3.16 existence at points; as in the main case);
* uniqueness: `graphPtUniqueNdT_proof` (Chart4UniqueT, for any trio, from claim (1) `hc1`);
* the kernel `ker L_t(y + w) = H₀ ⊕ ℂ w`: proved here at the nondegenerate chart points (`S3.MR.kernel_eq`,
  `exists_maxRank_poly`; the main case took `MaxRankGen` as a hypothesis), so no `MaxRankGen` input;
* the open set: `S3.exists_open_nondeg` (any trio).

**`qGraphEigenAll_of`**: `QGraphPtAt`, `hc1 : twoR QM.T = twoK QM.T + 2`, `ChartSepC S3.G`, `Δ ⊆ {d ≥ 1}` ⇒
`QGraphEigenAllC QM S3 ED Δ`. `qGraphEigenAll_all`: the form `quarterChartG_of'` consumes (for every active
orbit with all `d ≥ 1`).
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- verbatim copy of `QGraphEigenAll` (P/QD/QGTanGraph2.lean) -/
def QGraphEigenAllC (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O ∧ (∃ tv ∈ O, S3.G.Pt tv.1 tv.2) ∧ ∃ δ > (0 : ℝ),
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ t v, (t, v) ∈ O → S3.G.Pt t v → ∀ w ∈ S3.G.Kker QM.T t v, ‖w‖ < δ → (∀ i, S3.G.nu t v w i ≠ 0) →
      eval (ptZX (Complex.exp t, zt QM.T t (S3.G.y t v + w))) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptZX (Complex.exp t, zt QM.T t (S3.G.y t v + w))) Lam →
        ∃ s₀ ∈ Δ, ∑ a, Lam s₀ a * zt QM.T t (S3.G.y t v) a = 0 ∧
          ∀ s, 1 ≤ ED.d s → ∑ a, Lam s a * zt QM.T t (S3.G.y t v) a = 0 → s = s₀

/-- `GraphPtAt` with `MM.T ↦ QM.T` -/
def QGraphPtAt (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Set (Fin ED.n)) :
    Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSepC G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker QM.T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, QM.T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 QM.T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (ptZX (Complex.exp t, zt QM.T t (G.y t v + w))) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptZX (Complex.exp t, zt QM.T t (G.y t v + w))) Lam →
        ∃ s₀ ∈ Δ, ∀ h₀ ∈ G.H0 QM.T t v, ∀ β : ℂ,
          ∑ a, Lam s₀ a * zt QM.T t (h₀ + β • w) a = β

theorem nonempty3_of_QM (QM : QuarterModel m₁ m₂ m₃) : _root_.S3.Nonempty3 m₁ m₂ m₃ :=
  ⟨by have := QM.counts.1; omega, by have := QM.counts.2.1; omega, by have := QM.counts.2.2; omega⟩

/-- **`QGraphEigenAll` from `QGraphPtAt`, claim (1) and the product structure** -/
theorem qGraphEigenAll_of {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hP : QGraphPtAt QM S3 ED ↑Δ) (hc1 : twoR QM.T = twoK QM.T + 2)
    (hsep : ChartSepC S3.G) (hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s) :
    QGraphEigenAllC QM S3 ED Δ := by
  classical
  have hn := nonempty3_of_QM QM
  obtain ⟨cZ, hcZ, HP⟩ := hP S3.G S3.hG hsep
  obtain ⟨cU, hcU, HU⟩ := _root_.S3.GPt.graphPtUniqueNdT_proof hn S3 ED hc1 S3.G S3.hG hsep
  obtain ⟨cR, hcR, HR⟩ := _root_.S3.MR.exists_maxRank_poly QM.T
  obtain ⟨O, hO, hOpt, hOnd⟩ := _root_.S3.exists_open_nondeg (T := QM.T) hn S3.hG
  refine ⟨O, hO, hOpt, 1, one_pos, cZ * cU * cR, mul_ne_zero (mul_ne_zero hcZ hcU) hcR, ?_⟩
  intro t v hOtv hPt w hw _ hν hc Lam hL
  rw [map_mul, map_mul] at hc
  have hcZ' := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcU' := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcR' := right_ne_zero_of_mul hc
  have hnd := hOnd t v hOtv hPt
  obtain ⟨Q⟩ := _root_.S3.exists_goodPt hn S3.hG hsep hPt hnd
  have hmax := _root_.S3.MR.kernel_eq S3.hG hPt Q hc1 hw hν (_root_.S3.MR.rank_Lt_ge QM.T HR t _ hcR')
  obtain ⟨s₀, hs₀, hval⟩ := HP t v w hPt hw hν hmax hcZ' Lam hL
  have h0 : (0 : Idx m₁ m₂ m₃ → ℂ) ∈ S3.G.H0 QM.T t v := by
    refine ⟨?_, ?_⟩
    · show QM.T.Lt t (S3.G.y t v) *ᵥ 0 = 0
      exact mulVec_zero _
    · show S3.G.nu t v 0 = 0
      have := nu_smul S3.G t v 0 0
      simpa using this
  have hw1 := hval 0 h0 1
  rw [zero_add, one_smul] at hw1
  have hx1 := branchVal_at_x ED hL s₀
  have hy : ∑ a, Lam s₀ a * zt QM.T t (S3.G.y t v) a = 0 := by
    have e : ∀ a, (ptZX (Complex.exp t, zt QM.T t (S3.G.y t v + w))) (some a) =
        zt QM.T t (S3.G.y t v) a + zt QM.T t w a := fun a => by
      show zt QM.T t (S3.G.y t v + w) a = _
      rw [zt_add]; rfl
    simp only [e, mul_add, Finset.sum_add_distrib] at hx1
    linear_combination hx1 - hw1
  have hνne : S3.G.nu t v w ≠ 0 := fun h => hν 0 (by rw [h]; rfl)
  refine ⟨s₀, hs₀, hy, fun s hs hsy => ?_⟩
  exact HU t v w hPt hnd hw hνne hcU' Lam hL s s₀ hs (hΔd s₀ hs₀) hsy hy

/-- **the form `quarterChartG_of'` consumes** (`d_s = 1` on `Δ` from `IsQuarterActive`) -/
theorem qGraphEigenAll_all
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → QGraphPtAt QM S3 ED ↑Δ)
    (hc1 : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), twoR QM.T = twoK QM.T + 2)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T), ChartSepC S3.G) :
    ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → QGraphEigenAllC QM S3 ED Δ :=
  fun QM S3 ED Δ hΔ => qGraphEigenAll_of (hP QM S3 ED Δ hΔ) (hc1 QM) (hsep QM S3)
    fun s hs => (hΔ.2.1 s hs).ge

end TG

end S45

end Circle
