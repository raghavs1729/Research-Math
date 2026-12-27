import P.QD.QSepConj
import P.QD.QSepFactor
import P.S45.SepHHomogT
import P.QD.BQCover
import P.QD.QGActiveVanish

/-!
# QD/QSepCover — `QSepExtraIn` and the cover data of `GraphCoverAt` for `F_i :=` the quarter separation factor

Paper: `prop:w3-sep` (w3-norm.tex l.201–211), proof of Step B:cover (l.231–239, eq:w3-sep): over `z = w^d`,
`F_i(1,x_i) = u_i C_i ∏ D_j(1,x_i)^{m_j}`, `f_i(w^d,x_i) = c_i w^{r_i} ∏_s F_i(ζ^s w, x_i)`, the `F_i(ζ^s w, ·)`
pairwise non-associate.

* `q_sepExtraIn_NC`: `QSepExtraIn` for `QSepInputsNC` (fields: `F_irr`, `F_dvd` from `hF`; `F_conj` from
  `q_F_conj` = (P1) + (P2); `low` (1) from `hmult`, (2) from `low_homog_T`, (3) from `hchart`), with
  `F_graph` as the hypothesis `hgraph`.
* **`GraphCoverSepAt`** (NEW name; `GraphCoverAt` (BQVan) is not edited): the restated input at one
  distinguished form: a root `w` of `z` of order `|Δ|` fixing only `Conj`-stabilizers of `s₀`, graph points
  `y i` (`QGraphPointAt`) at which `f_i(w^{|Δ|},·)` vanishes, and, for the factors `F_i := qSepFAt … (y i)` so pinned,
  the three remaining inputs of the circle chain: the value at `w = 1` (`ChartAtOne`, the one-pole pin), the multiplicity argument's
  multiplicity one (`hmult`) and `u_i ∣ F_i(1,x)` (`hgraph`).
* **`graphCoverAt_of_sep`**: `GraphCoverSepAt → GraphCoverAt` at an orbit with the quarter facts of (c), (d), (P2)
  (`QTangentGraph`, `QActiveGraph`, `QTangentEAt`, `QNormCount1`, a polar pair at `quarterU`, all `d ≥ 1`).
* **`QuarterSepGraphSepInputP`** (NEW named input: `GraphCoverSepAt` at every distinguished form of a polar orbit, the
  only orbits at which `coverP_of_CPD` reads the scalar input) and **`graphCoverAt_polar`**: `GraphCoverAt` at
  every polar orbit, from it, `QuarterResponse` and `NormEstimateCP` (both proved in the assembled tree:
  `response_A` and the `normEstimateP_of_spec …` chain of `BQC.cover_final_PD`); the facts of (c),
  (d), (P2) are the proved ones (`q_tangentGraph_polar`, `quarterActiveGraphVanishPD`, `quarterTangentEPD_proved`) and
  `polarAt_orbit`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45 S45.Sep CP BQ

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **`QSepExtraIn` for the quarter inputs** (`F_graph` as hypothesis) -/
theorem q_sepExtraIn_NC (hd1 : ∀ s, 1 ≤ ED.d s) (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    (hpol : _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ))
    (hA : QTangentGraph QM S3 ED Δ) (hL : QActiveGraph QM S3 ED Δ) (hE : QTangentEAt ED Δ)
    (hW : QNormCount1 QM S3 ED Δ) (inp : QSepInputsNC QM S3 ED Δ Dx)
    (hgraph : ∀ l, uPoly l ∣ atOne (inp.F l)) : QSepExtraIn (inp.toPre.toIn hDx) where
  F_irr := fun l => (inp.hF l).1
  F_dvd := fun l => (inp.hF l).2.1
  F_conj := q_F_conj hd1 hΔ hDx hpol hA hL hE hW inp
  F_graph := hgraph
  low := fun Num Den hDen hrat hcop =>
    have hh := low_homog_T hDx inp.AF inp.hS inp.hi (Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩) inp.hw Num Den hDen
      hrat hcop
    ⟨inp.hmult Num Den hDen hrat hcop, hh.1, hh.2, inp.hchart Num Den hDen hrat hcop⟩

/-- **the restated input at one distinguished form** (NEW; see the module doc): cover data and graph points, and
for `F_i := qSepFAt S3 D₀.AF w |Δ| i (y i)` the value at one, multiplicity one and `u_i ∣ F_i(1,x)` -/
def GraphCoverSepAt (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃))
    (s₀ : Fin ED.n) (D₀ : Distinguished ED Δ Dx s₀) : Prop :=
  ∃ (w : 𝕂) (_ : w ^ Δ.card = polyBar (X none)) (_ : ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀)
    (y : Fin 3 → Idx m₁ m₂ m₃ → 𝕂)
    (_ : ∀ i, QGraphPointAt D₀.AF i (y i) ∧ aeval (ptY w i (y i)) (coverSubst Δ.card (S3.f i)) = 0),
    let F : Fin 3 → Pwx m₁ m₂ m₃ := fun i => qSepFAt S3 D₀.AF w Δ.card i (y i)
    ChartAtOne D₀.AF w ∧
    (∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 QM.T D₀.AF.ρ D₀.AF.nv * evw w Den = evw w Num →
      (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) → ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁) ∧
    ∀ l, uPoly l ∣ atOne (F l)

/-- **`GraphCoverAt` from `GraphCoverSepAt`** with the quarter facts of (c), (d), (P2) at the orbit -/
theorem graphCoverAt_of_sep (hd1 : ∀ s, 1 ≤ ED.d s) (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    (hpol : _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ))
    (hA : QTangentGraph QM S3 ED Δ) (hL : QActiveGraph QM S3 ED Δ) (hE : QTangentEAt ED Δ)
    (hW : QNormCount1 QM S3 ED Δ) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (D₀ : Distinguished ED Δ Dx s₀)
    (h : GraphCoverSepAt QM S3 ED Δ Dx s₀ D₀) : GraphCoverAt QM S3 ED Δ hΔ Dx hDx s₀ hs₀ D₀ := by
  obtain ⟨w, hw, hstab, y, hy, hchart, hmult, hgraph⟩ := h
  have hd : 0 < Δ.card := Finset.card_pos.2 ⟨s₀, hs₀⟩
  have hspec := fun i => qSepFAt_spec (S3 := S3) hDx D₀.AF i hd hw (hy i).1 (hy i).2
  have hds : ED.d s₀ ≠ 0 := by rw [hΔ.2.1 s₀ hs₀]; exact one_ne_zero
  have hlog := logEquations_of hDx D₀.AF hds D₀.S_ne D₀.logEq D₀.submersive
  refine ⟨Δ.card, hd, w, hw, rfl, hstab, fun i => qSepFAt S3 D₀.AF w Δ.card i (y i),
    fun l => (hspec l).1.2.1, fun i => ⟨y i, (hy i).1, (hspec i).2⟩, fun hU => ?_⟩
  let inp : QSepInputsNC QM S3 ED Δ Dx :=
    { s₀ := s₀
      hs₀ := hs₀
      AF := D₀.AF
      hS := D₀.S_ne
      hi := hlog.2.1
      hii := hlog.2.2.1
      hiii := hlog.2.2.2
      hU := hU
      hsub := D₀.submersive
      w := w
      hw := hw
      hstab := hstab
      hchart := hchart
      F := fun i => qSepFAt S3 D₀.AF w Δ.card i (y i)
      hF := fun i => (hspec i).1
      hmult := hmult }
  have ex := q_sepExtraIn_NC hd1 hΔ hDx hpol hA hL hE hW inp hgraph
  exact ⟨⟨ex.F_irr, ex.F_dvd, ex.F_conj, ex.F_graph, ex.low⟩⟩

/-- **NEW named input**: `GraphCoverSepAt` at every distinguished form of every polar quarter orbit (all `d ≥ 1`) -/
def QuarterSepGraphSepInputP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)), PdExt Dx →
    ∀ (s₀ : Fin ED.n), s₀ ∈ QC2.galOrbit ED i₀ → ∀ (D₀ : Distinguished ED (QC2.galOrbit ED i₀) Dx s₀),
      GraphCoverSepAt QM S3 ED (QC2.galOrbit ED i₀) Dx s₀ D₀

/-- **`GraphCoverAt` at every polar orbit** from the new input, `QuarterResponse` and `NormEstimateCP` -/
theorem graphCoverAt_polar (hR : QC2.QuarterResponse) (hN : QD3.NormEstimateCP) (hG : QuarterSepGraphSepInputP)
    {QM : QuarterModel m₁ m₂ m₃} (S3 : S3Data QM.T) (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (i₀ : Fin ED.n) (hd1 : ED.d i₀ = 1) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀)
    (hΔ : IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀))
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (s₀ : Fin ED.n) (hs₀ : s₀ ∈ QC2.galOrbit ED i₀) (D₀ : Distinguished ED (QC2.galOrbit ED i₀) Dx s₀) :
    GraphCoverAt QM S3 ED (QC2.galOrbit ED i₀) hΔ Dx hDx s₀ hs₀ D₀ := by
  have hP := BQC.polarAt_orbit hR S3 ED hd i₀ hd1 hpol
  have hA := q_tangentGraph_polar hΔ hP fun S3' _ _ =>
    quarterSeed_proved gpt_branchValExists QM (quarter_twoK_lt_rank QM) S3' ED hd
  have hL := _root_.S3.q_activeGraphInput_proof QM S3 ED _ (quarterActiveGraphVanishPD QM S3 ED _ hd hΔ hP)
  have hE : QTangentEAt ED (QC2.galOrbit ED i₀) := quarterTangentEPD_proved QM S3 ED _ hd hΔ hP
  have hW : QNormCount1 QM S3 ED (QC2.galOrbit ED i₀) := fun L hLp hLE hdiv =>
    hN QM S3 ED hd i₀ hd1 hpol hΔ L hLp hLE 1 hdiv
  exact graphCoverAt_of_sep hd hΔ hDx hP hA hL hE hW hs₀ D₀ (hG QM S3 ED hd i₀ hd1 hpol hΔ Dx hDx s₀ hs₀ D₀)

end Circle.QD
