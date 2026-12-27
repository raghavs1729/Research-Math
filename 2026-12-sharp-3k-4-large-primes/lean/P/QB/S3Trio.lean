import P.Circle.QStatements

/-!
# QB/S3Trio — `quarter_S3` (Q17–Q20) from §3 statements over a `Trio`

`S3Data T` (S45Statements) needs: a separated rational response `Rsp` with the line property
(`IsLineResponse`), a focal chart for it (`IsFocalChart`), and projected equations (`IsProjEq` +
irreducible, Laurent-primitive, `x`-homogeneous). §3 statements (S3Statements) produce these
over a `MatchedMinimum`, which a quarter model is not (`1/4 < a` fails, counts and matching differ).

**Check (rule 4).** What the quarter proof uses for Q17–Q20 (BLUEPRINT-QUARTER Q17–Q20 and table A′;
QUARTER.md l.80–109) is only: the trio, nonempty lists, equal masses and rational endpoints ("rational
balanced model", focalcentral), lift avoidance, `r = k + 1` and `j = 0` (Q11), and `b_D = b_E` (Q16).
The §3 building blocks already formalized (`P/S3/{Adapted, FocalMatrix,
LineGeneric, LineResidual, RankBound, Residual, Schur, Slice}.lean`) take a `Trio`, not a
`MatchedMinimum`; only `Jacobian.lean` (B3.13, not needed for `S3Data`) mentions `MM.T`.
So the §3 statements are stated here over a `Trio` satisfying `S3Hyp` (exactly that list), and
`quarter_S3` follows from them.

Order at the quarter (QUARTER.md l.80–95): the chart comes first with `F` defined by elimination
(analytic), and Q18 then makes `F` separated, rational and homogeneous of degree one. Since `IsFocalChart`
is stated relative to a `SeparatedResponse`, Q17 and Q18 are bundled in `FocalChartTrio`.

* `S3Hyp` — the hypotheses above for a trio.
* `FocalChartTrio` — Q17–Q18 over a trio: a separated response with the line property and a focal chart.
* `ProjEqTrio` — Q20 over a trio: projected equations of the chart's graph.
* `S3Hyp.of_quarter` — a quarter model with the conclusions of Q11 and Q16 satisfies `S3Hyp` (proved).
* `quarter_S3'` — `Nonempty (S3Data QM.T)` from `FocalChartTrio`, `ProjEqTrio`, Q11 and Q16 (proved).

-/

open MvPolynomial

noncomputable section

namespace Circle

namespace QB

variable {m₁ m₂ m₃ : ℕ}

/-- the hypotheses on a trio that Q17–Q20 use at the quarter -/
structure S3Hyp (T : Trio m₁ m₂ m₃) : Prop where
  counts : 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ m₃
  massAB : T.A.mass = T.B.mass
  massAC : T.A.mass = T.C.mass
  liftAvoid : T.LiftAvoid
  rational : T.Rational
  /-- Q11: `r = k + 1` -/
  rank : twoR T = twoK T + 2
  /-- Q11: `j = 0` generically on `E` -/
  j0 : jOf T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0
  /-- Q16: `b_D = b_E` -/
  bD : bDs T = bEs T

/-- **Q17–Q18 over a trio** (focallocus l.31–56, focalpole l.1–99, focallocus l.58–109): a separated
rational response of degree one with the line property and a focal chart for it. -/
def FocalChartTrio : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), S3Hyp T →
    ∃ (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃),
      IsLineResponse T Rsp ∧ IsFocalChart T Rsp G

/-- **Q20 over a trio** (positiveorbit l.259–306): each list has an irreducible, Laurent-primitive,
`x`-homogeneous equation cutting out the projected graph of the chart. -/
def ProjEqTrio : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), S3Hyp T →
    ∀ (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃),
      IsLineResponse T Rsp → IsFocalChart T Rsp G →
      ∃ f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∀ l,
        IsProjEq (G.graphPoints T) l (f l) ∧ Irreducible (f l) ∧ LaurentPrimitive (f l) ∧
          HomogX (f l)

/-- a quarter model with the conclusions of Q11 and Q16 satisfies `S3Hyp` -/
theorem S3Hyp.of_quarter (QM : QuarterModel m₁ m₂ m₃)
    (h11 : twoR QM.T = twoK QM.T + 2 ∧ jOf QM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (h16 : bDs QM.T = bEs QM.T) : S3Hyp QM.T where
  counts := ⟨le_trans (by norm_num) QM.counts.1, le_trans (by norm_num) QM.counts.2.1,
    le_trans (by norm_num) QM.counts.2.2⟩
  massAB := QM.massA.trans QM.massB.symm
  massAC := QM.massA.trans QM.massC.symm
  liftAvoid := QM.liftAvoid
  rational := QM.rational
  rank := h11.1
  j0 := h11.2
  bD := h16

/-- the §3 data from `S3Hyp` and the two trio statements -/
theorem s3Data_of_trio (hFC : FocalChartTrio) (hPE : ProjEqTrio) {T : Trio m₁ m₂ m₃} (hT : S3Hyp T) :
    Nonempty (S3Data T) := by
  obtain ⟨Rsp, G, hR, hG⟩ := hFC T hT
  obtain ⟨f, hf⟩ := hPE T hT Rsp G hR hG
  exact ⟨⟨Rsp, hR, G, hG, f, hf⟩⟩

/-- **Q17–Q20**: `S3Data` at the quarter from the trio statements and the conclusions of Q11, Q16 -/
theorem quarter_S3' (hFC : FocalChartTrio) (hPE : ProjEqTrio) (QM : QuarterModel m₁ m₂ m₃)
    (h11 : twoR QM.T = twoK QM.T + 2 ∧ jOf QM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (h16 : bDs QM.T = bEs QM.T) : Nonempty (S3Data QM.T) :=
  s3Data_of_trio hFC hPE (S3Hyp.of_quarter QM h11 h16)

end QB

end Circle
