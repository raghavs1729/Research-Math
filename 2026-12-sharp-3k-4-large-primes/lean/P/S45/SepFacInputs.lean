import P.S45.RootChartOne
import P.S45.SepFacMain

/-!
# S45/SepFacInputs — the join: `SepInputs` with the root as data, pinned by the distinguished chart

`SepInputsAt MM S3 ED Δ Dx G`: the inputs of `SepInputs` (`SepHFactor`) at one active orbit, with the root
`w ∈ 𝕂(ℓ)`, `w^{|Δ|} = z` carried as data together with its pin `RootAtChart G AF w` (`RootChartDefs`; NOT the polar cover's
`IsPinnedRoot`), and `hfac`, `hgraph`, `hmult` stated at that one `w` (in `SepInputs` they are asked at every root
with `ChartAtOne AF w`, which does not pin the root). `ChartAtOne AF w` is no longer an input: it follows from the
pin (`chartAtOne_of_rootAtChart`).

* `SepInputsAt.toPreE`, `SepInputsAt.extra`: the consumer data of `cover_field_preE`.
* **`cover_field_sepF'`**: the field `cover` from `NormGridHyp`, the two graph inputs, `PolarE`, and `SepInputsAt` at
  every active orbit.
* `SepInputsAt.ofLogDer`: the same with `hconj` replaced by P1 (`LogDerOn`) and P2 (`SepOn`) for the chosen factors
  (`sepConjAt_of_sepF`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **the inputs at one active orbit, with the root as data pinned by the distinguished chart** -/
structure SepInputsAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃))
    (G : FocalChart m₁ m₂ m₃) where
  s₀ : Fin ED.n
  hs₀ : s₀ ∈ Δ
  AF : ActiveForm ED Δ Dx s₀
  hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0
  hi : ∀ i a, listOf a = i →
    alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv)
  hii : ∀ i v, ∀ g ∈ Gsp ED Δ,
    ∑ a, dDir Dx v (alphaLog 𝕂 MM.T AF.nv i a) * g a +
      (∑ a, alphaLog 𝕂 MM.T AF.nv i a * v a) * (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) = 0
  hiii : ∀ i, ∀ g ∈ kerF 𝕂 MM.T, ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a = ED.lam s₀ g
  hU : ConormalUnique ED s₀
  hsub : Submersive AF
  /-- the root of the power cover, as data -/
  w : 𝕂
  hwE : w ∈ eigenField ED s₀
  hw : w ^ Δ.card = polyBar (X none)
  /-- the pin: `w → 1` on the distinguished chart -/
  hroot : RootAtChart G AF w
  /-- rows (2)/(3): the factors exist, with `hvan`, at this root -/
  hfac : SepFactorExists S3 AF w
  /-- row (2): `F_conj` -/
  hconj : SepConjAt S3 Δ.card
  /-- the chart argument: `u_i ∣ F_i(1,x)`, for every choice of the factors at this root -/
  hgraph : ∀ i p, IsSepFactor S3 AF w Δ.card i p → Circle.uPoly i ∣ atOne p
  /-- the multiplicity argument: multiplicity one in the numerator of `S_*`, for every choice of the factors at this root -/
  hmult : ∀ F : Fin 3 → Pwx m₁ m₂ m₃, (∀ i, IsSepFactor S3 AF w Δ.card i (F i)) →
    ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 MM.T AF.ρ AF.nv * evw w Den = evw w Num →
      (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
      ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁

variable {G : FocalChart m₁ m₂ m₃}

/-- the chart at `w = 1` for the root of `SepInputsAt` -/
theorem SepInputsAt.chart (inp : SepInputsAt MM S3 ED Δ Dx G) : ChartAtOne inp.AF inp.w :=
  chartAtOne_of_rootAtChart ⟨MM.minimal.1, MM.minimal.2.1, MM.minimal.2.2.1⟩ inp.hroot

/-- `SepCoverPreE` from `SepInputsAt` (`F := sepF`) -/
def SepInputsAt.toPreE (inp : SepInputsAt MM S3 ED Δ Dx G) : SepCoverPreE MM S3 ED Δ Dx where
  s₀ := inp.s₀
  hs₀ := inp.hs₀
  AF := inp.AF
  hS := inp.hS
  hi := inp.hi
  hii := inp.hii
  hiii := inp.hiii
  hU := inp.hU
  hsub := inp.hsub
  w := inp.w
  hw := inp.hw
  hwE := inp.hwE
  F := sepF S3 inp.AF inp.w
  hvan := fun i => (sepF_spec inp.hfac i).2.2

/-- `SepExtraH` from `SepInputsAt` -/
theorem SepInputsAt.extra (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (inp : SepInputsAt MM S3 ED Δ Dx G) :
    Nonempty (SepExtraH ((inp.toPreE.toPre hΔ).toIn hDx)) := by
  have hF := sepF_spec inp.hfac
  exact ⟨⟨fun l => (hF l).1, fun l => (hF l).2.1,
    fun l => inp.hconj l _ (hF l).1 (hF l).2.1,
    fun l => inp.hgraph l _ (hF l),
    fun Num Den hDen hrat hcop => ⟨inp.hmult _ hF Num Den hDen hrat hcop,
      inp.chart Num Den hDen hrat hcop⟩⟩⟩

/-- **the field `cover`** from `NormGridHyp`, the two graph inputs, `PolarE`, and `SepInputsAt` (root pinned by the
distinguished chart) at every active orbit -/
theorem cover_field_sepF' (hG : NormGridHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (hC : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃),
        PdExt Dx ∧ Nonempty (SepInputsAt MM S3 ED Δ Dx G)) :
    CoverFieldStmt :=
  cover_field_preE hG hA hL hP fun MM S3 ED Δ hΔ => by
    obtain ⟨Dx, G, hDx, ⟨inp⟩⟩ := hC MM S3 ED Δ hΔ
    exact ⟨Dx, hDx, inp.toPreE, inp.extra hΔ hDx⟩

/-- **`F_conj` at the pinned root from P1 and P2** (`sepConjAt_of_sepF`): the field `hconj` of
`SepInputsAt` from `LogDerOn` and `SepOn` for the chosen factors `sepF` -/
theorem hconj_of_logDer (hDx : PdExt Dx) (horb : ED.IsOrbit ↑Δ) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ)
    {AF : ActiveForm ED Δ Dx s₀} {w : 𝕂} (hw : w ^ Δ.card = polyBar (X none))
    (hfac : SepFactorExists S3 AF w)
    (h : ∀ i : Fin 3, ∃ 𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃),
      (∀ Y ∈ 𝒴, fieldK Y ∈ Hgen MM.T) ∧ LogDerOn ED s₀ w i (sepF S3 AF w i) 𝒴 ∧ SepOn ED Δ 𝒴) :
    SepConjAt S3 Δ.card :=
  sepConjAt_of_sepF hDx horb hs₀ hw hfac h

end Sep

end S45

end Circle
