import P.S3.ChartSecond3
import P.QA.Q16Final
import P.QA.UnitaryBound

/-!
# QD/Chart19 — Q19, part: B3.5 (`normalMaps`) and B3.6 (`secondForms_identity`) at the quarter

outline states no quarter form of B3.5–B3.7, B3.9 (ledger row Q19). The source uses them at `a = 1/4`
(`w3-setup.tex` (I8): "Lemma `lem:w2-central` is available"; `w3-norm.tex` `lem:w3-Zprops`). The section 3 chart
argument proved B3.5 and B3.6 in corrected pointwise forms (`P/S3/ChartNormal.lean`,
`P/S3/ChartSecond3.lean`; ledger: "fails where τ vanishes on K × K × K", hence `NondegPt`; `BEGood` for `b_E`):

* `S3.normalMaps_pt` is stated for any trio (no matched minimum): it holds at the quarter as it stands;
* `S3.secondForms_identity_good` uses its matched minimum only through the unitary bound `2r ≤ 2k + 2` (`hU MM`)
  and `b_D = b_E` (claim (4)); at the quarter both are proved (`QA.quarterUnitaryRankBound`, Q16
  `QA.quarter_bD_eq_bE_proved`), and the proof is the same (`GoodPt.secondForms_pt` over the trio).

* `quarter_normalMaps_pt` — B3.5 at the quarter (the corrected pointwise form).
* `quarter_secondForms_pt` — B3.6 at the quarter (the corrected form at good points).

B3.7 (`hessianIdentities`) and B3.9 (b) (`tangency`) are open in the main case too (ledger rows B3.7, B3.9b,
unowned; B3.9 (b) needs the linear-fibre lemma of the Gauss map, library); their quarter forms are not attempted.
-/

open Matrix Module Fuchs

noncomputable section

namespace Circle.QD

open S3

variable {m₁ m₂ m₃ : ℕ}

theorem quarter_nonempty3 (QM : QuarterModel m₁ m₂ m₃) : Nonempty3 m₁ m₂ m₃ :=
  ⟨by have := QM.counts.1; omega, by have := QM.counts.2.1; omega, by have := QM.counts.2.2; omega⟩

/-- **B3.5 at the quarter** (the corrected pointwise form of `normalMaps`) -/
theorem quarter_normalMaps_pt (QM : QuarterModel m₁ m₂ m₃) {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart QM.T Rsp G) (hsep : Sep G) {t : ℂ}
    {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) (hnd : NondegPt QM.T G t v) : ∃ ρ₀ : ℂ, ρ₀ ≠ 0 ∧
      (∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker QM.T t v, G.nu t v h = c) ∧
      DetRel G QM.T t v ρ₀ ∧
      (∀ h ∈ G.Kker QM.T t v, ∀ l ∈ G.Kker QM.T t v, ∀ p, G.theta QM.T t v ρ₀ h l p = 0) ∧
      G.y t v ∈ G.H0 QM.T t v ∧
      (∀ z, (∀ p, G.ωth QM.T t v ρ₀ z p = 0) ↔ z ∈ G.Kker QM.T t v) ∧
      (∀ h ∈ G.Kker QM.T t v, ∃ A, G.Represents QM.T t v ρ₀ h A) ∧
      (∀ h ∈ G.Kker QM.T t v, ∀ A, G.Represents QM.T t v ρ₀ h A →
        ∀ z p, G.ωth QM.T t v ρ₀ (A z) p = G.ωth QM.T t v ρ₀ z (A p)) :=
  normalMaps_pt (quarter_nonempty3 QM) hG hsep hpt hnd

/-- **B3.6 at the quarter** (the corrected form of `secondForms_identity` at good points),
with the quarter's unitary bound and Q16 -/
theorem quarter_secondForms_pt (QM : QuarterModel m₁ m₂ m₃) {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart QM.T Rsp G) (hsep : Sep G)
    (ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (hpt : G.Pt t v)
    (hρ : ∀ p, ∀ h ∈ G.Kker QM.T t v, ∀ l ∈ G.Kker QM.T t v,
      tau3 QM.T t p h l = ρ t v * FocalChart.det3 (G.nu t v p) (G.nu t v h) (G.nu t v l))
    (hnd : NondegPt QM.T G t v) (hbE : BEGood G QM.T t v (ρ t v)) :
    ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ G.Kker QM.T t v) ∧
      (∀ j, G.nu t v (vs j) = Pi.single j 1) ∧
      ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
        (∀ j, G.Represents QM.T t v (ρ t v) (vs j) (A j)) →
        ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
          G.ωth QM.T t v (ρ t v) (A j p) (A k q) = -G.ωth QM.T t v (ρ t v) (A k p) (A j q) := by
  obtain ⟨Q⟩ := exists_goodPt (quarter_nonempty3 QM) hG hsep hpt hnd
  exact Q.secondForms_pt (QA.quarterUnitaryRankBound QM) (pt_rank hG hpt)
    (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM) hρ hbE

end Circle.QD
