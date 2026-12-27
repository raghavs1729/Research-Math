import P.QC.QC2Prod
import P.QC.QC2Polar

/-!
# QC/QC2Orbit — the field `orbit` of Theorem B' (corrected form `QuarterOrbitD`)

**Statement finding**: the assembler's field `orbit` / Q26 `quarter_orbit`
(`∀ QM S3 ED, ∃ Δ, IsQuarterActive QM S3 ED Δ`) is false as encoded (pad `ED` with a form with `d = 0` nonzero on
`K^D ∖ 0`). Corrected: `QuarterOrbitD` = the same with the hypothesis `∀ s, 1 ≤ ED.d s`.

Source: `w3-orbit.tex`, `lem:w3-polar` (l.120–147), the definition of `Δ` (l.149–151), `lem:w3-response`
(l.265–287), `prop:w3-orbit` (i), (iv) (l.289–312); `w2-a6.tex` `lem:w2-tangency` (l.521–595), `prop:w2-planes`(b)
(l.984, proof l.1023).

Named inputs:
* `QuarterTangency` (`QC2Prod`): `lem:w2-tangency`(a) at the quarter;
* `QuarterPolar`: the polar pair on `ℋ_𝒪`, in the frame `S3.PolarII QM.T SD.Rsp (Hgen QM.T)`
  (`lem:w3-polar` (a)–(b), and the generic combination of the proof of (c));
* `QuarterResponse`: the polar pair on `𝒰_𝒪`, `S3.PolarII QM.T SD.Rsp (quarterU ED Δ)` for `Δ` the Galois orbit
  of the polar eigenform (`lem:w3-response` with `lem:w3-polar`(b));
* `QuarterMultOne`: multiplicity one of `Δ` in every product formula (`prop:w2-planes`(b) through
  `prop:w3-orbit`(iv)); `MultOneDelta` at the quarter.

Proved here: `Δ` := Galois orbit of the polar eigenform `ℓ` (`polar_index` on `H`), `IsOrbit Δ`, `d = 1` on `Δ`
(`d_eq_of_conj`), every member of `Δ` nonzero on `𝒰` (`polar_index` on `𝒰` gives a member of `active 𝒰 ⊆ Δ`, then
conjugation), the product formula (`quarter_prodFormula`), and the trace identity (`QC.isQuarterActive_of_prod`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QC2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃

/-! ## the Galois orbit -/

/-- the `Gal(K̄/K)`-orbit of the eigenform `i₀` (restrictions to `H`) -/
def galOrbit {T : Trio m₁ m₂ m₃} (ED : EigenData T) (i₀ : Fin ED.n) : Finset (Fin ED.n) := by
  classical
  exact Finset.univ.filter fun s =>
    ∃ σ : 𝕂 ≃ₐ[Kz] 𝕂, ∀ h ∈ Hgen T, ED.lam s (toBar h) = σ (ED.lam i₀ (toBar h))

theorem mem_galOrbit {T : Trio m₁ m₂ m₃} (ED : EigenData T) (i₀ s : Fin ED.n) :
    s ∈ galOrbit ED i₀ ↔ ∃ σ : 𝕂 ≃ₐ[Kz] 𝕂, ∀ h ∈ Hgen T, ED.lam s (toBar h) = σ (ED.lam i₀ (toBar h)) := by
  classical
  simp [galOrbit]

theorem galOrbit_isOrbit {T : Trio m₁ m₂ m₃} (ED : EigenData T) (i₀ : Fin ED.n) :
    ED.IsOrbit ↑(galOrbit ED i₀) := by
  refine ⟨⟨i₀, (mem_galOrbit ED i₀ i₀).2 ⟨AlgEquiv.refl, fun h _ => rfl⟩⟩, fun s hs s' hs' => ?_⟩
  obtain ⟨σ, hσ⟩ := (mem_galOrbit ED i₀ s).1 hs
  obtain ⟨σ', hσ'⟩ := (mem_galOrbit ED i₀ s').1 hs'
  refine ⟨σ.symm.trans σ', fun h hh => ?_⟩
  rw [hσ' h hh, hσ h hh, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

theorem galOrbit_d {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (i₀ : Fin ED.n) : ∀ s ∈ galOrbit ED i₀, ED.d s = ED.d i₀ := by
  intro s hs
  obtain ⟨σ, hσ⟩ := (mem_galOrbit ED i₀ s).1 hs
  exact d_eq_of_conj ED J hJ hJ0 σ i₀ s hσ

theorem quarterU_le {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    quarterU ED Δ ≤ Hgen T :=
  Submodule.span_le.2 fun _ hh => hh.1

/-! ## named inputs -/

/-- **named input (`lem:w3-polar` (a)–(b))**: the polar pair on `ℋ_𝒪`, in the frame of `PolarII` -/
def QuarterPolar : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T), PolarII QM.T SD.Rsp (Hgen QM.T)

/-- **named input (`lem:w3-response` with `lem:w3-polar` (b))**: the polar pair on `𝒰_𝒪` for `Δ` the Galois
orbit of an eigenform `i₀` with `d = 1` taking a polar value on a regular section of `ℋ_𝒪` (the eigenform `ℓ` of
`lem:w3-polar`(c)) -/
def QuarterResponse : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → IsPolarOn ED (Hgen QM.T) i₀ →
      PolarII QM.T SD.Rsp (quarterU ED (galOrbit ED i₀))

/-- **named input (`prop:w2-planes` (b) via `prop:w3-orbit` (iv))**: every product formula has multiplicity one on
`Δ` (`MultOneDelta`, at the quarter) -/
def QuarterMultOne : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → IsPolarOn ED (Hgen QM.T) i₀ →
      ∀ mult, ProdFormula QM SD ED mult → ∀ l, ∀ s ∈ galOrbit ED i₀, mult l s = 1

/-- **the field `orbit`, corrected** (Statement finding: hypothesis `∀ s, 1 ≤ ED.d s` added) -/
def QuarterOrbitD : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∃ Δ : Finset (Fin ED.n), IsQuarterActive QM SD ED Δ

/-! ## the field -/

/-- **`IsQuarterActive` at one quarter model** -/
theorem quarter_orbit_of (hT : QuarterTangency) (hP : QuarterPolar) (hR : QuarterResponse)
    (hM : QuarterMultOne) (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) : ∃ Δ : Finset (Fin ED.n), IsQuarterActive QM SD ED Δ := by
  classical
  -- the polar eigenform `ℓ = i₀` and its orbit
  obtain ⟨i₀, hd1, hpolH, -, J, hJ, hJ0⟩ :=
    polar_index QM.T SD.Rsp ED hd (Hgen QM.T) le_rfl (hP QM SD)
  set Δ := galOrbit ED i₀ with hΔ
  have horb := galOrbit_isOrbit ED i₀
  have hdΔ : ∀ s ∈ Δ, ED.d s = 1 := fun s hs => (galOrbit_d ED J hJ hJ0 i₀ s hs).trans hd1
  -- a member of `Δ` nonzero on `𝒰`, then all of them
  obtain ⟨i₁, -, -, ⟨U, hU, hne⟩, -⟩ :=
    polar_index QM.T SD.Rsp ED hd (quarterU ED Δ) (quarterU_le ED Δ) (hR QM SD ED hd i₀ hd1 hpolH)
  have hi₁ : i₁ ∈ Δ := QC.active_quarterU_subset ED Δ ⟨U, hU, hne⟩
  have hnz : ∀ s ∈ Δ, ∃ Y ∈ quarterU ED Δ, ED.lam s (toBar Y) ≠ 0 := by
    intro s hs
    obtain ⟨σ, hσ⟩ := horb.2 i₁ hi₁ s hs
    refine ⟨U, hU, fun h0 => hne ?_⟩
    rw [hσ U (quarterU_le ED Δ hU)] at h0
    exact (map_eq_zero_iff σ σ.injective).1 h0
  -- product formula with multiplicity one, trace identity
  obtain ⟨mult, hprod⟩ := quarter_prodFormula hT QM SD ED
  exact ⟨Δ, QC.isQuarterActive_of_prod QM SD ED Δ horb hdΔ hnz mult hprod
    (hM QM SD ED hd i₀ hd1 hpolH mult hprod)⟩

/-- **the field `orbit` of `quarter_of`, corrected form**, from the four named inputs -/
theorem quarter_orbit_field (hT : QuarterTangency) (hP : QuarterPolar) (hR : QuarterResponse)
    (hM : QuarterMultOne) : QuarterOrbitD :=
  fun QM SD ED hd => quarter_orbit_of hT hP hR hM QM SD ED hd

/-- **Q26 corrected** (`quarter_orbit` with `∀ s, 1 ≤ ED.d s`) -/
theorem quarter_orbitD (hT : QuarterTangency) (hP : QuarterPolar) (hR : QuarterResponse)
    (hM : QuarterMultOne) (_hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T)
    (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s) : ∃ Δ : Finset (Fin ED.n), IsQuarterActive QM SD ED Δ :=
  quarter_orbit_of hT hP hR hM QM SD ED hd

end Circle.QC2
