import P.S3.Orbit15Polar
import P.S3.OrbitCount

/-!
# S3/Orbit15Main — B3.15 (`OrbitHyp`, corrected: `OrbitHypD`) from named inputs

**Statement findings.**
1. `S3.OrbitHyp`, asked for every `ED : EigenData MM.T` in `ActiveOrbitInput'`, is false as encoded: an index with
   `d = 0` is invisible to `sum_d` and `factor`, so a padded `ED` can carry a form that is nonzero on every nonzero
   `𝒰 ⊆ H`; it is then active, while `OrbitHyp` needs `d = 1` on the active set. Corrected: only `ED` with all
   `d ≥ 1` (as `pruneED`). The same applies to the assembler's field `orbit` (`IsPositiveActive`).
2. `𝒰 ⊆ H` (where `EigenData` pins the forms) is known only under `IK.QInt MM.T Q`: `OrbitHypD` adds this
   hypothesis (the frame of `PolarGap`).

**What is proved here (compiles, standard axioms).**
* `active_eq_orbit` (one plane): from `PolarAt 𝒰`, `PolarAllAt 𝒰`, `GraphPolar sℓ` and the degree statement at `𝒰`:
  `d sℓ = 1` and `active 𝒰 = orbit(sℓ)`.
* `orbitHypD_of`: `OrbitHypD MM S3 ED (orbitFinset ED sℓ) dF L q₀` for every `dF`, `L ≥ 2m₃+1`, `q₀ > 0`, from
  `SectionsInput` (only to know that one nonzero gap plane exists), `PolarGap`, `PolarAllGap`, `GraphPolar sℓ`,
  `OrbitDegree`.
* `posActiveCore_multOneD`, `orbit_fieldD`: the downstream with the corrected inputs.

**Named inputs (NOT proved here).** `PolarGap` (B3.14, verbatim), `PolarAllGap` (B3.14 (iii) for every
regular section: the source's form), `GraphInput` (B3.16: the eigenform of the graph chart, w2-a6 l.983–1003),
`DegreeInput` (the degree argument of Proposition `w2-orbit`, w2-a6 l.939–955: an orbit all of whose members are
integral on every regular section of `𝒰` vanishes on `𝒰`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

/-! ## the frame -/

/-- a property of the positive plane at every gap twist (the frame of `PolarGap`) -/
def AtGaps (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (P : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) → Prop) : Prop :=
  ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
    ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt MM.T Q → ∀ k : ℕ, η * Q ≤ k →
      MM.T.GammaSpan Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
        MM.T.GammaSpan Rsp Q ![true, true, false] L dF k →
      MM.T.posPlane Rsp Q ![true, true, false] L dF k ≠ ⊥ →
      P (MM.T.posPlane Rsp Q ![true, true, false] L dF k)

theorem polarGap_iff {MM : MatchedMinimum m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} :
    PolarGap MM Rsp ↔ AtGaps MM Rsp (PolarAt MM.T Rsp) := Iff.rfl

theorem atGaps_and {MM : MatchedMinimum m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {P P' : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) → Prop}
    (h : AtGaps MM Rsp P) (h' : AtGaps MM Rsp P') : AtGaps MM Rsp (fun 𝒰 => P 𝒰 ∧ P' 𝒰) := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := h dF L q₀ hq hL η hη
  obtain ⟨Q₂, hQ₂⟩ := h' dF L q₀ hq hL η hη
  exact ⟨max Q₁ Q₂, fun Q _ hQ hA hI k hk hg hne =>
    ⟨hQ₁ Q (le_trans (le_max_left _ _) hQ) hA hI k hk hg hne,
     hQ₂ Q (le_trans (le_max_right _ _) hQ) hA hI k hk hg hne⟩⟩

/-- `𝒰 ⊆ H` at every gap twist (`k ≥ ηQ ≥ L` for large `Q`) -/
theorem atGaps_le_H (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) :
    AtGaps MM Rsp (· ≤ Hgen MM.T) := by
  intro dF L q₀ _ hL η hη
  refine ⟨⌈(L : ℝ) / η⌉₊, fun Q _ hQ _ hI k hk _ _ => ?_⟩
  have hLk : L ≤ k := by
    have h1 : (L : ℝ) / η ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast hQ)
    have h2 : (L : ℝ) ≤ η * Q := by rw [div_le_iff₀ hη] at h1; linarith
    exact_mod_cast h2.trans hk
  exact IK.posPlane_le_Hgen MM.T Q Rsp L dF k hI MM.balanced MM.liftAvoid hL hLk

/-- **B3.14 (iii) for every regular section, at every gap twist** -/
def PolarAllGap (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  AtGaps MM Rsp (PolarAllAt MM.T Rsp)

/-- the degree statement at one plane: an orbit integral on every regular section vanishes on `𝒰` -/
def DegreeAt {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  ∀ s, (∀ t ∈ orbitSet ED s, ∀ Y', RegSecE 𝒰 Y' → val (lamΩ ED t (fun a => φ (Y' a))) ≤ 1) →
    ∀ Y ∈ 𝒰, ED.lam s (toBar Y) = 0

/-- **the degree argument of Proposition `w2-orbit`** (w2-a6 l.939–955), at every gap twist -/
def OrbitDegree (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  AtGaps MM S3.Rsp (DegreeAt ED)

/-- **`OrbitHyp`, corrected** (Statement finding 2: the hypothesis `IK.QInt MM.T Q` is added) -/
def OrbitHypD (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (Δ : Finset (Fin ED.n))
    (dF L q₀ : ℕ) : Prop :=
  ED.IsOrbit ↑Δ ∧ (∀ s ∈ Δ, ED.d s = 1) ∧
  ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ, ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt MM.T Q → ∀ k : ℕ, η * Q ≤ k →
    MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
      MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k →
    MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k ≠ ⊥ →
    ED.active (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) = ↑Δ

/-- `OrbitHypD` gives `OrbitHyp` when every admissible order satisfies `QInt` -/
theorem orbitHyp_of_D {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} {dF L q₀ : ℕ} (hq : ∀ Q, q₀ ∣ Q → IK.QInt MM.T Q)
    (h : OrbitHypD MM S3 ED Δ dF L q₀) : OrbitHyp MM S3 ED Δ dF L q₀ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun η hη => ?_⟩
  obtain ⟨Q₁, hQ₁⟩ := h3 η hη
  exact ⟨Q₁, fun Q _ hQ hA => hQ₁ Q hQ hA (hq Q hA.2)⟩

/-! ## one plane -/

/-- **B3.15 at one plane**: `d sℓ = 1`, `active 𝒰 = orbit(sℓ)`, and a minor `J` with `det ω_J ≠ 0` -/
theorem active_eq_orbit {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (ED : EigenData T)
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hG : GraphPolar T Rsp ED sℓ)
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (hU : 𝒰 ≤ Hgen T)
    (hpol : PolarAt T Rsp 𝒰) (hall : PolarAllAt T Rsp 𝒰) (hdeg : DegreeAt ED 𝒰) :
    ED.d sℓ = 1 ∧ ED.active 𝒰 = orbitSet ED sℓ ∧
      ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
        (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := by
  obtain ⟨-, Y', hY', g, hg0, hs, h3⟩ := polarAt_unpack hpol
  obtain ⟨i₀, hdi, -, hoth⟩ := polar_index ED hd 𝒰 hU Y' hY'.1 hg0 h3
  have hpolℓ := polar_of_graph ED hG hU hY' hg0 hs
  have hi0 : sℓ = i₀ := by
    by_contra hne; exact absurd (hoth sℓ hne) (not_le.2 hpolℓ)
  have hact : sℓ ∈ ED.active 𝒰 := by
    by_contra hno
    have hz : ∀ U ∈ 𝒰, ED.lam sℓ (toBar U) = 0 := fun U hU' => by
      by_contra hne; exact hno ⟨U, hU', hne⟩
    have := (span_facts ED 𝒰 hU Y' hY'.1).2 sℓ hz
    rw [this, map_zero] at hpolℓ
    simp at hpolℓ
  refine ⟨hi0 ▸ hdi, ?_, ?_⟩
  · ext s
    constructor
    · intro hs'
      by_contra hno
      obtain ⟨Y, hY, hne⟩ := hs'
      apply hne
      refine hdeg s (fun t ht Y'' hY'' => integral_off_polar ED hd hG hU hpol hall hY'' t ?_) Y hY
      intro hts; exact hno (orbit_symm (hts ▸ ht))
    · intro ht; exact active_orbit ED hU hact ht
  · obtain ⟨J, hJ, hdet, -⟩ := h3
    refine ⟨J, by rw [hJ, rank_chart], ?_⟩
    have e : omJ T J = (Matrix.of fun a b : J => omegaGen T a.1 b.1).map ι := by
      ext a b; simp [omJ, iota_omega]
    intro h0
    apply hdet
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

/-! ## a nonzero gap plane exists (from the many sections and the descent) -/

theorem exists_gap (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (dF L q₀ Q₀ : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hmany : ManySections MM S3 dF L q₀ Q₀ ε) (hdesc : Orb.DescentHyp' MM S3 dF L q₀) :
    ∃ η : ℝ, 0 < η ∧ ∃ Q₂ : ℕ, ∀ Q, ∀ [NeZero Q], Q₂ ≤ Q → Admissible q₀ Q → ∃ k : ℕ, η * Q ≤ k ∧
      MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
        MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k ∧
      MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k ≠ ⊥ := by
  classical
  set s := Fintype.card (Idx m₁ m₂ m₃) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have := MM.counts; omega
  set η : ℝ := ε / (2 * s) with hη
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hη0 : 0 < η := div_pos hε (by positivity)
  obtain ⟨Q₁, hQ₁⟩ := hdesc η hη0
  set Q₃ : ℕ := ⌈(2 * (s : ℝ) + 2 * (L : ℝ) + 2) / ε⌉₊ with hQ₃
  refine ⟨η, hη0, max (max Q₀ Q₁) Q₃, fun Q _ hQ hA => ?_⟩
  have hQ0 : Q₀ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
  have hQ1 : Q₁ ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
  have hQ3 : Q₃ ≤ Q := le_trans (le_max_right _ _) hQ
  have hQr : (2 * (s : ℝ) + 2 * (L : ℝ) + 2) / ε ≤ Q := le_trans (Nat.le_ceil _) (by rw [← hQ₃]; exact_mod_cast hQ3)
  have hQr' : 2 * (s : ℝ) + 2 * (L : ℝ) + 2 ≤ ε * Q := by
    rw [div_le_iff₀ hε] at hQr; linarith
  set g := ⌈η * Q⌉₊ with hg
  set k₁ := ⌈ε * Q⌉₊ with hk₁
  have hηQ : η * Q * (2 * s) = ε * Q := by rw [hη]; field_simp
  have hg1 : (g : ℝ) < η * Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk₁1 : ε * Q ≤ k₁ := Nat.le_ceil _
  have hsg : s * g ≤ k₁ := by
    have : (s : ℝ) * g ≤ k₁ := by
      have h1 : (s : ℝ) * g ≤ s * (η * Q + 1) := mul_le_mul_of_nonneg_left hg1.le hs0.le
      nlinarith
    exact_mod_cast this
  obtain ⟨k, hk1, hk2, hgk, hgap, hne⟩ :=
    exists_gap_chain (fun k => MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k)
      (gammaSpan_anti MM.T S3.Rsp Q _ L dF) g k₁ hsg (hmany Q hQ0 hA)
  have hkηQ : η * Q + L ≤ k := by
    have h1 : ((k₁ - (s - 1) * g : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
    have h2 : ((s - 1) * g : ℕ) ≤ k₁ := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hsg
    have h3 : ((k₁ - (s - 1) * g : ℕ) : ℝ) = k₁ - ((s : ℝ) - 1) * g := by
      rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_sub hs1]; push_cast; ring
    rw [h3] at h1
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have h4 : ((s : ℝ) - 1) * g ≤ ((s : ℝ) - 1) * (η * Q + 1) :=
      mul_le_mul_of_nonneg_left hg1.le (by linarith)
    nlinarith
  have hηk : η * Q ≤ k := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  exact ⟨k, hηk, hgap, hQ₁ Q hQ1 hA k hηk hgap hne⟩

/-! ## B3.15 -/

/-- the four plane-wise inputs together -/
def PlaneInputs {T : Trio m₁ m₂ m₃} (Rsp : SeparatedResponse m₁ m₂ m₃) (ED : EigenData T)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  𝒰 ≤ Hgen T ∧ PolarAt T Rsp 𝒰 ∧ PolarAllAt T Rsp 𝒰 ∧ DegreeAt ED 𝒰

theorem atGaps_inputs {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hP : PolarGap MM S3.Rsp) (hPA : PolarAllGap MM S3.Rsp) (hD : OrbitDegree MM S3 ED) :
    AtGaps MM S3.Rsp (PlaneInputs S3.Rsp ED) :=
  atGaps_and (atGaps_le_H MM S3.Rsp) (atGaps_and hP (atGaps_and hPA hD))

/-- **B3.15 (corrected `OrbitHyp`)** for `Δ` = the Galois orbit of the graph eigenform `sℓ` -/
theorem orbitHypD_of (hS : Orb.SectionsInput) {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} (hd : ∀ s, 1 ≤ ED.d s) (hP : PolarGap MM S3.Rsp) (hPA : PolarAllGap MM S3.Rsp)
    {sℓ : Fin ED.n} (hG : GraphPolar MM.T S3.Rsp ED sℓ) (hD : OrbitDegree MM S3 ED) :
    ∀ dF L q₀ : ℕ, 2 * m₃ + 1 ≤ L → 0 < q₀ → OrbitHypD MM S3 ED (orbitFinset ED sℓ) dF L q₀ := by
  have hin := atGaps_inputs hP hPA hD
  -- one nonzero gap plane: `d sℓ = 1` and a minor `J`
  have hone : ED.d sℓ = 1 ∧ ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen MM.T).rank ∧
      (Matrix.of fun a b : J => omegaGen MM.T a.1 b.1).det ≠ 0 := by
    obtain ⟨L, dF, q₀, Q₀, ε, hε, hq₀, hL, hm⟩ := Orb.manySectionsInput_of hS MM S3
    obtain ⟨D, hD0, hDQ⟩ := exists_denom MM
    have hqD : ∀ Q, q₀ * D ∣ Q → IK.QInt MM.T Q := fun Q h => hDQ Q (dvd_trans (dvd_mul_left _ _) h)
    obtain ⟨η, hη, Q₂, hQ₂⟩ := exists_gap MM S3 dF L (q₀ * D) Q₀ ε hε (Orb.manySections_mono D hm)
      (Orb.descentHyp' MM S3 dF L (q₀ * D) hL hqD)
    obtain ⟨Q₁, hQ₁⟩ := hin dF L (q₀ * D) (Nat.mul_pos hq₀ hD0) hL η hη
    set Q := q₀ * D * (Q₁ + Q₂ + 1) with hQdef
    have hQpos : 0 < Q := Nat.mul_pos (Nat.mul_pos hq₀ hD0) (by omega)
    haveI : NeZero Q := ⟨hQpos.ne'⟩
    have hQge : Q₁ + Q₂ + 1 ≤ Q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hq₀ hD0)
    have hA : Admissible (q₀ * D) Q := ⟨hQpos, dvd_mul_right _ _⟩
    obtain ⟨k, hk, hgap, hne⟩ := hQ₂ Q (by omega) hA
    obtain ⟨hU, hpol, hall, hdeg⟩ := hQ₁ Q (by omega) hA (hqD Q (dvd_mul_right _ _)) k hk hgap hne
    obtain ⟨h1, -, hJ⟩ := active_eq_orbit ED hd hG hU hpol hall hdeg
    exact ⟨h1, hJ⟩
  obtain ⟨hd1, J, hJ, hdet⟩ := hone
  intro dF L q₀ hL hq₀
  refine ⟨by rw [coe_orbitFinset]; exact isOrbit_orbitSet ED sℓ, fun t ht => ?_, fun η hη => ?_⟩
  · rw [← Finset.mem_coe, coe_orbitFinset] at ht
    rw [d_orbitSet ED hd J hJ hdet ht, hd1]
  · obtain ⟨Q₁, hQ₁⟩ := hin dF L q₀ hq₀ hL η hη
    refine ⟨Q₁, fun Q _ hQ hA hI k hk hgap hne => ?_⟩
    obtain ⟨hU, hpol, hall, hdeg⟩ := hQ₁ Q hQ hA hI k hk hgap hne
    rw [coe_orbitFinset]
    exact (active_eq_orbit ED hd hG hU hpol hall hdeg).2.1

/-! ## the inputs, quantified, and the downstream with the corrections -/

/-- **input B3.16**: every `EigenData` with all `d ≥ 1` has the eigenform of the graph chart -/
def GraphInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∃ sℓ, GraphPolar MM.T S3.Rsp ED sℓ

/-- **input: the degree argument of Proposition `w2-orbit`** -/
def DegreeInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → OrbitDegree MM S3 ED

/-- **input B3.14 in the source's form** (`PolarGap` together with (iii) for every regular section) -/
def PolarInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), PolarGap MM S3.Rsp ∧ PolarAllGap MM S3.Rsp

/-- **B3.15, quantified**: for every `ED` with all `d ≥ 1`, the orbit of the graph eigenform satisfies `OrbitHypD`
in every frame -/
theorem orbit15 (hS : Orb.SectionsInput) (hP : PolarInput) (hG : GraphInput) (hD : DegreeInput) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∃ sℓ, GraphPolar MM.T S3.Rsp ED sℓ ∧
        ∀ dF L q₀ : ℕ, 2 * m₃ + 1 ≤ L → 0 < q₀ → OrbitHypD MM S3 ED (orbitFinset ED sℓ) dF L q₀ := by
  intro m₁ m₂ m₃ MM S3 ED hd
  obtain ⟨sℓ, hsℓ⟩ := hG MM S3 ED hd
  exact ⟨sℓ, hsℓ, orbitHypD_of hS hd (hP MM S3).1 (hP MM S3).2 hsℓ (hD MM S3 ED hd)⟩

/-- **`ActiveOrbitInput'`, corrected**: only `ED` with all `d ≥ 1`, and `OrbitHypD` -/
def ActiveOrbitInputD : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∃ Δ : Finset (Fin ED.n),
      (∀ dF L q₀ : ℕ, 2 * m₃ + 1 ≤ L → 0 < q₀ → OrbitHypD MM S3 ED Δ dF L q₀) ∧ Orb.MultOneDelta MM S3 ED Δ

/-- `ActiveOrbitInputD` from B3.15 and B3.17(b) for the orbit of the graph eigenform -/
theorem activeOrbitInputD_of (hS : Orb.SectionsInput) (hP : PolarInput) (hG : GraphInput) (hD : DegreeInput)
    (hM : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → Orb.MultOneDelta MM S3 ED (orbitFinset ED sℓ)) :
    ActiveOrbitInputD := by
  intro m₁ m₂ m₃ MM S3 ED hd
  obtain ⟨sℓ, hsℓ, horb⟩ := orbit15 hS hP hG hD MM S3 ED hd
  exact ⟨orbitFinset ED sℓ, horb, hM MM S3 ED hd sℓ hsℓ⟩

/-- **export for the `specialization` argument, corrected** (the spectral argument applies it to `pruneED ED`) -/
theorem posActiveCore_multOneD (hs : Orb.SectionsInput) (h10 : Orb.ProjEqInput) (h : ActiveOrbitInputD) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∃ Δ : Finset (Fin ED.n), PosActiveCore MM S3 ED Δ ∧ MultOne MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED hd
  obtain ⟨L, dF, q₀, Q₀, ε, hε, hq₀, hL, hm⟩ := Orb.manySectionsInput_of hs MM S3
  obtain ⟨Δ, horb, h17⟩ := h MM S3 ED hd
  obtain ⟨mult, hprod⟩ := h10 MM S3 ED
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  have hqD : ∀ Q, q₀ * D ∣ Q → IK.QInt MM.T Q := fun Q h => hDQ Q (dvd_trans (dvd_mul_left _ _) h)
  exact ⟨Δ, Orb.posActiveCore_of' MM S3 ED Δ dF L (q₀ * D) Q₀ ε hε (Nat.mul_pos hq₀ hD) hL
    (Orb.manySections_mono D hm) (Orb.descentHyp' MM S3 dF L (q₀ * D) hL hqD)
    (orbitHyp_of_D hqD (horb dF L (q₀ * D) hL (Nat.mul_pos hq₀ hD))), mult, hprod, h17 mult hprod⟩

/-- **the assembler's field `orbit`, corrected** (Statement finding 1: only `ED` with all `d ≥ 1`) -/
theorem orbit_fieldD (hs : Orb.SectionsInput) (h10 : Orb.ProjEqInput) (h : ActiveOrbitInputD) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∃ Δ : Finset (Fin ED.n), IsPositiveActive MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED hd
  obtain ⟨L, dF, q₀, Q₀, ε, hε, hq₀, hL, hm⟩ := Orb.manySectionsInput_of hs MM S3
  obtain ⟨Δ, horb, h17⟩ := h MM S3 ED hd
  obtain ⟨mult, hprod⟩ := h10 MM S3 ED
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  have hqD : ∀ Q, q₀ * D ∣ Q → IK.QInt MM.T Q := fun Q h => hDQ Q (dvd_trans (dvd_mul_left _ _) h)
  exact ⟨Δ, Orb.isPositiveActive_of_three MM S3 ED Δ dF L (q₀ * D) Q₀ ε hε (Nat.mul_pos hq₀ hD) hL
    (Orb.manySections_mono D hm) (orbitHyp_of_D hqD (horb dF L (q₀ * D) hL (Nat.mul_pos hq₀ hD)))
    ⟨mult, hprod, h17 mult hprod⟩⟩

end S3.O15

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

/-- **Statement finding 1, the mechanism**: a form with `d = 0` that is nonzero on every nonzero vector of `H`
is active on every nonzero `𝒰 ⊆ H`, so no `Δ` with `d = 1` on `Δ` can be the active set
(`OrbitHyp`, `PosActiveCore`, `IsPositiveActive` all ask for this). Such forms are allowed by `EigenData`
(they are invisible to `sum_d` and `factor`); their existence (a padded `EigenData`) is not formalized here. -/
theorem pad_contra {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (hd0 : ED.d s₀ = 0)
    (hnz : ∀ Y ∈ Hgen T, Y ≠ 0 → ED.lam s₀ (toBar Y) ≠ 0)
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (hU : 𝒰 ≤ Hgen T) (hne : 𝒰 ≠ ⊥)
    (Δ : Finset (Fin ED.n)) (hact : ED.active 𝒰 = ↑Δ) (hd : ∀ s ∈ Δ, ED.d s = 1) : False := by
  obtain ⟨Y, hY, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : s₀ ∈ ED.active 𝒰 := ⟨Y, hY, hnz Y (hU hY) hY0⟩
  rw [hact] at this
  have := hd s₀ (by simpa using this)
  omega

end S3.O15
