import P.S45.TanGraphDone
import P.S3.GraphPtStmt
import P.S3.Orbit15Main

/-!
# S45/TanGraphPtWire — `GraphPtAt` from `GraphPt` (the wiring `orbitSet sℓ ⊆ Δ`)

`GraphPtAt MM S3 ED Δ` (TanGraphPtAdapt.lean) is `S3.GPt.GraphPt MM S3 ED sℓ` with `Δ` in place of
`O15.orbitSet ED sℓ`; so it follows from `GraphPt … sℓ` and `orbitSet ED sℓ ⊆ Δ` (`graphPtAt_of_graphPt`).

**Finding (the inclusion `orbitSet ED sℓ ⊆ Δ`).** `ED.IsOrbit ↑Δ` (in `IsPositiveActive`) only says that `Δ` is
nonempty and lies in ONE Galois orbit; it does not say that `Δ` is a whole orbit. The inclusion comes from
`ED.active 𝒰 = ↑Δ` at one positive plane `𝒰 ≤ H` of `IsPositiveActive`: the graph eigenform `sℓ` (`GraphPolar`) is
active on `𝒰` as soon as `𝒰` has a polar pair (`PolarAt 𝒰`, B3.14), and the active set of a plane `𝒰 ≤ H` is closed
under the Galois group (`orbit_subset_active`: the first half of `O15.active_eq_orbit`; no `PolarAllAt`, no degree
argument, no `d ≥ 1`). `PolarAt` at the gap planes is `PolarGap MM S3.Rsp` (B3.14), whose frame needs
`2 m₃ + 1 ≤ L` (and `IK.QInt`, arranged by the choice of `Q`). **`IsPositiveActive` carries no lower bound on its
`L`.** So the wiring is proved for `IsPositiveActiveL` := `IsPositiveActive` together with `2 m₃ + 1 ≤ L` for its
`L` (`PosActiveAt` is the body of `IsPositiveActive` at explicit `dF L q₀ Q₀ η`; `isPositiveActive_iff` is `Iff.rfl`).
The producers of `IsPositiveActive` (`Orb.manySectionsInput_of`) do have this bound.
-/

open MvPolynomial Matrix Circle S3 S3.PV S3.O15

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- **the wiring**: `GraphPtAt` at any set containing the Galois orbit of `sℓ` -/
theorem graphPtAt_of_graphPt {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {sℓ : Fin ED.n} {Δ : Set (Fin ED.n)} (h : _root_.S3.GPt.GraphPt MM S3 ED sℓ)
    (hsub : O15.orbitSet ED sℓ ⊆ Δ) : GraphPtAt MM S3 ED Δ := by
  intro G hG hsep
  obtain ⟨cZ, hcZ, H⟩ := h G hG hsep
  refine ⟨cZ, hcZ, fun t v w hpt hw hν hker hc Lam hL => ?_⟩
  obtain ⟨s₀, hs₀, hval⟩ := H t v w hpt hw hν hker hc Lam hL
  exact ⟨s₀, hsub hs₀, hval⟩

/-- **the orbit of the graph eigenform is active on every plane `𝒰 ≤ H` with a polar pair** -/
theorem orbit_subset_active {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (ED : EigenData T)
    {sℓ : Fin ED.n} (hG : GraphPolar T Rsp ED sℓ)
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (hU : 𝒰 ≤ Hgen T)
    (hpol : PolarAt T Rsp 𝒰) : O15.orbitSet ED sℓ ⊆ ED.active 𝒰 := by
  obtain ⟨-, Y', hY', g, hg0, hs, -⟩ := polarAt_unpack hpol
  have hpolℓ := polar_of_graph ED hG hU hY' hg0 hs
  have hact : sℓ ∈ ED.active 𝒰 := by
    by_contra hno
    have hz : ∀ U ∈ 𝒰, ED.lam sℓ (toBar U) = 0 := fun U hU' => by
      by_contra hne; exact hno ⟨U, hU', hne⟩
    have := (span_facts ED 𝒰 hU Y' hY'.1).2 sℓ hz
    rw [this, map_zero] at hpolℓ
    simp at hpolℓ
  exact fun t ht => active_orbit ED hU hact ht

/-- the body of `IsPositiveActive` at explicit parameters -/
def PosActiveAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (dF L q₀ Q₀ : ℕ) (η : ℝ) : Prop :=
  0 < η ∧ 0 < q₀ ∧ ED.IsOrbit ↑Δ ∧ (∀ s ∈ Δ, ED.d s = 1) ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q → ∃ k : ℕ, η * Q ≤ k ∧
      let cl : Fin 3 → Bool := ![true, true, false]
      let 𝒰 := MM.T.posPlane S3.Rsp Q cl L dF k
      MM.T.GammaSpan S3.Rsp Q cl L dF (k - ⌈η * Q⌉₊) = MM.T.GammaSpan S3.Rsp Q cl L dF k ∧
      𝒰 ≠ ⊥ ∧ 𝒰 ≤ Hgen MM.T ∧ ED.active 𝒰 = ↑Δ ∧
      ∀ Y, PolyKernelField MM.T Y →
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ l,
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃)
            (∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
              MvPolynomial.pderiv (some a) (S3.f l) * Y a)) =
          algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (S3.f l)) *
            ∑ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))

theorem isPositiveActive_iff {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} :
    IsPositiveActive MM S3 ED Δ ↔ ∃ (dF L q₀ Q₀ : ℕ) (η : ℝ), PosActiveAt MM S3 ED Δ dF L q₀ Q₀ η := Iff.rfl

/-- `IsPositiveActive` with the lower bound `2 m₃ + 1 ≤ L` of the frame of B3.14 (`PolarGap`) -/
def IsPositiveActiveL (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (dF L q₀ Q₀ : ℕ) (η : ℝ), 2 * m₃ + 1 ≤ L ∧ PosActiveAt MM S3 ED Δ dF L q₀ Q₀ η

theorem IsPositiveActiveL.pos {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (h : IsPositiveActiveL MM S3 ED Δ) : IsPositiveActive MM S3 ED Δ := by
  obtain ⟨dF, L, q₀, Q₀, η, -, h⟩ := h
  exact ⟨dF, L, q₀, Q₀, η, h⟩

/-- **`orbitSet sℓ ⊆ Δ`** at a positive active `Δ` whose frame has `2 m₃ + 1 ≤ L`, from B3.14 at the gap planes -/
theorem orbit_subset_of_posActiveAt {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} {dF L q₀ Q₀ : ℕ} {η : ℝ} (hP : PolarGap MM S3.Rsp) {sℓ : Fin ED.n}
    (hG : GraphPolar MM.T S3.Rsp ED sℓ) (hL : 2 * m₃ + 1 ≤ L) (h : PosActiveAt MM S3 ED Δ dF L q₀ Q₀ η) :
    O15.orbitSet ED sℓ ⊆ ↑Δ := by
  obtain ⟨hη, hq, -, -, hQ⟩ := h
  obtain ⟨D, hD0, hDQ⟩ := exists_denom MM
  obtain ⟨Q₁, hQ₁⟩ := hP dF L q₀ hq hL η hη
  set Q := q₀ * D * (Q₀ + Q₁ + 1) with hQdef
  have hQpos : 0 < Q := Nat.mul_pos (Nat.mul_pos hq hD0) (by omega)
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  have hQge : Q₀ + Q₁ + 1 ≤ Q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hq hD0)
  have hA : Admissible q₀ Q := ⟨hQpos, (dvd_mul_right q₀ D).mul_right _⟩
  obtain ⟨k, hk, h⟩ := hQ Q (by omega) hA
  dsimp only at h
  obtain ⟨hgap, hne, hle, hact, -⟩ := h
  have hpol := hQ₁ Q (by omega) hA (hDQ Q ((dvd_mul_left D q₀).mul_right _)) k hk hgap hne
  rw [← hact]
  exact orbit_subset_active ED hG hle hpol

/-- **`GraphPtAt ⇐ GraphPt`** at a positive active `Δ` with `2 m₃ + 1 ≤ L` -/
theorem graphPtAt_of_posActiveL {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hP : PolarGap MM S3.Rsp) {sℓ : Fin ED.n}
    (hG : GraphPolar MM.T S3.Rsp ED sℓ) (hGP : _root_.S3.GPt.GraphPt MM S3 ED sℓ)
    (hΔ : IsPositiveActiveL MM S3 ED Δ) : GraphPtAt MM S3 ED ↑Δ := by
  obtain ⟨dF, L, q₀, Q₀, η, hL, h⟩ := hΔ
  exact graphPtAt_of_graphPt hGP (orbit_subset_of_posActiveAt hP hG hL h)

/-- `IsPositiveActiveL` passes to the restriction to the indices with `d ≥ 1` (as `positive_restrict`) -/
theorem positiveL_restrict {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActiveL MM S3 ED Δ) :
    IsPositiveActiveL MM S3 (restrictPos ED) (posDelta ED Δ) := by
  obtain ⟨dF, L, q₀, Q₀, η, hL, hη, hq, horb, hd, hQ⟩ := hΔ
  have hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s := fun s hs => by rw [hd s hs]
  have hmem := mem_posDelta ED Δ
  refine ⟨dF, L, q₀, Q₀, η, hL, hη, hq, ⟨?_, fun i hi j hj => horb.2 _ ((hmem i).1 hi) _ ((hmem j).1 hj)⟩,
    fun i hi => hd _ ((hmem i).1 hi), fun Q _ h1 h2 => ?_⟩
  · obtain ⟨s, hs⟩ := horb.1
    obtain ⟨i, rfl⟩ := mem_range_posIdx ED (hΔd s hs)
    exact ⟨i, (hmem i).2 hs⟩
  · obtain ⟨k, hk, h⟩ := hQ Q h1 h2
    refine ⟨k, hk, ?_⟩
    dsimp only at h ⊢
    obtain ⟨hG, hne, hle, hact, htr⟩ := h
    refine ⟨hG, hne, hle, ?_, fun Y hY hYU l => ?_⟩
    · ext i
      change posIdx ED i ∈ ED.active _ ↔ i ∈ (posDelta ED Δ : Set _)
      rw [hact, Finset.mem_coe, Finset.mem_coe, hmem]
    · rw [htr Y hY hYU l]
      congr 1
      exact (sum_posDelta ED hΔd (fun s => ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)))).symm

/-- **Theorem A, field `tangentGraph`, with the wiring**: `TangentGraphInput` at every positive active `Δ` with
`2 m₃ + 1 ≤ L`, from B3.16 at points (`GraphPtInput`), the graph eigenform (`O15.GraphInput`), B3.14 at the gap
planes (`PolarGap`), claim (1) and `ChartSepC` -/
theorem tangentGraphInput_fieldL (hGP : _root_.S3.GPt.GraphPtInput) (hGI : O15.GraphInput)
    (hPol : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), PolarGap MM S3.Rsp)
    (hc1 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoR MM.T = twoK MM.T + 2)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartSepC S3.G) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActiveL MM S3 ED Δ → TangentGraphInput MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ
  have hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hd, -⟩ := hΔ
    exact fun s hs => by rw [hd s hs]
  have hΔ' := positiveL_restrict hΔ
  have hd' := restrictPos_d ED
  obtain ⟨sℓ, hsℓ⟩ := hGI MM S3 (restrictPos ED) hd'
  intro D hD hp hx ht
  exact tangentGraph_of_graphPtAt hd' hΔ'.pos
    (graphPtAt_of_posActiveL (hPol MM S3) hsℓ (hGP MM S3 (restrictPos ED) hd' sℓ hsℓ) hΔ')
    (hc1 MM) (hsep MM S3) D hD hp hx ((tangent_restrict ED hΔd D).2 ht)

end TG

end S45

end Circle
