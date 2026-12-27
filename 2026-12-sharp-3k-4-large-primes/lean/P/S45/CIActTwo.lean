import P.S45.CIActDefs
import P.S45.OrbFields
import P.S45.Iso3PtGen

/-!
# S45/CIActTwo — gap_Act piece (A5): the orbit fields at points, from `IsPositiveActive`

`actTwo_of_posActive`: for a positive-active `Δ` (the skeleton's `hΔ`), `OrbitFieldsPt ED s` holds for every
`s ∈ Δ` (`w2-a7.tex` l.221–223, 239–245; prop:w2-orbit). Route: the gap plane `𝒰` of `IsPositiveActive`
(`𝒰 ≤ Hgen`, `ED.active 𝒰 = Δ`); `Δ = orbitSet ED s` (`IsOrbit`, and `active 𝒰` is a union of orbits:
`S3.O15.active_orbit`); `Iso3.orbitFieldsPt_of_plane` with `Iso3.exists_J`.
-/

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- an orbit which is the active set of a plane inside `Hgen` is the orbit set of each of its members -/
theorem orbitSet_eq_of_active {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ)
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (hU : 𝒰 ≤ Hgen T) (hact : ED.active 𝒰 = ↑Δ)
    {s : Fin ED.n} (hs : s ∈ Δ) : ED.active 𝒰 = _root_.S3.O15.orbitSet ED s := by
  rw [hact]
  ext t
  constructor
  · intro ht
    obtain ⟨σ, hσ⟩ := horb.2 s hs t ht
    exact ⟨σ, hσ⟩
  · intro ht
    have h := _root_.S3.O15.active_orbit ED hU (show s ∈ ED.active 𝒰 by rw [hact]; exact hs) ht
    rwa [hact] at h

/-- **(A5) from `IsPositiveActive`** -/
theorem actTwo_of_posActive {MM : MatchedMinimum m₁ m₂ m₃} {S3d : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3d ED Δ) : ActTwoPiece MM ED Δ := by
  intro s hs
  obtain ⟨dF, L, q₀, Q₀, η, -, hq₀, horb, -, H⟩ := hΔ
  have hQ : 0 < q₀ * (Q₀ + 1) := Nat.mul_pos hq₀ (Nat.succ_pos _)
  haveI : NeZero (q₀ * (Q₀ + 1)) := ⟨hQ.ne'⟩
  obtain ⟨k, -, h⟩ := H (q₀ * (Q₀ + 1)) (Nat.le_mul_of_pos_left _ hq₀ |>.trans' (Nat.le_succ _))
    ⟨hQ, dvd_mul_right _ _⟩
  obtain ⟨-, -, hU, hact, -⟩ := h
  obtain ⟨J, hJ, hdet⟩ := Iso3.exists_J MM.T
  exact Iso3.orbitFieldsPt_of_plane ED hd s _ hU (orbitSet_eq_of_active horb hU hact hs) J hJ hdet

end S45

end Circle

namespace Circle

namespace S45

/-- **gap_Act's pieces with (A5) discharged**: (A4) and (v) give `ActPieces` for a positive-active `Δ` -/
theorem actPieces_of {m₁ m₂ m₃ : ℕ} {MM : MatchedMinimum m₁ m₂ m₃} {S3d : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3d ED Δ)
    (h4 : ActPlanePiece MM S3d ED) (hv : ActCoverPiece MM S3d ED) : ActPieces MM S3d ED Δ :=
  ⟨h4, actTwo_of_posActive hd hΔ, hv⟩

end S45

end Circle
