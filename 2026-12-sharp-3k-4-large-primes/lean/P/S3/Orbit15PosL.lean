import P.S3.Orbit15Main

/-!
# S3/Orbit15PosL — `IsPositiveActiveL`: `IsPositiveActive` with the band bound exposed

`Circle.IsPositiveActive` is unchanged. `IsPositiveActiveL` has the same data with the band length `L` and the
conjunct `2 m₃ + 1 ≤ L`. Source of the bound: the band length is the fixed integer `L > 3s`, `s = m₁+m₂+m₃` the
number of arcs (w1-rank.tex l.375, Step A:dim; repeated w2-a6.tex l.661); the tree uses the weaker
`2 m₃ + 1 ≤ L` (what `IK.inputs_vanish` and `IK.posPlane_le_Hgen` need; `3s ≥ 3 m₃ ≥ 2 m₃ + 1`).

Proved here (compiles, standard axioms):
* `isPositiveActive_of_L : IsPositiveActiveL MM S3 ED Δ → IsPositiveActive MM S3 ED Δ` (forget the bound);
* `isPositiveActiveL_of` (the L-version of `S3.isPositiveActive_of`), `orbit_fieldL`: the corrected field
  `orbit_fieldD` (eigen-data with all `d ≥ 1`) yields `IsPositiveActiveL`.
-/

open MvPolynomial Circle S3

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

/-- **`IsPositiveActive` with the band length exposed and `2 m₃ + 1 ≤ L`** -/
def IsPositiveActiveL (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (dF L q₀ Q₀ : ℕ) (η : ℝ), 2 * m₃ + 1 ≤ L ∧ 0 < η ∧ 0 < q₀ ∧ ED.IsOrbit ↑Δ ∧ (∀ s ∈ Δ, ED.d s = 1) ∧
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

/-- **(i) forget the bound** -/
theorem isPositiveActive_of_L {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (h : IsPositiveActiveL MM S3 ED Δ) : IsPositiveActive MM S3 ED Δ := by
  obtain ⟨dF, L, q₀, Q₀, η, -, hη, hq, ho, hd, H⟩ := h
  exact ⟨dF, L, q₀, Q₀, η, hη, hq, ho, hd, H⟩

/-- `S3.isPositiveActive_of` keeping the band bound -/
theorem isPositiveActiveL_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hcore : PosActiveCore MM S3 ED Δ) (hm : MultOne MM S3 ED Δ) :
    IsPositiveActiveL MM S3 ED Δ := by
  classical
  obtain ⟨dF, L, q₀, Q₀, η, hη, hq₀, hL, horb, hd, H⟩ := hcore
  obtain ⟨mult, hprod, hone⟩ := hm
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  refine ⟨dF, L, q₀ * D, max Q₀ ⌈(L : ℝ) / η⌉₊, η, hL, hη, Nat.mul_pos hq₀ hD, horb, hd, fun Q _ hQ hA => ?_⟩
  have hA' : Admissible q₀ Q := ⟨hA.1, dvd_trans (dvd_mul_right _ _) hA.2⟩
  obtain ⟨k, hk, hgap, hne, hact⟩ := H Q (le_trans (le_max_left _ _) hQ) hA'
  have hQint : IK.QInt MM.T Q := hDQ Q (dvd_trans (dvd_mul_left _ _) hA.2)
  have hLk : L ≤ k := by
    have h1 : (L : ℝ) / η ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hQ)
    have h2 : (L : ℝ) ≤ η * Q := by rw [div_le_iff₀ hη] at h1; linarith
    exact_mod_cast h2.trans hk
  have hle := IK.posPlane_le_Hgen MM.T Q S3.Rsp L dF k hQint MM.balanced MM.liftAvoid hL hLk
  refine ⟨k, hk, hgap, hne, hle, hact, fun Y hY hYU l => ?_⟩
  refine trace_of_product ED (S3.f l) (S3.hf l).1.1 (mult l) (hprod l) Δ (hone l) Y hY fun s hs => ?_
  by_contra h0
  have : s ∈ ED.active (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) := ⟨_, hYU, h0⟩
  rw [hact] at this
  exact hs (by simpa using this)

/-- **(ii) the corrected field `orbit` (`orbit_fieldD`) with the band bound** -/
theorem orbit_fieldL (hs : Orb.SectionsInput) (h10 : Orb.ProjEqInput) (h : ActiveOrbitInputD) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∃ Δ : Finset (Fin ED.n), IsPositiveActiveL MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED hd
  obtain ⟨Δ, hcore, hm⟩ := posActiveCore_multOneD hs h10 h MM S3 ED hd
  exact ⟨Δ, isPositiveActiveL_of MM S3 ED Δ hcore hm⟩

/-- `orbit_fieldL` gives back `orbit_fieldD` -/
theorem orbit_fieldD_of_L (hs : Orb.SectionsInput) (h10 : Orb.ProjEqInput) (h : ActiveOrbitInputD) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∃ Δ : Finset (Fin ED.n), IsPositiveActive MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED hd
  obtain ⟨Δ, hΔ⟩ := orbit_fieldL hs h10 h MM S3 ED hd
  exact ⟨Δ, isPositiveActive_of_L hΔ⟩

end S3.O15
