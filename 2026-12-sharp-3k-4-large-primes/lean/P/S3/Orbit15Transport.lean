import P.S3.OrbitMain

/-!
# S3/Orbit15Transport — `S3.PII.TransportGap` (B3.12, "Descent", first half), for balanced trios

Statement (`P/S3/PolarIITransport.lean`): at every gap twist `k ≥ ηQ` (large
admissible `Q`, endpoints in `Q⁻¹ℤ`) `GammaSpan k` is stable under `σ : T ↦ ζT`. Source: w2-a6.tex,
`lem:w2-posfields` "Descent" and `lem:w2-inputs`(c) (companion recurrence `G_i(qT) = M_i(T)G_i(T)`).

**Statement finding.** `TransportGap T Rsp` is stated for an arbitrary `T : Trio`. The proof (source and tree) uses
that the input sums vanish on `𝒮` (`theta_xDer`, the derivative identity "`t_i` unchanged"), which the tree proves
only for balanced trios (`IK.inputs_vanish`, hypothesis `T.Balanced`; per list the inputs vanish at `T_n` for
`n < #digits_l − m_l`, and `#digits_l ≈ Q·mass_l`). Not refuted for unbalanced trios, but unsupported; every use is
for `MM.T` (balanced by `MatchedMinimum.balanced`). Proved here: the statement for every balanced trio
(`transportGap_body_of_balanced`), hence for every `MM.T` (`transportGap_body_MM`). The type is the body of
`TransportGap T Rsp` verbatim (copied, to avoid importing the branch), so `TransportGap MM.T Rsp` is
`transportGap_body_MM MM Rsp` by `exact`.

Proof: the `S3.Orb.stable_of_gap` (OrbitTransport.lean: transported section `cT`,
`σ(V_k) ⊆ V_{k−(9d_F+8)}`) with `g = ⌈ηQ⌉ ≥ 9 d_F + 8` for large `Q`, digits nonempty for large `Q`
(`exists_big`, `digits_nonempty`), inputs vanishing on `𝒮` (`IK.inputs_vanish`).
-/

open MvPolynomial Circle

noncomputable section

namespace S3.O15

open S3.Orb

variable {m₁ m₂ m₃ : ℕ}

/-- **`TransportGap T Rsp` (body verbatim) for a balanced trio** -/
theorem transportGap_body_of_balanced (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hbal : T.Balanced) :
    ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
      ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt T Q → ∀ k : ℕ, η * Q ≤ k →
        T.GammaSpan Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
          T.GammaSpan Rsp Q ![true, true, false] L dF k →
        ∀ w ∈ T.GammaSpan Rsp Q ![true, true, false] L dF k,
          (fun a => σn Q 1 (w a)) ∈ T.GammaSpan Rsp Q ![true, true, false] L dF k := by
  intro dF L q₀ _ hL η hη
  obtain ⟨Q₂, hQ₂⟩ := exists_big T
  refine ⟨max ⌈((9 * dF + 8 : ℕ) : ℝ) / η⌉₊ Q₂, fun Q _ hQ _ hI k hk hgap => ?_⟩
  have hdig := digits_nonempty T Q ![true, true, false] hI (hQ₂ Q (le_trans (le_max_right _ _) hQ))
  have hin : ∀ n ∈ Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l,
      lsum l (T.xAt Q ![true, true, false] n) = 0 :=
    fun n hn l => IK.inputs_vanish T Q hI hbal hL hn l
  have hηQ : ((9 * dF + 8 : ℕ) : ℝ) ≤ η * Q := by
    have h1 : ((9 * dF + 8 : ℕ) : ℝ) / η ≤ Q :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_left _ _) hQ))
    rw [div_le_iff₀ hη] at h1; linarith
  have hg : 9 * dF + 8 ≤ ⌈η * Q⌉₊ := by
    have := hηQ.trans (Nat.le_ceil (η * Q)); exact_mod_cast this
  have hgk : ⌈η * Q⌉₊ ≤ k := Nat.ceil_le.2 hk
  exact stable_of_gap T Q ![true, true, false] hdig Rsp hg hgk hin hgap

/-- **`TransportGap MM.T Rsp`** (body verbatim) -/
theorem transportGap_body_MM (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) :
    ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
      ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt MM.T Q → ∀ k : ℕ, η * Q ≤ k →
        MM.T.GammaSpan Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
          MM.T.GammaSpan Rsp Q ![true, true, false] L dF k →
        ∀ w ∈ MM.T.GammaSpan Rsp Q ![true, true, false] L dF k,
          (fun a => σn Q 1 (w a)) ∈ MM.T.GammaSpan Rsp Q ![true, true, false] L dF k :=
  transportGap_body_of_balanced MM.T Rsp MM.balanced

end S3.O15
