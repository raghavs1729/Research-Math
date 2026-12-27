import P.S3.PolarBFinal

/-!
# S3/PolarBAdapt — adapters from `PolarIIbH` to its consumers

* `polarIIGap_of_A`: `PolarIIGap` from (A) `PolarIIaGap` alone (with `S3`, `hsc`), via `polarIIGap_of_cut`;
  `polarGap_of_A`: `PolarGap` from (A) alone.
* `polarIIb_gap`: (iii) for every regular section of the positive plane at every gap twist, in the frame of
  `AtGaps` (`P/S3/Orbit15Main.lean`). the orbit argument's
  `PolarAllAt T Rsp 𝒰` is `PolarIIb T Rsp 𝒰` with the arguments in the order `Y' hY g hg hs` instead of
  `Y' g hY hg hs`, so their `PolarAllGap MM Rsp` follows by
  `fun dF L q₀ hq hL η hη => (polarIIb_gap MM S3 hsc Rsp dF L q₀ hq hL η hη).imp fun _ h Q _ hQ hA hI k hk hg hne
     Y' hY g hg0 hs => h Q hQ hA hI k hk hg hne Y' g hY hg0 hs`.
-/

open MvPolynomial Circle

noncomputable section

namespace S3.PB

open PV PII PI

variable {m₁ m₂ m₃ : ℕ}

/-- **`PolarIIGap` from (A)** -/
theorem polarIIGap_of_A (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hsc : MM.T.ScalarTest)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hA : PolarIIaGap MM Rsp) : PolarIIGap MM Rsp :=
  polarIIGap_of_cut MM Rsp hA (polarIIbH_of MM S3 hsc Rsp)

/-- **`PolarGap` from (A)** -/
theorem polarGap_of_A (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hsc : MM.T.ScalarTest)
    (hA : PolarIIaGap MM S3.Rsp) : PolarGap MM S3.Rsp :=
  polarGap_of_II MM S3 (polarIIGap_of_A MM S3 hsc S3.Rsp hA)

/-- **(iii) for every regular section, at every gap twist** (the frame of `PolarAllGap`) -/
theorem polarIIb_gap (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hsc : MM.T.ScalarTest)
    (Rsp : SeparatedResponse m₁ m₂ m₃) :
    ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
      ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt MM.T Q → ∀ k : ℕ, η * Q ≤ k →
        MM.T.GammaSpan Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
          MM.T.GammaSpan Rsp Q ![true, true, false] L dF k →
        MM.T.posPlane Rsp Q ![true, true, false] L dF k ≠ ⊥ →
        PolarIIb MM.T Rsp (MM.T.posPlane Rsp Q ![true, true, false] L dF k) := by
  intro dF L q₀ _ hL η hη
  refine ⟨⌈(L : ℝ) / η⌉₊, fun Q _ hQ _ hI k hk _ _ => ?_⟩
  have hLk : L ≤ k := by
    have h1 : (L : ℝ) / η ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast hQ)
    have h2 : (L : ℝ) ≤ η * Q := by rw [div_le_iff₀ hη] at h1; linarith
    exact_mod_cast h2.trans hk
  exact polarIIb_mono (IK.posPlane_le_Hgen MM.T Q Rsp L dF k hI MM.balanced MM.liftAvoid hL hLk)
    (polarIIbH_of MM S3 hsc Rsp)

/-- **(ii) ⇒ (ii)+(iii) at any `𝒰 ⊆ H`, for a general trio** (for the quarter consumers the quarter chart `QC2.QuarterPolar`,
`𝒰 = H`, and the quarter grid `QD.QuarterPolarII`, `𝒰 = quarterU ED Δ ≤ H`): needs nonempty lists, a line response and
`ScalarTest` for the trio -/
theorem polarII_of_a_gen (T : Trio m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (Rsp₀ : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp₀) (hsc : T.ScalarTest)
    (Rsp : SeparatedResponse m₁ m₂ m₃) {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)}
    (hU : 𝒰 ≤ Hgen T) (hA : PolarIIa T Rsp 𝒰) : PolarII T Rsp 𝒰 :=
  polarII_of_ab hA (polarIIb_mono hU (polarIIb_gen T hm Rsp₀ hR hsc Rsp))

end S3.PB
