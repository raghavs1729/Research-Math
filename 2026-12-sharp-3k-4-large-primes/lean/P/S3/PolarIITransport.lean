import P.S3.PolarIIDesc

/-!
# S3/PolarIITransport — the transport statement (B3.12, "Descent", first half)

Source: w2-a6.tex, Proposition `lem:w2-posfields`, "Descent", l.832–845, and Lemma `lem:w2-inputs`(c), l.689–693
and l.731–757 (`G_i(qT) = M_i(T) G_i(T)`, `M_i` the companion matrix of
`(T𝓔(Z) − q^{L_i}𝓑(Z))/(T − q^{L_i})`): the map `Y(T,p) ↦ Y(qT, M(T)^{-T}p)` sends sections of `ℋ_Q` to sections
of `ℋ_Q(𝖣)`, `deg 𝖣` bounded; at a degree gap of length `⌈ηQ⌉` the twisted span is therefore stable under
`σ : T ↦ ζT`.

`TransportGap T Rsp`: at every gap twist `k ≥ ηQ` (large admissible `Q`, endpoints in `Q⁻¹ℤ`) the twisted span
`GammaSpan k` is `σ`-stable. With `descent_expand` (PolarIIDesc.lean) it gives `GammaSpan k = ℂ(T,x) ⊗ posPlane k`.
-/

open MvPolynomial Circle

noncomputable section

namespace S3.PII

open S3.Orb

variable {m₁ m₂ m₃ : ℕ}

/-- **transport at a gap**: `GammaSpan k` is stable under `T ↦ ζT` -/
def TransportGap (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
    ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt T Q → ∀ k : ℕ, η * Q ≤ k →
      T.GammaSpan Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
        T.GammaSpan Rsp Q ![true, true, false] L dF k →
      ∀ w ∈ T.GammaSpan Rsp Q ![true, true, false] L dF k,
        (fun a => σn Q 1 (w a)) ∈ T.GammaSpan Rsp Q ![true, true, false] L dF k

end S3.PII
