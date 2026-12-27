import P.S3.FocalExists
import P.QB.S3Trio

/-!
# QB/AdaptS3 — Q17 (focal chart) over a trio from §3's B3.1 proof

The import closure of `P/S3/FocalExists.lean` is copied unchanged (17 new
files `P/S3/*`; `P/Circle/S3Statements.lean` replaced by newer version carried there, which
differs only in the version of `focalGraph_product`, restricted to `v, v' ∈ E`).

the proof of B3.1 (`S3.focalGraph_exists_proof`) uses its `MatchedMinimum` only through the trio,
nonempty lists and `twoR ≤ twoK + 2`; its lemmas (`S3.exists_generic_J`, `S3.Phi_zero_eq_F`,
`S3.focalChart_at`) take a trio. `focalGraph_exists_trio` is that proof over a trio.

So `FocalChartTrio` (Q17–Q18) reduces to `LineResponseTrio`: at a trio with `S3Hyp`, there is a separated
rational line response (the source's `F` of Q17, separated, rational and homogeneous of degree one by Q18).
-/

open Circle

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- `Generically` gives a point -/
lemma Generically.exists' {σ : Type*} {P : (σ → ℂ) → Prop} (h : Generically (σ := σ) (K := ℂ) P) :
    ∃ x, P x := by
  obtain ⟨p, hp, hP⟩ := h
  by_contra hne
  push_neg at hne
  refine hp (MvPolynomial.funext fun x => ?_)
  by_contra hx
  exact hne x (hP x (by simpa using hx))

/-- **B3.1 over a trio** (the proof, with the trio's own hypotheses) -/
theorem focalGraph_exists_trio (T : Trio m₁ m₂ m₃) (hn : S3.Nonempty3 m₁ m₂ m₃)
    (hbound : twoR T ≤ twoK T + 2) (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) :
    Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
      ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart T Rsp G := by
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := S3.exists_generic_J T hn
  obtain ⟨c, hc, hden, hΦ⟩ := S3.Phi_zero_eq_F T hn Rsp hR hJ hcard hc₁ hc₁A
  refine ⟨c * c₁, mul_ne_zero hc hc₁, fun x hx => ?_⟩
  rw [MvPolynomial.eval_mul] at hx
  exact S3.focalChart_at T hn Rsp hbound hJ hcard (S3.projE'_mem x) (hc₁A x (right_ne_zero_of_mul hx))
    (hden x (left_ne_zero_of_mul hx)) hΦ

/-- **Q17–Q18, the line response part**: at a trio with `S3Hyp` there is a separated rational line
response -/
def LineResponseTrio : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), S3Hyp T →
    ∃ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse T Rsp

/-- **`FocalChartTrio` from the line response** (B3.1 proved by the spectral argument) -/
theorem focalChartTrio_of (h : LineResponseTrio) : FocalChartTrio := by
  intro m₁ m₂ m₃ T hT
  obtain ⟨Rsp, hR⟩ := h T hT
  have hn : S3.Nonempty3 m₁ m₂ m₃ := ⟨by have := hT.counts.1; omega, by have := hT.counts.2.1; omega,
    by have := hT.counts.2.2; omega⟩
  obtain ⟨x, G, -, hG⟩ := Generically.exists' (focalGraph_exists_trio T hn hT.rank.le Rsp hR)
  exact ⟨Rsp, G, hR, hG⟩

end Circle.QB
