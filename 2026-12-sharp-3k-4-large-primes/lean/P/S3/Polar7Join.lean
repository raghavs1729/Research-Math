import P.S3.PolarIIMain
import P.S3.Orbit15Transport

/-!
# S3/Polar7Join — B3.14 (`S3.PolarAtGap`, `S3.PolarGap`) from (iii) alone

Source: w2-a6.tex, Lemma `lem:w2-polar`, l.854–902. Conclusion (i) is `polar_i_posPlane`, (ii) is
`polarIIaGap_of_transport` with the transport statement `TransportGap` (B3.12, "Descent") proved by
the orbit argument as `S3.O15.transportGap_body_MM` (Orbit15Transport.lean, copied unchanged from
; its type is the body of `S3.PII.TransportGap MM.T Rsp` verbatim, checked here by
`exact`), and (iii) is the named hypothesis `PolarIIbH MM.T S3.Rsp` (open; another argument).

`S3.PolarAtGap` is the common form (PolarStrong.lean as). It carries no
hypotheses on `q₀`, `L`; the proof here needs `0 < q₀` and `2m₃+1 ≤ L` (the hypotheses of `PolarGap`), which every
consumer has (band bound of `IsPositiveActive`/`IsPositiveActiveL`).
-/

open MvPolynomial Circle

noncomputable section

namespace S3.F7

variable {m₁ m₂ m₃ : ℕ}

/-- **`TransportGap` at every matched minimum** (the theorem, statements coincide) -/
theorem transportGap_MM (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) :
    PII.TransportGap MM.T Rsp :=
  O15.transportGap_body_MM MM Rsp

/-- **(ii)+(iii) at every gap twist**, from (iii) -/
theorem polarIIGap_of_iii (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hB : PolarIIbH MM.T S3.Rsp) : PolarIIGap MM S3.Rsp :=
  PII.polarIIGap_of_transport MM S3 (transportGap_MM MM S3.Rsp) hB

/-- **B3.14, `PolarGap`**, from (iii) -/
theorem polarGap_of_iii (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hB : PolarIIbH MM.T S3.Rsp) : PolarGap MM S3.Rsp :=
  polarGap_of_II MM S3 (polarIIGap_of_iii MM S3 hB)

/-- **B3.14, `PolarAtGap`** (the common form), from (iii), for `0 < q₀`, `2m₃+1 ≤ L` -/
theorem polarAtGap_of_iii (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hB : PolarIIbH MM.T S3.Rsp) (dF L q₀ : ℕ) (hq : 0 < q₀) (hL : 2 * m₃ + 1 ≤ L) :
    PolarAtGap MM S3.Rsp dF L q₀ :=
  polarGap_of_iii MM S3 hB dF L q₀ hq hL

/-- **(ii) alone at every gap twist**, unconditionally (no (iii) needed) -/
theorem polarIIaGap_MM (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : PolarIIaGap MM S3.Rsp :=
  PII.polarIIaGap_of_transport MM S3 (transportGap_MM MM S3.Rsp)

end S3.F7
